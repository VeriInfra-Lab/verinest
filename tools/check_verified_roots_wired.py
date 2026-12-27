#!/usr/bin/env python3
"""Verify that every @[qedup.spec ... root := "..."] has a non-test caller in crates/.

Scans `proofs/Units/**/Contract.lean` for `@[qedup.spec ... root := "..."]`, strips
Rust line/nested-block comments, string/char literals, `#[cfg(test)]` /
`#[cfg(all(test, ...))]` items and blocks (braced and `;`-terminated), test files
(`tests/`, `tests_support/`, `test_support/`, `*_tests.rs`, `tests.rs`,
`tests_support.rs`, `test_support.rs`), `use` imports, and `fn <name>` definition
headers, then requires each verified root's function name to have at least one
production call (`name(` / `name::<...`) or function-value reference (e.g.,
`.all(name)`, `.map(name)`, `, name)`).

In addition, if a verified root's only production reference(s) sit inside enum
`match` arm(s) `Enum::Variant(...) => fn(...)` (including single-caller wrapper
chains), verifies that at least one matched `Enum::Variant` is constructed in
non-test production Rust code.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
import re
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]

TEST_DIR_NAMES = frozenset({"tests", "tests_support", "test_support"})

SPEC_ATTR_RE = re.compile(r"@\[qedup\.spec\b([^\]]*)\]", re.DOTALL)
SPEC_ROOT_RE = re.compile(r'\broot\s*:=\s*"([^"]+)"')
SPEC_ID_RE = re.compile(r'\bid\s*:=\s*"([^"]+)"')

FN_DEF_RE = re.compile(r"(?<![A-Za-z0-9_#])\bfn\s+([A-Za-z_][A-Za-z0-9_]*)")
USE_KW_RE = re.compile(r"(?<![A-Za-z0-9_#])\buse\b")
CALL_RE = re.compile(r"(?<![A-Za-z0-9_#])\b([A-Za-z_][A-Za-z0-9_]*)\s*(?:::<|\()")
FN_REF_RE = re.compile(
    r"(?<=[(,])\s*(?:&\s*)?(?:(?:[A-Za-z_][A-Za-z0-9_]*)\s*::\s*)*"
    r"([A-Za-z_][A-Za-z0-9_]*)(?=\s*[,)])"
)
ENUM_VARIANT_RE = re.compile(r"\b([A-Z][A-Za-z0-9_]*)\s*::\s*([A-Z][A-Za-z0-9_]*)\b")
MATCH_KW_RE = re.compile(r"(?<![A-Za-z0-9_#])\bmatch\b")
LET_KW_RE = re.compile(r"(?<![A-Za-z0-9_#])\blet\b")
MATCHES_MACRO_RE = re.compile(r"(?<![A-Za-z0-9_#])\bmatches\s*!\s*\(")
ARM_DIRECT_CALL_PREFIX_RE = re.compile(
    r"^(?:(?:[A-Za-z_][A-Za-z0-9_]*)\s*::\s*)*([A-Za-z_][A-Za-z0-9_]*)\s*(?:::<[^>]*>)?\s*\("
)
IDENT_CHAR_RE = re.compile(r"[A-Za-z0-9_]")


@dataclass(frozen=True)
class SpecRoot:
    root: str
    short_name: str
    spec_id: str
    source: str


def _is_ident_char(ch: str) -> bool:
    return bool(ch) and bool(IDENT_CHAR_RE.match(ch))


def _blank_preserving_newlines(text: str) -> str:
    return "".join("\n" if ch == "\n" else " " for ch in text)


def _strip_lean_comments(text: str) -> str:
    """Strip Lean `--` line comments and nested `/- ... -/` block comments."""
    out: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if ch == "-" and nxt == "-":
            i += 2
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                c = text[i]
                c2 = text[i + 1] if i + 1 < n else ""
                if c == "/" and c2 == "-":
                    depth += 1
                    i += 2
                elif c == "-" and c2 == "/":
                    depth -= 1
                    i += 2
                else:
                    if c == "\n":
                        out.append("\n")
                    i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def collect_verified_roots(proofs_units_dir: Path) -> list[SpecRoot]:
    """Collect unique `@[qedup.spec ... root := "..."]` entries under `proofs_units_dir`."""
    by_root: dict[str, SpecRoot] = {}
    for path in sorted(proofs_units_dir.rglob("Contract.lean")):
        cleaned = _strip_lean_comments(path.read_text(encoding="utf-8"))
        for attr in SPEC_ATTR_RE.finditer(cleaned):
            body = attr.group(1)
            root_match = SPEC_ROOT_RE.search(body)
            if not root_match:
                continue
            root = root_match.group(1).strip()
            if root in by_root:
                continue
            id_match = SPEC_ID_RE.search(body)
            spec_id = id_match.group(1).strip() if id_match else ""
            short_name = root.rsplit("::", 1)[-1]
            by_root[root] = SpecRoot(
                root=root,
                short_name=short_name,
                spec_id=spec_id,
                source=str(path),
            )
    return [by_root[k] for k in sorted(by_root)]


def is_test_rust_path(rel_path: Path) -> bool:
    """Return True if a Rust file path is strictly test-only."""
    if any(part in TEST_DIR_NAMES for part in rel_path.parts):
        return True
    name = rel_path.name
    return (
        name in ("tests.rs", "tests_support.rs", "test_support.rs")
        or name.endswith("_tests.rs")
    )


def strip_comments_and_strings(src: str) -> str:
    """Strip Rust line/nested-block comments, string literals, and char/byte literals.

    Preserves newlines so reported line numbers remain accurate, replaces comments with
    spaces so adjacent tokens cannot merge, and replaces strings with `""` while keeping
    lifetimes such as `'a` intact.
    """
    out: list[str] = []
    i = 0
    n = len(src)

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        # Line comment: // ...
        if ch == "/" and nxt == "/":
            out.append(" ")
            i += 2
            while i < n and src[i] != "\n":
                i += 1
            continue

        # Nested block comment: /* ... /* ... */ ... */
        if ch == "/" and nxt == "*":
            depth = 1
            out.append(" ")
            i += 2
            while i < n and depth > 0:
                c = src[i]
                c2 = src[i + 1] if i + 1 < n else ""
                if c == "/" and c2 == "*":
                    depth += 1
                    i += 2
                elif c == "*" and c2 == "/":
                    depth -= 1
                    i += 2
                else:
                    if c == "\n":
                        out.append("\n")
                    i += 1
            continue

        # Raw strings: r"...", r#"..."#, br#"..."#, cr#"..."#
        prev = src[i - 1] if i > 0 else ""
        if not _is_ident_char(prev):
            raw_prefix_len = 0
            if ch == "r":
                raw_prefix_len = 1
            elif ch in ("b", "c") and nxt == "r":
                raw_prefix_len = 2
            if raw_prefix_len:
                j = i + raw_prefix_len
                hashes = 0
                while j < n and src[j] == "#":
                    hashes += 1
                    j += 1
                if j < n and src[j] == '"':
                    j += 1
                    end_delim = '"' + ("#" * hashes)
                    out.append('""')
                    while j < n:
                        if src.startswith(end_delim, j):
                            j += len(end_delim)
                            break
                        if src[j] == "\n":
                            out.append("\n")
                        j += 1
                    i = j
                    continue

            # Byte/C string literal: b"..." or c"..."
            if ch in ("b", "c") and nxt == '"':
                j = i + 2
                out.append('""')
                while j < n:
                    c = src[j]
                    if c == "\\":
                        if j + 1 < n and src[j + 1] == "\n":
                            out.append("\n")
                        j += 2
                        continue
                    if c == '"':
                        j += 1
                        break
                    if c == "\n":
                        out.append("\n")
                    j += 1
                i = j
                continue

            # Byte literal: b'x' or b'\n'
            if ch == "b" and nxt == "'":
                j = i + 2
                if j < n and src[j] == "\\":
                    j += 1
                    while j < n and src[j] not in ("'", "\n"):
                        j += 1
                    if j < n and src[j] == "'":
                        out.append("' '")
                        i = j + 1
                        continue
                elif j + 1 < n and src[j] != "\n" and src[j + 1] == "'":
                    out.append("' '")
                    i = j + 2
                    continue

        # Standard string literal: "..."
        if ch == '"':
            j = i + 1
            out.append('""')
            while j < n:
                c = src[j]
                if c == "\\":
                    if j + 1 < n and src[j + 1] == "\n":
                        out.append("\n")
                    j += 2
                    continue
                if c == '"':
                    j += 1
                    break
                if c == "\n":
                    out.append("\n")
                j += 1
            i = j
            continue

        # Character literal (avoid eating lifetimes like &'a str)
        if ch == "'":
            j = i + 1
            if j < n and src[j] == "\\":
                j += 1
                while j < n and src[j] not in ("'", "\n"):
                    j += 1
                if j < n and src[j] == "'":
                    out.append("' '")
                    i = j + 1
                    continue
            elif j + 1 < n and src[j] != "\n" and src[j + 1] == "'":
                out.append("' '")
                i = j + 2
                continue

        out.append(ch)
        i += 1

    return "".join(out)


def _find_matching(src: str, start: int, open_ch: str, close_ch: str) -> int:
    """Return index of matching `close_ch` for `src[start] == open_ch`, or -1."""
    depth = 0
    i = start
    n = len(src)
    while i < n:
        c = src[i]
        if c == open_ch:
            depth += 1
        elif c == close_ch:
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return -1


def _split_top_level_commas(expr: str) -> list[str]:
    parts: list[str] = []
    depth = 0
    start = 0
    for i, ch in enumerate(expr):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            parts.append(expr[start:i].strip())
            start = i + 1
    tail = expr[start:].strip()
    if tail:
        parts.append(tail)
    return parts


def is_test_only_cfg(expr: str) -> bool:
    """Return True iff a Rust `cfg(...)` predicate is strictly test-only."""
    s = expr.strip()
    if s == "test":
        return True
    if s.startswith("all(") and s.endswith(")"):
        end = _find_matching(s, 3, "(", ")")
        if end == len(s) - 1:
            args = _split_top_level_commas(s[4:-1])
            return any(is_test_only_cfg(arg) for arg in args)
    if s.startswith("any(") and s.endswith(")"):
        end = _find_matching(s, 3, "(", ")")
        if end == len(s) - 1:
            args = _split_top_level_commas(s[4:-1])
            return bool(args) and all(is_test_only_cfg(arg) for arg in args)
    return False


def _parse_cfg_attr(src: str, start: int) -> tuple[bool, int, str] | None:
    """If `src[start:]` is `#[cfg(...)]` or `#![cfg(...)]`, return (is_inner, end_idx, expr)."""
    n = len(src)
    if start >= n or src[start] != "#":
        return None
    j = start + 1
    is_inner = False
    if j < n and src[j] == "!":
        is_inner = True
        j += 1
    while j < n and src[j].isspace():
        j += 1
    if j >= n or src[j] != "[":
        return None
    attr_end = _find_matching(src, j, "[", "]")
    if attr_end == -1:
        return None
    inner = src[j + 1 : attr_end].strip()
    if not inner.startswith("cfg"):
        return None
    k = 3
    while k < len(inner) and inner[k].isspace():
        k += 1
    if k >= len(inner) or inner[k] != "(":
        return None
    paren_end = _find_matching(inner, k, "(", ")")
    if paren_end == -1 or inner[paren_end + 1 :].strip():
        return None
    return (is_inner, attr_end + 1, inner[k + 1 : paren_end])


def _skip_attached_attrs(src: str, pos: int) -> int:
    """Advance past whitespace and stacked outer `#[...]` attributes."""
    n = len(src)
    while pos < n:
        while pos < n and src[pos].isspace():
            pos += 1
        if pos + 1 < n and src[pos] == "#" and src[pos + 1] != "!":
            j = pos + 1
            while j < n and src[j].isspace():
                j += 1
            if j < n and src[j] == "[":
                end = _find_matching(src, j, "[", "]")
                if end != -1:
                    pos = end + 1
                    continue
        break
    return pos


def _header_expects_semicolon(header: str) -> bool:
    """Return True if a `{`-containing item/stmt header terminates with `;` after `}`."""
    tokens = re.findall(r"[A-Za-z_][A-Za-z0-9_]*", header)
    if "fn" in tokens:
        return False
    for tok in ("let", "const", "static", "type"):
        if tok in tokens:
            return True
    return False


def _skip_rust_item(src: str, pos: int) -> int:
    """Return index immediately after a Rust item, block, or statement starting at `pos`."""
    n = len(src)
    pos = _skip_attached_attrs(src, pos)
    header_start = pos
    paren_depth = 0
    bracket_depth = 0
    brace_depth = 0

    while pos < n:
        ch = src[pos]
        if ch == "(":
            paren_depth += 1
        elif ch == ")":
            if paren_depth == 0:
                return pos
            paren_depth -= 1
        elif ch == "[":
            bracket_depth += 1
        elif ch == "]":
            if bracket_depth == 0:
                return pos
            bracket_depth -= 1
        elif ch == "{":
            if paren_depth == 0 and bracket_depth == 0 and brace_depth == 0:
                header = src[header_start:pos]
                end_brace = _find_matching(src, pos, "{", "}")
                if end_brace == -1:
                    return n
                pos = end_brace + 1
                # Handle `if cond { ... } else { ... }` chains.
                look = pos
                while look < n and src[look].isspace():
                    look += 1
                if re.match(r"\belse\b", src[look:]):
                    pos = look + 4
                    header_start = pos
                    continue
                if _header_expects_semicolon(header):
                    while pos < n and src[pos].isspace():
                        pos += 1
                    if pos < n and src[pos] == ";":
                        return pos + 1
                return pos
            brace_depth += 1
        elif ch == "}":
            if brace_depth == 0:
                return pos
            brace_depth -= 1
        elif ch == ";" and paren_depth == 0 and bracket_depth == 0 and brace_depth == 0:
            return pos + 1
        elif ch == "," and paren_depth == 0 and bracket_depth == 0 and brace_depth == 0:
            return pos + 1
        pos += 1
    return n


def strip_cfg_test_items(src: str) -> str:
    """Strip file-level `#![cfg(test)]` and outer `#[cfg(test)]`/`#[cfg(all(test, ...))]` items."""
    out: list[str] = []
    i = 0
    n = len(src)
    brace_depth = 0
    while i < n:
        ch = src[i]
        if ch == "#":
            parsed = _parse_cfg_attr(src, i)
            if parsed is not None:
                is_inner, attr_end, expr = parsed
                if is_test_only_cfg(expr):
                    if is_inner and brace_depth == 0:
                        return ""
                    if is_inner:
                        # Skip remainder of enclosing block without eating its closing `}`.
                        j = attr_end
                        depth = 0
                        while j < n:
                            c = src[j]
                            if c == "{":
                                depth += 1
                            elif c == "}":
                                if depth == 0:
                                    break
                                depth -= 1
                            j += 1
                        out.append(_blank_preserving_newlines(src[i:j]))
                        i = j
                        continue
                    end = _skip_rust_item(src, attr_end)
                    out.append(_blank_preserving_newlines(src[i:end]))
                    i = end
                    continue
        if ch == "{":
            brace_depth += 1
        elif ch == "}" and brace_depth > 0:
            brace_depth -= 1
        out.append(ch)
        i += 1
    return "".join(out)


def strip_use_items(src: str) -> str:
    """Strip `use ...;` statements (including multi-line grouped imports)."""
    out: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        match = USE_KW_RE.search(src, i)
        if not match:
            out.append(src[i:])
            break
        start = match.start()
        out.append(src[i:start])
        j = match.end()
        brace_depth = 0
        paren_depth = 0
        while j < n:
            c = src[j]
            if c == "{":
                brace_depth += 1
            elif c == "}" and brace_depth > 0:
                brace_depth -= 1
            elif c == "(":
                paren_depth += 1
            elif c == ")" and paren_depth > 0:
                paren_depth -= 1
            elif c == ";" and brace_depth == 0 and paren_depth == 0:
                j += 1
                break
            j += 1
        out.append(_blank_preserving_newlines(src[start:j]))
        i = j
    return "".join(out)


def strip_fn_defs(src: str) -> str:
    """Blank the `<name>` token of every `fn <name>` definition header."""
    chars = list(src)
    for match in FN_DEF_RE.finditer(src):
        for idx in range(match.start(1), match.end(1)):
            if chars[idx] != "\n":
                chars[idx] = " "
    return "".join(chars)


def preprocess_rust_source(src: str) -> str:
    """Run all stripping passes on a Rust source file."""
    cleaned = strip_comments_and_strings(src)
    cleaned = strip_cfg_test_items(cleaned)
    cleaned = strip_use_items(cleaned)
    cleaned = strip_fn_defs(cleaned)
    return cleaned


def _find_fn_spans(src_with_fn_names: str) -> list[tuple[str, int, int]]:
    """Return `(fn_name, body_start, body_end)` spans for `fn` definitions."""
    spans: list[tuple[str, int, int]] = []
    n = len(src_with_fn_names)
    for match in FN_DEF_RE.finditer(src_with_fn_names):
        fn_name = match.group(1)
        pos = match.end()
        pd = bd = 0
        brace = -1
        while pos < n:
            ch = src_with_fn_names[pos]
            if ch == "(":
                pd += 1
            elif ch == ")" and pd > 0:
                pd -= 1
            elif ch == "[":
                bd += 1
            elif ch == "]" and bd > 0:
                bd -= 1
            elif ch == "{" and pd == 0 and bd == 0:
                brace = pos
                break
            elif ch == ";" and pd == 0 and bd == 0:
                break
            pos += 1
        if brace != -1:
            end_brace = _find_matching(src_with_fn_names, brace, "{", "}")
            if end_brace != -1:
                spans.append((fn_name, brace, end_brace + 1))
    return spans


def _find_match_arms(src: str) -> list[tuple[int, int, int, int]]:
    """Return `(pat_start, pat_end, body_start, body_end)` for `match` arms."""
    arms: list[tuple[int, int, int, int]] = []
    n = len(src)
    for match in MATCH_KW_RE.finditer(src):
        pos = match.end()
        pd = bd = 0
        brace = -1
        while pos < n:
            ch = src[pos]
            if ch == "(":
                pd += 1
            elif ch == ")" and pd > 0:
                pd -= 1
            elif ch == "[":
                bd += 1
            elif ch == "]" and bd > 0:
                bd -= 1
            elif ch == "{" and pd == 0 and bd == 0:
                brace = pos
                break
            elif ch == ";" and pd == 0 and bd == 0:
                break
            pos += 1
        if brace == -1:
            continue
        end_brace = _find_matching(src, brace, "{", "}")
        if end_brace == -1:
            continue
        pos = brace + 1
        while pos < end_brace:
            while pos < end_brace and src[pos].isspace():
                pos += 1
            if pos >= end_brace:
                break
            pat_start = pos
            pd = bd = brd = 0
            arrow = -1
            while pos < end_brace:
                ch = src[pos]
                if ch == "(":
                    pd += 1
                elif ch == ")" and pd > 0:
                    pd -= 1
                elif ch == "[":
                    bd += 1
                elif ch == "]" and bd > 0:
                    bd -= 1
                elif ch == "{":
                    brd += 1
                elif ch == "}" and brd > 0:
                    brd -= 1
                elif pd == 0 and bd == 0 and brd == 0 and src.startswith("=>", pos):
                    arrow = pos
                    break
                pos += 1
            if arrow == -1:
                break
            pat_end = arrow
            body_start = arrow + 2
            pos = body_start
            while pos < end_brace and src[pos].isspace():
                pos += 1
            if pos < end_brace and src[pos] == "{":
                end_body = _find_matching(src, pos, "{", "}")
                if end_body == -1:
                    break
                body_end = end_body + 1
                pos = end_body + 1
                while pos < end_brace and src[pos].isspace():
                    pos += 1
                if pos < end_brace and src[pos] == ",":
                    pos += 1
            else:
                pd = bd = brd = 0
                while pos < end_brace:
                    ch = src[pos]
                    if ch == "(":
                        pd += 1
                    elif ch == ")" and pd > 0:
                        pd -= 1
                    elif ch == "[":
                        bd += 1
                    elif ch == "]" and bd > 0:
                        bd -= 1
                    elif ch == "{":
                        brd += 1
                    elif ch == "}" and brd > 0:
                        brd -= 1
                    elif pd == 0 and bd == 0 and brd == 0 and ch == ",":
                        break
                    pos += 1
                body_end = pos
                if pos < end_brace and src[pos] == ",":
                    pos += 1
            arms.append((pat_start, pat_end, body_start, body_end))
    return arms


def _collect_pattern_ranges(
    src: str, arms: list[tuple[int, int, int, int]]
) -> list[tuple[int, int]]:
    """Return index ranges in `src` that represent patterns (not value constructions)."""
    ranges = [(ps, pe) for ps, pe, _, _ in arms]
    n = len(src)
    for match in MATCHES_MACRO_RE.finditer(src):
        open_p = match.end() - 1
        end_p = _find_matching(src, open_p, "(", ")")
        if end_p == -1:
            continue
        pd = bd = brd = 0
        pos = open_p + 1
        while pos < end_p:
            ch = src[pos]
            if ch == "(":
                pd += 1
            elif ch == ")" and pd > 0:
                pd -= 1
            elif ch == "[":
                bd += 1
            elif ch == "]" and bd > 0:
                bd -= 1
            elif ch == "{":
                brd += 1
            elif ch == "}" and brd > 0:
                brd -= 1
            elif pd == 0 and bd == 0 and brd == 0 and ch == ",":
                ranges.append((pos + 1, end_p))
                break
            pos += 1
    for match in LET_KW_RE.finditer(src):
        pos = match.end()
        pd = bd = brd = 0
        while pos < n:
            ch = src[pos]
            if ch == "(":
                pd += 1
            elif ch == ")" and pd > 0:
                pd -= 1
            elif ch == "[":
                bd += 1
            elif ch == "]" and bd > 0:
                bd -= 1
            elif ch == "{":
                brd += 1
            elif ch == "}" and brd > 0:
                brd -= 1
            elif pd == 0 and bd == 0 and brd == 0:
                if (
                    ch == "="
                    and not src.startswith("=>", pos)
                    and (pos + 1 >= n or src[pos + 1] != "=")
                ):
                    ranges.append((match.end(), pos))
                    break
                if ch == ";":
                    break
            pos += 1
    return ranges


def _extract_direct_arm_callee(body: str) -> str | None:
    """If `body` is a single call `[path::]fn(...)` (optionally braced), return `fn`."""
    s = body.strip()
    if s.startswith("{") and s.endswith("}"):
        if _find_matching(s, 0, "{", "}") == len(s) - 1:
            s = s[1:-1].strip()
    match = ARM_DIRECT_CALL_PREFIX_RE.match(s)
    if not match:
        return None
    open_p = match.end() - 1
    end_p = _find_matching(s, open_p, "(", ")")
    if end_p == -1:
        return None
    if s[end_p + 1 :].strip():
        return None
    return match.group(1)


def _strip_match_guard(pat: str) -> str:
    """Strip a trailing top-level `if <guard>` from a `match` arm pattern."""
    pd = bd = brd = 0
    for idx in range(len(pat)):
        ch = pat[idx]
        if ch == "(":
            pd += 1
        elif ch == ")" and pd > 0:
            pd -= 1
        elif ch == "[":
            bd += 1
        elif ch == "]" and bd > 0:
            bd -= 1
        elif ch == "{":
            brd += 1
        elif ch == "}" and brd > 0:
            brd -= 1
        elif pd == 0 and bd == 0 and brd == 0 and pat.startswith("if", idx):
            prev = pat[idx - 1] if idx > 0 else " "
            nxt = pat[idx + 2] if idx + 2 < len(pat) else " "
            if not _is_ident_char(prev) and not _is_ident_char(nxt):
                return pat[:idx]
    return pat


def collect_production_refs(crates_dir: Path) -> dict[str, list[tuple[str, int, str]]]:
    """Return mapping `short_name -> [(rel_path, line, kind), ...]` for non-test `crates/`."""
    refs, _, _ = _analyze_production_crates(crates_dir)
    return refs


def _analyze_production_crates(
    crates_dir: Path,
) -> tuple[
    dict[str, list[tuple[str, int, str]]],
    set[tuple[str, str]],
    dict[str, list[tuple[str, str] | None]],
]:
    """Analyze non-test `crates/` for refs, constructed enum variants, and match-arm dispatch."""
    refs: dict[str, list[tuple[str, int, str]]] = defaultdict(list)
    constructed_variants: set[tuple[str, str]] = set()
    direct_arm_occs: dict[str, list[tuple[tuple[str, str], ...] | None]] = defaultdict(list)
    enclosing_fns: dict[str, set[str | None]] = defaultdict(set)

    for path in sorted(crates_dir.rglob("*.rs")):
        rel = path.relative_to(crates_dir)
        if is_test_rust_path(rel):
            continue
        cleaned_with_fn = strip_use_items(
            strip_cfg_test_items(strip_comments_and_strings(path.read_text(encoding="utf-8")))
        )
        if not cleaned_with_fn:
            continue
        fn_spans = _find_fn_spans(cleaned_with_fn)
        cleaned = strip_fn_defs(cleaned_with_fn)
        arms = _find_match_arms(cleaned)
        pat_ranges = _collect_pattern_ranges(cleaned, arms)

        def _in_pattern(idx: int) -> bool:
            return any(start <= idx < end for start, end in pat_ranges)

        for match in ENUM_VARIANT_RE.finditer(cleaned):
            if not _in_pattern(match.start()):
                constructed_variants.add((match.group(1), match.group(2)))

        rel_str = str(Path("crates") / rel)
        seen_in_file: set[str] = set()
        seen_positions: set[tuple[str, int]] = set()
        for kind, regex in (("call", CALL_RE), ("fn_ref", FN_REF_RE)):
            for match in regex.finditer(cleaned):
                name = match.group(1)
                pos = match.start(1)
                if (name, pos) in seen_positions:
                    continue
                seen_positions.add((name, pos))
                if name not in seen_in_file:
                    seen_in_file.add(name)
                    line_no = cleaned.count("\n", 0, pos) + 1
                    refs[name].append((rel_str, line_no, kind))

                containing = [arm for arm in arms if arm[2] <= pos < arm[3]]
                if containing:
                    inner = min(containing, key=lambda arm: arm[3] - arm[2])
                    callee = _extract_direct_arm_callee(cleaned[inner[2] : inner[3]])
                    if callee == name:
                        pat = _strip_match_guard(cleaned[inner[0] : inner[1]])
                        variants = tuple(ENUM_VARIANT_RE.findall(pat))
                        direct_arm_occs[name].append(variants if variants else None)
                    else:
                        direct_arm_occs[name].append(None)
                else:
                    direct_arm_occs[name].append(None)

                enc = [fn_name for fn_name, start, end in fn_spans if start <= pos < end]
                enclosing_fns[name].add(enc[-1] if enc else None)

    def _arm_only_variants(
        fn_name: str, seen: set[str] | None = None
    ) -> list[tuple[str, str]] | None:
        if seen is None:
            seen = set()
        if fn_name in seen:
            return None
        seen.add(fn_name)
        occs = direct_arm_occs.get(fn_name, [])
        if not occs:
            return None
        if all(variants is not None for variants in occs):
            return [pair for variants in occs if variants is not None for pair in variants]
        callers = enclosing_fns.get(fn_name, set())
        if len(callers) == 1 and None not in callers:
            caller = next(iter(callers))
            if caller is not None and caller != fn_name:
                return _arm_only_variants(caller, seen)
        return None

    arm_only_by_name: dict[str, list[tuple[str, str]]] = {}
    for name in refs:
        variants = _arm_only_variants(name)
        if variants:
            arm_only_by_name[name] = variants

    return refs, constructed_variants, arm_only_by_name


def find_unwired_roots(
    proofs_units_dir: Path, crates_dir: Path
) -> tuple[list[SpecRoot], list[SpecRoot], dict[str, list[tuple[str, int, str]]]]:
    roots = collect_verified_roots(proofs_units_dir)
    refs, constructed_variants, arm_only_by_name = _analyze_production_crates(crates_dir)
    unwired: list[SpecRoot] = []
    for spec in roots:
        if not refs.get(spec.short_name):
            unwired.append(spec)
            continue
        variants = arm_only_by_name.get(spec.short_name)
        if variants and not any(pair in constructed_variants for pair in variants):
            unwired.append(spec)
    return roots, unwired, refs


class VerifiedRootsWiredSelfTest(unittest.TestCase):
    def _run_case(
        self,
        root_name: str,
        rust_files: dict[str, str],
    ) -> list[SpecRoot]:
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            contract = base / "proofs" / "Units" / "Demo" / "Contract.lean"
            contract.parent.mkdir(parents=True)
            contract.write_text(
                f'@[qedup.spec id := "demo_spec", root := "{root_name}"]\n'
                "def DemoSpec : Prop := True\n",
                encoding="utf-8",
            )
            crates_dir = base / "crates"
            for rel, body in rust_files.items():
                target = crates_dir / rel
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(body, encoding="utf-8")
            _, unwired, _ = find_unwired_roots(base / "proofs" / "Units", crates_dir)
            return unwired

    def test_rejects_unwired_dead_root(self) -> None:
        unwired = self._run_case(
            "demo::dead_fn",
            {"demo/src/lib.rs": "pub fn dead_fn(x: u32) -> u32 { x + 1 }\n"},
        )
        self.assertEqual([r.root for r in unwired], ["demo::dead_fn"])

    def test_rejects_test_only_caller_in_tests_dir(self) -> None:
        unwired = self._run_case(
            "demo::foo",
            {
                "demo/src/lib.rs": "pub fn foo(x: u32) -> u32 { x }\n",
                "demo/tests/integration.rs": "fn t() { assert_eq!(demo::foo(1), 1); }\n",
                "demo/src/tests/helper.rs": "pub fn h() { crate::foo(2); }\n",
                "demo/src/tests_support/mock.rs": "pub fn m() { crate::foo(3); }\n",
                "demo/src/tests_support.rs": "pub fn ms() { crate::foo(4); }\n",
                "demo/src/test_support.rs": "pub fn mt() { crate::foo(5); }\n",
                "demo/src/foo_tests.rs": "fn ft() { crate::foo(6); }\n",
                "demo/src/tests.rs": "fn tt() { crate::foo(7); }\n",
            },
        )
        self.assertEqual([r.root for r in unwired], ["demo::foo"])

    def test_rejects_caller_inside_cfg_test_mod_and_all_test(self) -> None:
        unwired = self._run_case(
            "demo::bar",
            {
                "demo/src/lib.rs": (
                    "pub fn bar(x: u32) -> u32 { x }\n"
                    "#[cfg(test)]\n"
                    "#[allow(dead_code)]\n"
                    "mod tests {\n"
                    "    use super::*;\n"
                    "    #[test]\n"
                    "    fn it_works() { assert_eq!(bar(1), 1); }\n"
                    "}\n"
                    '#[cfg(all(unix, test))]\n'
                    "fn extra_test_helper() { let _ = bar(2); }\n"
                    "#[cfg(test)]\n"
                    "const TEST_VAL: u32 = { bar(3) };\n"
                    "#[cfg(test)]\n"
                    "mod ext_tests;\n"
                ),
            },
        )
        self.assertEqual([r.root for r in unwired], ["demo::bar"])

    def test_rejects_comment_and_string_only_mentions(self) -> None:
        unwired = self._run_case(
            "demo::baz",
            {
                "demo/src/lib.rs": (
                    "/// Calls baz(1) conceptually.\n"
                    "// baz(2)\n"
                    "/* outer /* inner baz(3) */ still comment baz(4) */\n"
                    "pub fn baz(x: u32) -> u32 { x }\n"
                    'pub fn msg() -> &\'static str { "baz(5)" }\n'
                    'pub fn raw_msg() -> &\'static str { r#"baz(6)"# }\n'
                ),
            },
        )
        self.assertEqual([r.root for r in unwired], ["demo::baz"])

    def test_rejects_use_only_import(self) -> None:
        unwired = self._run_case(
            "demo::qux",
            {
                "demo/src/lib.rs": (
                    "mod inner { pub fn qux(x: u32) -> u32 { x } }\n"
                    "pub use crate::inner::{\n"
                    "    qux,\n"
                    "};\n"
                ),
            },
        )
        self.assertEqual([r.root for r in unwired], ["demo::qux"])

    def test_accepts_direct_call(self) -> None:
        unwired = self._run_case(
            "demo::foo",
            {
                "demo/src/lib.rs": (
                    "pub fn foo(x: u32) -> u32 { x }\n"
                    "pub fn caller<'a>(s: &'a str, x: u32) -> u32 { let _ = s; foo(x) }\n"
                ),
            },
        )
        self.assertEqual(unwired, [])

    def test_accepts_method_call_and_turbofish(self) -> None:
        unwired = self._run_case(
            "demo::check_it",
            {
                "demo/src/lib.rs": (
                    "pub struct S;\n"
                    "impl S { pub fn check_it(&self) -> bool { true } }\n"
                    "pub fn caller(s: &S) -> bool { s.check_it() }\n"
                ),
            },
        )
        self.assertEqual(unwired, [])

        unwired_tf = self._run_case(
            "demo::parse_val",
            {
                "demo/src/lib.rs": (
                    "pub fn parse_val<T: Default>() -> T { T::default() }\n"
                    "pub fn caller() -> u32 { parse_val::<u32>() }\n"
                ),
            },
        )
        self.assertEqual(unwired_tf, [])

    def test_accepts_fn_value_refs(self) -> None:
        for snippet in (
            "pub fn ok(xs: &[u8]) -> bool { xs.iter().copied().all(valid_b) }\n",
            "pub fn ok(xs: &[u8]) -> Vec<bool> { xs.iter().copied().map(mod_a::valid_b).collect() }\n",
            "pub fn ok(xs: &[u8]) -> bool { combine(xs, valid_b) }\n",
            "pub fn ok(xs: &[u8]) -> bool { combine(xs, valid_b, true) }\n",
        ):
            unwired = self._run_case(
                "demo::valid_b",
                {"demo/src/lib.rs": "pub fn valid_b(b: u8) -> bool { b > 0 }\n" + snippet},
            )
            self.assertEqual(unwired, [], msg=f"failed for snippet: {snippet}")

    def test_rejects_struct_field_only(self) -> None:
        unwired = self._run_case(
            "demo::field_only",
            {
                "demo/src/lib.rs": (
                    "pub fn field_only() -> bool { true }\n"
                    "pub struct S { pub field_only: bool }\n"
                    "pub fn mk(v: bool) -> S { S { field_only: v } }\n"
                ),
            },
        )
        self.assertEqual([r.root for r in unwired], ["demo::field_only"])

    def test_rejects_unconstructed_enum_dispatch_variant(self) -> None:
        base_lib = (
            "pub enum AccessInput { Exec(u32), Egress(u32) }\n"
            "pub fn handle_exec(x: u32) -> u32 { x }\n"
            "pub fn handle_egress(x: u32) -> u32 { x + 1 }\n"
            "pub fn handle_access(inp: AccessInput) -> u32 {\n"
            "    match inp {\n"
            "        AccessInput::Exec(x) => handle_exec(x),\n"
            "        AccessInput::Egress(x) => {\n"
            "            handle_egress(x)\n"
            "        }\n"
            "    }\n"
            "}\n"
            "pub fn prod_exec() -> u32 { handle_access(AccessInput::Exec(1)) }\n"
        )
        unwired = self._run_case(
            "demo::handle_egress",
            {
                "demo/src/lib.rs": base_lib,
                "demo/src/tests_support.rs": "pub fn t1() { let _ = crate::AccessInput::Egress(2); }\n",
                "demo/src/test_support.rs": "pub fn t2() { let _ = crate::AccessInput::Egress(3); }\n",
            },
        )
        self.assertEqual([r.root for r in unwired], ["demo::handle_egress"])

        unwired_with_prod = self._run_case(
            "demo::handle_egress",
            {
                "demo/src/lib.rs": base_lib,
                "demo/src/service.rs": "pub fn wire() -> crate::AccessInput { crate::AccessInput::Egress(4) }\n",
            },
        )
        self.assertEqual(unwired_with_prod, [])

    def test_rejects_indirect_unconstructed_enum_dispatch_variant(self) -> None:
        lib = (
            "pub enum AccessInput { Egress(u32) }\n"
            "pub fn egress_core(x: u32) -> u32 { x + 1 }\n"
            "pub fn handle_egress(x: u32) -> u32 { egress_core(x) }\n"
            "pub fn handle_access(inp: AccessInput) -> u32 {\n"
            "    match inp {\n"
            "        AccessInput::Egress(x) => handle_egress(x),\n"
            "    }\n"
            "}\n"
        )
        unwired = self._run_case("demo::egress_core", {"demo/src/lib.rs": lib})
        self.assertEqual([r.root for r in unwired], ["demo::egress_core"])

        wired = self._run_case(
            "demo::egress_core",
            {
                "demo/src/lib.rs": lib,
                "demo/src/service.rs": "pub fn wire() -> crate::AccessInput { crate::AccessInput::Egress(9) }\n",
            },
        )
        self.assertEqual(wired, [])


def run_self_test() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(VerifiedRootsWiredSelfTest)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    return 0 if result.wasSuccessful() else 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify every @[qedup.spec ... root := ...] has a production caller in crates/."
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run built-in red-team unit tests and exit.",
    )
    args = parser.parse_args(argv)
    if args.self_test:
        return run_self_test()

    roots, unwired, _ = find_unwired_roots(ROOT / "proofs" / "Units", ROOT / "crates")
    if unwired:
        print(
            f"verified_roots_wired: FAIL ({len(unwired)}/{len(roots)} unwired verified roots):",
            file=sys.stderr,
        )
        for spec in unwired:
            spec_label = f" [{spec.spec_id}]" if spec.spec_id else ""
            print(f"  - {spec.root}{spec_label} ({spec.source})", file=sys.stderr)
        return 1

    print(f"verified_roots_wired: OK ({len(roots)}/{len(roots)} unique verified roots wired)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
