#!/usr/bin/env python3
"""Verify completeness and disjointness of V9 top-level composition.

Statically parses all `@[qedup.spec]` and `@[qedup.property]` declarations under
`proofs/{Units,Models,Properties}/`, recursively expands the conjunction trees of
`V9CrashSafeLifecyclePersistence` and `V9IsolationAndAccessContainment` down to
leaf propositions, and enforces:

  - class1_internal_duplicates == 0
  - class2_internal_duplicates == 0
  - cross_class_overlap == 0
  - orphaned_unit_specs == 0
  - orphaned_model_specs == 0 (all `@[qedup.spec]` leaves in `proofs/Models/*.lean`)
  - orphaned_properties == 0 (outside the explicit 6-item allowlist)
  - uncovered_dispatcher_leaves == 0 (every leaf of `V9RefinementDispatcherContracts` covered in Class 1 ∪ Class 2)

Run `--self-test` to execute unit tests verifying duplicate, cross-class overlap,
and orphan detection.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
import re
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]

CLASS1_ROOT = "V9CrashSafeLifecyclePersistence"
CLASS2_ROOT = "V9IsolationAndAccessContainment"
MASTER_ROOT = "V9SystemCompositionMaster"

ALLOWLIST_STANDALONE_PROPERTIES = frozenset(
    {
        "V9EndToEndWithTcbBoundaries",
        "V9EndToEndReachabilityWitness",
        "V9RefinementDispatcherContracts",
        "V9CounterexampleM1Rejected",
        "V9CounterexampleM2Rejected",
        "V9CounterexampleM3Rejected",
    }
)

QEDUP_ATTR_HEAD_RE = re.compile(r"@\[qedup\.(spec|property)\b")
DECL_HEADER_RE = re.compile(
    r"^(?:private\s+|protected\s+)?(def|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)\b",
    re.MULTILINE,
)
IDENT_PATH_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_'.]*$")
NON_CONJUNCTION_KW_RE = re.compile(r"(?:∀|∃|→|↔|\b(?:fun|match|let|if|by)\b)")
TOP_LEVEL_CMD_RE = re.compile(
    r"^(?:@\[|theorem\b|def\b|abbrev\b|private\b|protected\b|end\b|namespace\b|"
    r"section\b|inductive\b|structure\b|instance\b|open\b|variable\b|set_option\b|#)",
    re.MULTILINE,
)


def _iter_qedup_attrs(cleaned: str) -> list[tuple[str, int]]:
    """Return `(kind, attr_end_index)` for each `@[qedup.spec ...]` / `@[qedup.property ...]`.

    Handles nested `[...]` brackets (e.g. `uses := [...]`) and double-quoted strings.
    """
    results: list[tuple[str, int]] = []
    pos = 0
    n = len(cleaned)
    while True:
        m = QEDUP_ATTR_HEAD_RE.search(cleaned, pos)
        if not m:
            break
        kind = m.group(1)
        depth = 1
        i = m.end()
        in_str = False
        while i < n and depth > 0:
            ch = cleaned[i]
            if in_str:
                if ch == "\\":
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
            else:
                if ch == '"':
                    in_str = True
                elif ch == "[":
                    depth += 1
                elif ch == "]":
                    depth -= 1
            i += 1
        if depth == 0:
            results.append((kind, i))
        pos = i
    return results


@dataclass(frozen=True)
class DeclInfo:
    name: str
    kind: str | None  # "unit_spec", "model_spec", "property", or None (unannotated helper def/abbrev)
    rel_path: str
    conjuncts: tuple[str, ...] | None  # non-None iff body is a pure conjunction of identifiers
    is_prop_annotated: bool


def strip_lean_comments(text: str) -> str:
    """Strip Lean `--` line comments and nested `/- ... -/` block comments.

    Respects double-quoted string literals so `--` or `/-` inside strings
    (e.g. `@[qedup.property id := "a--b"]`) never corrupts scanning.
    """
    out: list[str] = []
    i = 0
    n = len(text)
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
            continue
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


def _strip_outer_parens(expr: str) -> str:
    expr = expr.strip()
    while expr.startswith("(") and expr.endswith(")"):
        depth = 0
        wraps_all = True
        for idx, ch in enumerate(expr):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(expr) - 1:
                    wraps_all = False
                    break
        if wraps_all and depth == 0:
            expr = expr[1:-1].strip()
        else:
            break
    return expr


def _split_top_level_and(body: str) -> list[str]:
    """Split `body` on top-level `∧` operators (paren depth 0)."""
    parts: list[str] = []
    depth = 0
    start = 0
    for idx, ch in enumerate(body):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth = max(0, depth - 1)
        elif ch == "∧" and depth == 0:
            parts.append(body[start:idx].strip())
            start = idx + 1
    parts.append(body[start:].strip())
    return parts


def parse_pure_conjunction(body: str, allow_mixed_top_level: bool = False) -> tuple[str, ...] | None:
    """Return short identifier names if `body` is a conjunction of identifiers.

    When `allow_mixed_top_level=False` (default), returns `None` if any top-level
    part contains quantified/equational/leaf syntax (`∀`, `∃`, `→`, `↔`, `fun`,
    `match`, `let`, `if`, `by`). When `allow_mixed_top_level=True` (used for
    `@[qedup.property]` definitions such as `(∀ ..., ...) ∧ SubMaster`), keeps
    any bare identifier top-level conjuncts and drops opaque parenthesized clauses.
    """
    body = _strip_outer_parens(body.strip())
    if not body:
        return None
    parts = _split_top_level_and(body)
    if not allow_mixed_top_level and NON_CONJUNCTION_KW_RE.search(body):
        return None
    if len(parts) == 1:
        p = _strip_outer_parens(parts[0])
        if IDENT_PATH_RE.match(p):
            return (p.split(".")[-1],)
        return None
    items: list[str] = []
    saw_opaque = False
    for part in parts:
        p = _strip_outer_parens(part)
        if not p or p == body:
            return None
        if IDENT_PATH_RE.match(p):
            items.append(p.split(".")[-1])
        elif "∧" in p and not NON_CONJUNCTION_KW_RE.search(p):
            sub = parse_pure_conjunction(p, allow_mixed_top_level=False)
            if sub is None:
                if allow_mixed_top_level:
                    saw_opaque = True
                else:
                    return None
            else:
                items.extend(sub)
        elif allow_mixed_top_level:
            # In a mixed property like `(SpecA ∧ ∀ ..., ...) ∧ SubMaster`:
            # - parenthesized opaque clauses are inspected recursively;
            # - an unparenthesized quantifier/binder stops scanning *subsequent*
            #   parts (since its bound vars could scope over later `∧` terms)
            #   while keeping any bare identifiers already collected to its left.
            raw = part.strip()
            if raw.startswith("(") and raw.endswith(")"):
                inner = parse_pure_conjunction(p, allow_mixed_top_level=True)
                if inner is not None:
                    items.extend(inner)
                saw_opaque = True
            else:
                saw_opaque = True
                break
        else:
            return None
    if saw_opaque and not items:
        return None
    return tuple(items) if items else None


def _extract_body_after(cleaned: str, start_idx: int) -> str:
    """Extract the Lean expression body starting at `start_idx` until the next top-level command."""
    rest = cleaned[start_idx:]
    m = TOP_LEVEL_CMD_RE.search(rest)
    if m and m.start() > 0:
        return rest[: m.start()].strip()
    if m and m.start() == 0:
        # Handle same-line or immediate token cleanly by looking after first newline.
        nl = rest.find("\n")
        if nl == -1:
            return rest.strip()
        m2 = TOP_LEVEL_CMD_RE.search(rest[nl + 1 :])
        if m2:
            return rest[: nl + 1 + m2.start()].strip()
    return rest.strip()


def _find_top_level_assign(tail: str) -> int | None:
    """Return index of first `:=` outside parens/braces/brackets/strings before next command."""
    cmd_m = TOP_LEVEL_CMD_RE.search(tail)
    limit = cmd_m.start() if cmd_m else len(tail)
    i = 0
    depth = 0
    in_str = False
    while i < limit:
        ch = tail[i]
        if in_str:
            if ch == "\\":
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
        elif ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and i + 1 < limit and tail[i + 1] == "=":
            return i
        i += 1
    return None


def _extract_decl_body_for_name(cleaned: str, name_end: int) -> str | None:
    """Find `:=` belonging to the declaration whose identifier ends at `name_end`."""
    tail = cleaned[name_end:]
    eq_idx = _find_top_level_assign(tail)
    if eq_idx is None:
        return None
    header_between = tail[:eq_idx]
    # Only treat as a Prop bundle if `: Prop` / `: _root_.Prop` appears (or no `:` at all).
    if ":" in header_between and not re.search(r":\s*(?:_root_\.)?Prop\b", header_between):
        return None
    return _extract_body_after(cleaned, name_end + eq_idx + 2)


def _parse_file(path: Path, proofs_root: Path) -> list[DeclInfo]:
    text = path.read_text(encoding="utf-8")
    cleaned = strip_lean_comments(text)
    rel = path.relative_to(proofs_root).as_posix()
    in_units = rel.startswith("Units/")
    in_models = rel.startswith("Models/")

    # First locate all `@[qedup.spec]` / `@[qedup.property]` spans (balanced brackets)
    # and associate with the immediately following declaration.
    attr_for_decl_pos: dict[int, str] = {}
    for attr_kind, attr_end in _iter_qedup_attrs(cleaned):
        after = cleaned[attr_end:]
        ws_skip = re.match(r"(?:\s|@\[[^\]]*\])*", after, re.DOTALL)
        offset = ws_skip.end() if ws_skip else 0
        decl_m = re.match(
            r"(?:private\s+|protected\s+)?(?:def|abbrev|theorem)\s+([A-Za-z_][A-Za-z0-9_']*)\b",
            after[offset:],
        )
        if decl_m:
            decl_start = attr_end + offset
            name_start = decl_start + decl_m.start(1)
            attr_for_decl_pos[name_start] = (
                "unit_spec" if (attr_kind == "spec" and in_units) else (
                    "model_spec" if (attr_kind == "spec" and in_models) else (
                        "property" if attr_kind == "property" else "spec"
                    )
                )
            )

    decls: list[DeclInfo] = []
    seen_name_starts: set[int] = set()
    for m in DECL_HEADER_RE.finditer(cleaned):
        name_start = m.start(2)
        name = m.group(2)
        seen_name_starts.add(name_start)
        raw_kind = attr_for_decl_pos.get(name_start)
        body = _extract_decl_body_for_name(cleaned, m.end(2))
        conj = (
            parse_pure_conjunction(body, allow_mixed_top_level=(raw_kind == "property"))
            if body is not None
            else None
        )
        # Only treat `def`/`abbrev` with a pure conjunction of >= 1 identifiers as expandable if
        # it is either unannotated or a `@[qedup.property]`; never expand a `@[qedup.spec]`.
        if raw_kind in {"unit_spec", "model_spec"}:
            conj = None
        decls.append(
            DeclInfo(
                name=name,
                kind=raw_kind,
                rel_path=rel,
                conjuncts=conj,
                is_prop_annotated=(raw_kind in {"unit_spec", "model_spec", "property"}),
            )
        )

    # Also capture any `@[qedup.spec]` / `@[qedup.property]` attached to a `theorem`.
    for name_start, raw_kind in attr_for_decl_pos.items():
        if name_start in seen_name_starts:
            continue
        nm = re.match(r"([A-Za-z_][A-Za-z0-9_']*)", cleaned[name_start:])
        if nm:
            decls.append(
                DeclInfo(
                    name=nm.group(1),
                    kind=raw_kind,
                    rel_path=rel,
                    conjuncts=None,
                    is_prop_annotated=(raw_kind in {"unit_spec", "model_spec", "property"}),
                )
            )
    return decls


def scan_proofs(
    proofs_root: Path,
) -> tuple[
    dict[str, list[DeclInfo]],
    dict[str, DeclInfo],
    dict[str, DeclInfo],
    dict[str, DeclInfo],
]:
    by_name: dict[str, list[DeclInfo]] = defaultdict(list)
    unit_specs: dict[str, DeclInfo] = {}
    model_specs: dict[str, DeclInfo] = {}
    properties: dict[str, DeclInfo] = {}
    collisions: list[str] = []

    for sub in ("Units", "Models", "Properties"):
        sub_dir = proofs_root / sub
        if not sub_dir.exists():
            continue
        for path in sorted(sub_dir.rglob("*.lean")):
            for decl in _parse_file(path, proofs_root):
                by_name[decl.name].append(decl)
                if decl.kind == "unit_spec":
                    if decl.name in unit_specs and unit_specs[decl.name].rel_path != decl.rel_path:
                        collisions.append(
                            f"unit_spec '{decl.name}' collides across "
                            f"{unit_specs[decl.name].rel_path} and {decl.rel_path}"
                        )
                    unit_specs[decl.name] = decl
                elif decl.kind == "model_spec":
                    if decl.name in model_specs and model_specs[decl.name].rel_path != decl.rel_path:
                        collisions.append(
                            f"model_spec '{decl.name}' collides across "
                            f"{model_specs[decl.name].rel_path} and {decl.rel_path}"
                        )
                    model_specs[decl.name] = decl
                elif decl.kind == "property":
                    if decl.name in properties and properties[decl.name].rel_path != decl.rel_path:
                        collisions.append(
                            f"property '{decl.name}' collides across "
                            f"{properties[decl.name].rel_path} and {decl.rel_path}"
                        )
                    properties[decl.name] = decl

    if collisions:
        raise ValueError("Short-name declaration collisions detected:\n  " + "\n  ".join(collisions))

    return by_name, unit_specs, model_specs, properties


def _pick_expandable_decl(by_name: dict[str, list[DeclInfo]], name: str) -> DeclInfo | None:
    cands = by_name.get(name, [])
    if not cands:
        return None
    # Prefer a declaration from Properties/ when disambiguating, otherwise any expandable one.
    for d in cands:
        if d.rel_path.startswith("Properties/") and d.conjuncts is not None:
            return d
    for d in cands:
        if d.conjuncts is not None:
            return d
    return cands[0]


def expand_conjunction_tree(
    root_name: str,
    by_name: dict[str, list[DeclInfo]],
) -> tuple[list[str], set[str]]:
    """Expand `root_name` recursively down to leaf proposition names.

    Returns `(leaf_occurrences, visited_names)` where `leaf_occurrences` preserves
    multiplicities so duplicate inclusions are detected, and `visited_names` records
    every intermediate and leaf declaration reached.
    """
    leaves: list[str] = []
    visited: set[str] = set()

    def walk(name: str, stack: set[str]) -> None:
        visited.add(name)
        if name in stack:
            # Cycle guard (should not occur in valid Lean definitions).
            leaves.append(name)
            return
        decl = _pick_expandable_decl(by_name, name)
        if decl is None or decl.conjuncts is None:
            leaves.append(name)
            return
        # Single-item pure alias (e.g., `def A := B`) expands directly to B.
        if len(decl.conjuncts) == 1 and decl.conjuncts[0] == name:
            leaves.append(name)
            return
        new_stack = stack | {name}
        for child in decl.conjuncts:
            walk(child, new_stack)

    walk(root_name, set())
    return leaves, visited


@dataclass(frozen=True)
class AuditResult:
    class1_leaves: list[str]
    class2_leaves: list[str]
    class1_internal_duplicates: dict[str, int]
    class2_internal_duplicates: dict[str, int]
    cross_class_overlap: list[str]
    orphaned_unit_specs: list[tuple[str, str]]
    model_specs_total: int
    orphaned_model_specs: list[tuple[str, str]]
    dispatcher_bundle_leaves: list[str]
    uncovered_dispatcher_leaves: list[str]
    orphaned_properties: list[tuple[str, str]]
    master_root_issues: list[str]

    @property
    def ok(self) -> bool:
        return (
            not self.class1_internal_duplicates
            and not self.class2_internal_duplicates
            and not self.cross_class_overlap
            and not self.orphaned_unit_specs
            and not self.orphaned_model_specs
            and not self.uncovered_dispatcher_leaves
            and not self.orphaned_properties
            and not self.master_root_issues
        )


def audit_proofs(
    proofs_root: Path,
    class1_root: str = CLASS1_ROOT,
    class2_root: str = CLASS2_ROOT,
    master_root: str = MASTER_ROOT,
    allowlist: frozenset[str] = ALLOWLIST_STANDALONE_PROPERTIES,
) -> AuditResult:
    by_name, unit_specs, model_specs, properties = scan_proofs(proofs_root)

    if class1_root not in by_name:
        raise ValueError(f"Missing Class 1 root declaration: {class1_root}")
    if class2_root not in by_name:
        raise ValueError(f"Missing Class 2 root declaration: {class2_root}")

    c1_leaves, c1_visited = expand_conjunction_tree(class1_root, by_name)
    c2_leaves, c2_visited = expand_conjunction_tree(class2_root, by_name)

    c1_counts = Counter(c1_leaves)
    c2_counts = Counter(c2_leaves)
    c1_dups = {k: v for k, v in sorted(c1_counts.items()) if v > 1}
    c2_dups = {k: v for k, v in sorted(c2_counts.items()) if v > 1}
    overlap = sorted(set(c1_leaves) & set(c2_leaves))

    covered = c1_visited | c2_visited | {master_root}
    orphaned_units = sorted(
        (name, info.rel_path)
        for name, info in unit_specs.items()
        if name not in covered
    )
    orphaned_models = sorted(
        (name, info.rel_path)
        for name, info in model_specs.items()
        if name not in covered
    )
    orphaned_props = sorted(
        (name, info.rel_path)
        for name, info in properties.items()
        if name not in covered and name not in allowlist
    )

    # Ensure allowlisted counterexample bundles contain only conjuncts already
    # covered inside Class 1 or Class 2 leaves.
    all_leaves = set(c1_leaves) | set(c2_leaves)
    for cx_name in sorted(allowlist):
        if not cx_name.startswith("V9Counterexample") or cx_name not in properties:
            continue
        cx_decl = properties[cx_name]
        if cx_decl.conjuncts is None:
            orphaned_props.append((cx_name, f"{cx_decl.rel_path} (unparseable counterexample bundle)"))
            continue
        missing = [leaf for leaf in cx_decl.conjuncts if leaf not in all_leaves]
        if missing:
            orphaned_props.append((cx_name, f"{cx_decl.rel_path} (uncovered conjuncts: {','.join(missing)})"))

    # Ensure `V9RefinementDispatcherContracts` (when present) parses cleanly and every
    # leaf conjunct is already covered inside Class 1 ∪ Class 2 with zero duplicates.
    dispatcher_leaves: list[str] = []
    uncovered_dispatcher: list[str] = []
    dispatcher_name = "V9RefinementDispatcherContracts"
    if dispatcher_name in properties:
        disp_decl = properties[dispatcher_name]
        if disp_decl.conjuncts is None:
            orphaned_props.append(
                (dispatcher_name, f"{disp_decl.rel_path} (unparseable dispatcher bundle)")
            )
        else:
            dispatcher_leaves, _ = expand_conjunction_tree(dispatcher_name, by_name)
            disp_counts = Counter(dispatcher_leaves)
            disp_dups = sorted(k for k, v in disp_counts.items() if v > 1)
            if disp_dups:
                orphaned_props.append(
                    (
                        dispatcher_name,
                        f"{disp_decl.rel_path} (duplicate dispatcher leaves: {','.join(disp_dups)})",
                    )
                )
            uncovered_dispatcher = sorted(
                leaf for leaf in set(dispatcher_leaves) if leaf not in all_leaves
            )

    master_issues: list[str] = []
    if master_root not in by_name:
        master_issues.append(f"missing master root declaration: {master_root}")
    else:
        master_decl = _pick_expandable_decl(by_name, master_root)
        if master_decl is None or master_decl.kind != "property" or not master_decl.is_prop_annotated:
            master_issues.append(f"{master_root} must be annotated with @[qedup.property]")
        elif master_decl.conjuncts is None:
            master_issues.append(f"{master_root} is not a pure conjunction of identifiers")
        elif master_decl.conjuncts != (class1_root, class2_root):
            master_issues.append(
                f"{master_root} conjuncts {master_decl.conjuncts} != ({class1_root!r}, {class2_root!r})"
            )
        else:
            master_leaves, _ = expand_conjunction_tree(master_root, by_name)
            expected_leaves = c1_leaves + c2_leaves
            if master_leaves != expected_leaves:
                master_issues.append(
                    f"{master_root} expands to {len(master_leaves)} leaves != expected {len(expected_leaves)}"
                )

    return AuditResult(
        class1_leaves=c1_leaves,
        class2_leaves=c2_leaves,
        class1_internal_duplicates=c1_dups,
        class2_internal_duplicates=c2_dups,
        cross_class_overlap=overlap,
        orphaned_unit_specs=orphaned_units,
        model_specs_total=len(model_specs),
        orphaned_model_specs=orphaned_models,
        dispatcher_bundle_leaves=dispatcher_leaves,
        uncovered_dispatcher_leaves=uncovered_dispatcher,
        orphaned_properties=orphaned_props,
        master_root_issues=master_issues,
    )


class CheckV9CompositionSelfTest(unittest.TestCase):
    def _write(self, base: Path, rel: str, content: str) -> None:
        p = base / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")

    def test_clean_disjoint_complete_passes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write(
                root,
                "Units/A/Contract.lean",
                '@[qedup.spec id := "a1"]\ndef SpecA1 : Prop := ∀ x : Nat, x = x\n'
                '@[qedup.spec id := "a2"]\ndef SpecA2 : Prop := ∀ x : Nat, x + 0 = x\n',
            )
            self._write(
                root,
                "Properties/Comp.lean",
                '@[qedup.property id := "bundle_a"]\ndef BundleA : Prop := SpecA1\n'
                '@[qedup.property id := "c1"]\ndef V9CrashSafeLifecyclePersistence : Prop := BundleA\n'
                '@[qedup.property id := "c2"]\ndef V9IsolationAndAccessContainment : Prop := SpecA2\n'
                '@[qedup.property id := "m"]\ndef V9SystemCompositionMaster : Prop :=\n'
                "  V9CrashSafeLifecyclePersistence ∧ V9IsolationAndAccessContainment\n"
                '@[qedup.property id := "e2e"]\ndef V9EndToEndWithTcbBoundaries : Prop := ∀ x : Nat, x = x\n',
            )
            res = audit_proofs(root)
            self.assertTrue(res.ok, f"Expected clean pass, got {res}")

    def test_detects_class1_internal_duplicate(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write(
                root,
                "Units/A/Contract.lean",
                '@[qedup.spec id := "a1"]\ndef SpecA1 : Prop := ∀ x : Nat, x = x\n'
                '@[qedup.spec id := "a2"]\ndef SpecA2 : Prop := ∀ x : Nat, x = x\n',
            )
            self._write(
                root,
                "Properties/Comp.lean",
                '@[qedup.property id := "b"]\ndef Bundle : Prop := SpecA1\n'
                '@[qedup.property id := "c1"]\ndef V9CrashSafeLifecyclePersistence : Prop := Bundle ∧ SpecA1\n'
                '@[qedup.property id := "c2"]\ndef V9IsolationAndAccessContainment : Prop := SpecA2\n',
            )
            res = audit_proofs(root)
            self.assertEqual(res.class1_internal_duplicates, {"SpecA1": 2})
            self.assertFalse(res.ok)

    def test_detects_class2_internal_duplicate(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write(
                root,
                "Units/A/Contract.lean",
                '@[qedup.spec id := "a1"]\ndef SpecA1 : Prop := ∀ x : Nat, x = x\n'
                '@[qedup.spec id := "a2"]\ndef SpecA2 : Prop := ∀ x : Nat, x = x\n',
            )
            self._write(
                root,
                "Properties/Comp.lean",
                '@[qedup.property id := "c1"]\ndef V9CrashSafeLifecyclePersistence : Prop := SpecA1\n'
                '@[qedup.property id := "c2"]\ndef V9IsolationAndAccessContainment : Prop := SpecA2 ∧ SpecA2\n',
            )
            res = audit_proofs(root)
            self.assertEqual(res.class2_internal_duplicates, {"SpecA2": 2})
            self.assertFalse(res.ok)

    def test_detects_cross_class_overlap(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write(
                root,
                "Units/A/Contract.lean",
                '@[qedup.spec id := "shared"]\ndef SharedSpec : Prop := ∀ x : Nat, x = x\n',
            )
            self._write(
                root,
                "Properties/Comp.lean",
                '@[qedup.property id := "c1"]\ndef V9CrashSafeLifecyclePersistence : Prop := SharedSpec\n'
                '@[qedup.property id := "c2"]\ndef V9IsolationAndAccessContainment : Prop := SharedSpec\n',
            )
            res = audit_proofs(root)
            self.assertEqual(res.cross_class_overlap, ["SharedSpec"])
            self.assertFalse(res.ok)

    def test_detects_orphaned_unit_spec_and_property(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write(
                root,
                "Units/A/Contract.lean",
                '@[qedup.spec id := "a1"]\ndef SpecA1 : Prop := ∀ x : Nat, x = x\n'
                '@[qedup.spec id := "orphan"]\ndef OrphanUnit : Prop := ∀ x : Nat, x = x\n',
            )
            self._write(
                root,
                "Properties/Comp.lean",
                '@[qedup.property id := "c1"]\ndef V9CrashSafeLifecyclePersistence : Prop := SpecA1\n'
                '@[qedup.property id := "c2"]\ndef V9IsolationAndAccessContainment : Prop := SpecA1\n'
                '@[qedup.property id := "op"]\ndef OrphanProp : Prop := ∀ x : Nat, x = x\n',
            )
            res = audit_proofs(root)
            self.assertEqual([n for n, _ in res.orphaned_unit_specs], ["OrphanUnit"])
            self.assertEqual([n for n, _ in res.orphaned_properties], ["OrphanProp"])
            self.assertFalse(res.ok)

    def test_string_literal_dashes_do_not_truncate(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write(
                root,
                "Units/A/Contract.lean",
                '@[qedup.spec id := "a--b/-c"]\ndef SpecA1 : Prop := ∀ x : Nat, x = x\n',
            )
            self._write(
                root,
                "Properties/Comp.lean",
                '@[qedup.property id := "c--1"]\ndef V9CrashSafeLifecyclePersistence : Prop := SpecA1\n'
                '@[qedup.property id := "c--2"]\ndef V9IsolationAndAccessContainment : Prop := True\n'
                '@[qedup.property id := "m"]\ndef V9SystemCompositionMaster : Prop :=\n'
                "  V9CrashSafeLifecyclePersistence ∧ V9IsolationAndAccessContainment\n",
            )
            res = audit_proofs(root)
            self.assertTrue(res.ok, f"Expected clean pass with dashes in strings, got {res}")

    def test_detects_duplicate_inside_mixed_parenthesized_clause(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write(
                root,
                "Units/A/Contract.lean",
                '@[qedup.spec id := "a1"]\ndef SpecA1 : Prop := ∀ x : Nat, x = x\n',
            )
            self._write(
                root,
                "Properties/Comp.lean",
                '@[qedup.property id := "m"]\ndef Mixed : Prop := (SpecA1 ∧ SpecA1 ∧ ∀ x : Nat, x = x)\n'
                '@[qedup.property id := "c1"]\ndef V9CrashSafeLifecyclePersistence : Prop := Mixed\n'
                '@[qedup.property id := "c2"]\ndef V9IsolationAndAccessContainment : Prop := True\n',
            )
            res = audit_proofs(root)
            self.assertEqual(res.class1_internal_duplicates, {"SpecA1": 2})
            self.assertFalse(res.ok)

    def test_detects_short_name_collision_across_files(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write(
                root,
                "Units/A/Contract.lean",
                '@[qedup.spec id := "a1"]\ndef SameName : Prop := ∀ x : Nat, x = x\n',
            )
            self._write(
                root,
                "Units/B/Contract.lean",
                '@[qedup.spec id := "b1"]\ndef SameName : Prop := ∀ x : Nat, x = x\n',
            )
            self._write(
                root,
                "Properties/Comp.lean",
                '@[qedup.property id := "c1"]\ndef V9CrashSafeLifecyclePersistence : Prop := SameName\n'
                '@[qedup.property id := "c2"]\ndef V9IsolationAndAccessContainment : Prop := True\n',
            )
            with self.assertRaises(ValueError):
                audit_proofs(root)

    def test_detects_uncovered_counterexample_conjunct(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write(
                root,
                "Units/A/Contract.lean",
                '@[qedup.spec id := "a1"]\ndef SpecA1 : Prop := ∀ x : Nat, x = x\n'
                '@[qedup.spec id := "cx"]\ndef SpecCx : Prop := ∀ x : Nat, x = x\n',
            )
            self._write(
                root,
                "Properties/Comp.lean",
                '@[qedup.property id := "c1"]\ndef V9CrashSafeLifecyclePersistence : Prop := SpecA1\n'
                '@[qedup.property id := "c2"]\ndef V9IsolationAndAccessContainment : Prop := SpecCx\n'
                '@[qedup.property id := "m1"]\ndef V9CounterexampleM1Rejected : Prop := SpecA1 ∧ MissingLeaf\n',
            )
            res = audit_proofs(root)
            self.assertFalse(res.ok)
            self.assertTrue(any(n == "V9CounterexampleM1Rejected" for n, _ in res.orphaned_properties))

    def test_detects_orphaned_model_spec(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write(
                root,
                "Models/Kernel.lean",
                '@[qedup.spec id := "m1", stack := "pure_lean"]\ndef ModelSpecCovered : Prop := ∀ x : Nat, x = x\n'
                '@[qedup.spec id := "m2", stack := "pure_lean"]\ndef ModelSpecOrphan : Prop := ∀ x : Nat, x = x\n',
            )
            self._write(
                root,
                "Units/A/Contract.lean",
                '@[qedup.spec id := "a1"]\ndef SpecA1 : Prop := ∀ x : Nat, x = x\n',
            )
            self._write(
                root,
                "Properties/Comp.lean",
                '@[qedup.property id := "c1"]\ndef V9CrashSafeLifecyclePersistence : Prop := ModelSpecCovered\n'
                '@[qedup.property id := "c2"]\ndef V9IsolationAndAccessContainment : Prop := SpecA1\n',
            )
            res = audit_proofs(root)
            self.assertEqual(res.model_specs_total, 2)
            self.assertEqual([n for n, _ in res.orphaned_model_specs], ["ModelSpecOrphan"])
            self.assertFalse(res.ok)

    def test_detects_uncovered_refinement_dispatcher_contract_leaf(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write(
                root,
                "Units/A/Contract.lean",
                '@[qedup.spec id := "a1"]\ndef SpecA1 : Prop := ∀ x : Nat, x = x\n'
                '@[qedup.spec id := "a2"]\ndef SpecA2 : Prop := ∀ x : Nat, x = x\n',
            )
            self._write(
                root,
                "Properties/Comp.lean",
                '@[qedup.property id := "c1"]\ndef V9CrashSafeLifecyclePersistence : Prop := SpecA1\n'
                '@[qedup.property id := "c2"]\ndef V9IsolationAndAccessContainment : Prop := SpecA2\n'
                '@[qedup.property id := "disp"]\ndef V9RefinementDispatcherContracts : Prop := SpecA1 ∧ UncoveredDispLeaf\n',
            )
            res = audit_proofs(root)
            self.assertEqual(res.uncovered_dispatcher_leaves, ["UncoveredDispLeaf"])
            self.assertFalse(res.ok)

    def test_clean_model_specs_and_dispatcher_contracts_pass(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write(
                root,
                "Models/Kernel.lean",
                '@[qedup.spec id := "m1", stack := "pure_lean"]\ndef ModelSpec1 : Prop := ∀ x : Nat, x = x\n',
            )
            self._write(
                root,
                "Units/A/Contract.lean",
                '@[qedup.spec id := "a1"]\ndef SpecA1 : Prop := ∀ x : Nat, x = x\n'
                '@[qedup.spec id := "a2"]\ndef SpecA2 : Prop := ∀ x : Nat, x = x\n',
            )
            self._write(
                root,
                "Properties/Comp.lean",
                '@[qedup.property id := "c1"]\ndef V9CrashSafeLifecyclePersistence : Prop := ModelSpec1 ∧ SpecA1\n'
                '@[qedup.property id := "c2"]\ndef V9IsolationAndAccessContainment : Prop := SpecA2\n'
                '@[qedup.property id := "m"]\ndef V9SystemCompositionMaster : Prop :=\n'
                "  V9CrashSafeLifecyclePersistence ∧ V9IsolationAndAccessContainment\n"
                '@[qedup.property id := "disp"]\ndef V9RefinementDispatcherContracts : Prop := SpecA1\n',
            )
            res = audit_proofs(root)
            self.assertEqual(res.model_specs_total, 1)
            self.assertEqual(res.orphaned_model_specs, [])
            self.assertEqual(res.dispatcher_bundle_leaves, ["SpecA1"])
            self.assertEqual(res.uncovered_dispatcher_leaves, [])
            self.assertEqual(res.master_root_issues, [])
            self.assertTrue(res.ok)

    def test_detects_missing_master_root(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write(
                root,
                "Units/A/Contract.lean",
                '@[qedup.spec id := "a1"]\ndef SpecA1 : Prop := ∀ x : Nat, x = x\n'
                '@[qedup.spec id := "a2"]\ndef SpecA2 : Prop := ∀ x : Nat, x + 0 = x\n',
            )
            self._write(
                root,
                "Properties/Comp.lean",
                '@[qedup.property id := "c1"]\ndef V9CrashSafeLifecyclePersistence : Prop := SpecA1\n'
                '@[qedup.property id := "c2"]\ndef V9IsolationAndAccessContainment : Prop := SpecA2\n',
            )
            res = audit_proofs(root)
            self.assertFalse(res.ok)
            self.assertTrue(any("missing master root" in msg for msg in res.master_root_issues))

    def test_detects_malformed_master_root(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write(
                root,
                "Units/A/Contract.lean",
                '@[qedup.spec id := "a1"]\ndef SpecA1 : Prop := ∀ x : Nat, x = x\n'
                '@[qedup.spec id := "a2"]\ndef SpecA2 : Prop := ∀ x : Nat, x + 0 = x\n',
            )
            self._write(
                root,
                "Properties/Comp.lean",
                '@[qedup.property id := "c1"]\ndef V9CrashSafeLifecyclePersistence : Prop := SpecA1\n'
                '@[qedup.property id := "c2"]\ndef V9IsolationAndAccessContainment : Prop := SpecA2\n'
                '@[qedup.property id := "m"]\ndef V9SystemCompositionMaster : Prop := V9CrashSafeLifecyclePersistence\n',
            )
            res = audit_proofs(root)
            self.assertFalse(res.ok)
            self.assertTrue(any("conjuncts" in msg for msg in res.master_root_issues))

    def test_detects_unannotated_master_root(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._write(
                root,
                "Units/A/Contract.lean",
                '@[qedup.spec id := "a1"]\ndef SpecA1 : Prop := ∀ x : Nat, x = x\n'
                '@[qedup.spec id := "a2"]\ndef SpecA2 : Prop := ∀ x : Nat, x + 0 = x\n',
            )
            self._write(
                root,
                "Properties/Comp.lean",
                '@[qedup.property id := "c1"]\ndef V9CrashSafeLifecyclePersistence : Prop := SpecA1\n'
                '@[qedup.property id := "c2"]\ndef V9IsolationAndAccessContainment : Prop := SpecA2\n'
                "def V9SystemCompositionMaster : Prop :=\n"
                "  V9CrashSafeLifecyclePersistence ∧ V9IsolationAndAccessContainment\n",
            )
            res = audit_proofs(root)
            self.assertFalse(res.ok)
            self.assertTrue(any("@[qedup.property]" in msg for msg in res.master_root_issues))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--proofs-dir",
        type=Path,
        default=ROOT / "proofs",
        help="Path to the proofs/ directory (default: repo proofs/).",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run built-in unit tests instead of auditing the repository.",
    )
    args = parser.parse_args(argv)

    if args.self_test:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(CheckV9CompositionSelfTest)
        runner = unittest.TextTestRunner(verbosity=2)
        return 0 if runner.run(suite).wasSuccessful() else 1

    res = audit_proofs(args.proofs_dir)
    print(f"class1_leaves={len(res.class1_leaves)} class2_leaves={len(res.class2_leaves)}")
    print(f"class1_internal_duplicates={len(res.class1_internal_duplicates)}")
    for k, v in res.class1_internal_duplicates.items():
        print(f"  DUP1: {k} (x{v})")
    print(f"class2_internal_duplicates={len(res.class2_internal_duplicates)}")
    for k, v in res.class2_internal_duplicates.items():
        print(f"  DUP2: {k} (x{v})")
    print(f"cross_class_overlap={len(res.cross_class_overlap)}")
    for k in res.cross_class_overlap:
        print(f"  OVERLAP: {k}")
    print(f"orphaned_unit_specs={len(res.orphaned_unit_specs)}")
    for name, rel in res.orphaned_unit_specs:
        print(f"  ORPHAN_UNIT: {name} ({rel})")
    print(f"model_specs_total={res.model_specs_total} orphaned_model_specs={len(res.orphaned_model_specs)}")
    for name, rel in res.orphaned_model_specs:
        print(f"  ORPHAN_MODEL: {name} ({rel})")
    print(
        f"dispatcher_bundle_leaves={len(res.dispatcher_bundle_leaves)} "
        f"uncovered_dispatcher_leaves={len(res.uncovered_dispatcher_leaves)}"
    )
    for name in res.uncovered_dispatcher_leaves:
        print(f"  UNCOVERED_DISPATCHER: {name}")
    print(f"orphaned_properties={len(res.orphaned_properties)}")
    for name, rel in res.orphaned_properties:
        print(f"  ORPHAN_PROP: {name} ({rel})")
    print(f"master_root_issues={len(res.master_root_issues)}")
    for msg in res.master_root_issues:
        print(f"  MASTER_ISSUE: {msg}")

    if not res.ok:
        return 1
    print("v9 composition completeness check passed (0 duplicates, 0 overlap, 0 orphans).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
