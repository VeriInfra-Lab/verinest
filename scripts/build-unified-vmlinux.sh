#!/usr/bin/env bash
# Reproducible zero-patch build script for the unified Firecracker v1.16.1
# Linux 6.1.176 vmlinux (Mode 1 + Mode 2, CONFIG_BTRFS_FS=y).
# See Issue #1349 and docs/unified-firecracker-kernel.md.

set -euo pipefail

readonly SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
readonly REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

readonly KERNEL_VERSION="6.1.176"
readonly TARBALL_NAME="linux-${KERNEL_VERSION}.tar.xz"
readonly KERNEL_URL="https://cdn.kernel.org/pub/linux/kernel/v6.x/${TARBALL_NAME}"
readonly EXPECTED_TARBALL_SHA256="aa19772dba40e9737356c00d0671cdedbe26cc895eff062868f0a1f688ae44f6"
readonly EXPECTED_VMLINUX_SHA256="2b5a7cfa8ba7896ae23561144d94ffc0af44c259a6eed0c6b771439f624bf559"
readonly DEFAULT_FRAGMENT="${REPO_ROOT}/deploy/kernel/firecracker-6.1.176-btrfs.config.fragment"

usage() {
  cat <<'EOF'
Usage: scripts/build-unified-vmlinux.sh [options]

Builds an unpatched mainline Linux 6.1.176 uncompressed `vmlinux` with Btrfs
built in (`CONFIG_BTRFS_FS=y`), zero C patches, zero `.ko` modules, and no
initrd requirement for Mode 2.

Required (choose one baseline config source):
  --base-config PATH              Path to baseline Firecracker 6.1.176 .config
  --base-vmlinux PATH             Extract baseline .config from IKCONFIG of vmlinux

Optional:
  --tarball PATH                  Pre-downloaded linux-6.1.176.tar.xz
  --fragment PATH                 Kconfig fragment (default: deploy/kernel/firecracker-6.1.176-btrfs.config.fragment)
  --output-dir PATH               Output directory for vmlinux + vmlinux.config (default: ./out-unified-vmlinux)
  --work-dir PATH                 Scratch build directory (default: temporary dir, cleaned up on exit)
  --jobs N                        Parallel make jobs (default: nproc)
  --allow-different-vmlinux-sha256
                                  Warn instead of failing when resulting vmlinux SHA-256 differs from
                                  the Debian 14.2.0 reference build (2b5a7cfa...bf559)
  -h, --help                      Show this help

Pinned SHA-256 checksums:
  linux-6.1.176.tar.xz : aa19772dba40e9737356c00d0671cdedbe26cc895eff062868f0a1f688ae44f6
  vmlinux (reference)  : 2b5a7cfa8ba7896ae23561144d94ffc0af44c259a6eed0c6b771439f624bf559
EOF
}

die() {
  printf 'ERROR: %s\n' "$*" >&2
  exit 1
}

require_cmd() {
  command -v "$1" >/dev/null 2>&1 || die "missing required host command: $1"
}

verify_sha256() {
  local file="$1"
  local expected="$2"
  local actual
  actual="$(sha256sum "${file}" | awk '{print $1}')"
  if [[ "${actual}" != "${expected}" ]]; then
    die "SHA-256 mismatch for ${file}: expected ${expected}, got ${actual}"
  fi
  printf 'OK sha256 %s  %s\n' "${actual}" "${file}"
}

BASE_CONFIG=""
BASE_VMLINUX=""
TARBALL_PATH=""
FRAGMENT_PATH="${DEFAULT_FRAGMENT}"
OUTPUT_DIR="./out-unified-vmlinux"
WORK_DIR=""
JOBS=""
ALLOW_DIFF_VMLINUX_SHA="0"

while [[ $# -gt 0 ]]; do
  case "$1" in
    --base-config)
      BASE_CONFIG="${2:-}"
      shift 2
      ;;
    --base-vmlinux)
      BASE_VMLINUX="${2:-}"
      shift 2
      ;;
    --tarball)
      TARBALL_PATH="${2:-}"
      shift 2
      ;;
    --fragment)
      FRAGMENT_PATH="${2:-}"
      shift 2
      ;;
    --output-dir)
      OUTPUT_DIR="${2:-}"
      shift 2
      ;;
    --work-dir)
      WORK_DIR="${2:-}"
      shift 2
      ;;
    --jobs)
      JOBS="${2:-}"
      shift 2
      ;;
    --allow-different-vmlinux-sha256)
      ALLOW_DIFF_VMLINUX_SHA="1"
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      die "unknown option: $1"
      ;;
  esac
done

if [[ -n "${BASE_CONFIG}" && -n "${BASE_VMLINUX}" ]]; then
  die "specify only one of --base-config or --base-vmlinux"
fi
if [[ -z "${BASE_CONFIG}" && -z "${BASE_VMLINUX}" ]]; then
  usage >&2
  die "one of --base-config or --base-vmlinux is required"
fi
[[ -f "${FRAGMENT_PATH}" ]] || die "Kconfig fragment not found: ${FRAGMENT_PATH}"
if [[ -n "${BASE_CONFIG}" ]]; then
  [[ -f "${BASE_CONFIG}" ]] || die "base config not found: ${BASE_CONFIG}"
fi
if [[ -n "${BASE_VMLINUX}" ]]; then
  [[ -f "${BASE_VMLINUX}" ]] || die "base vmlinux not found: ${BASE_VMLINUX}"
fi
if [[ -n "${TARBALL_PATH}" ]]; then
  [[ -f "${TARBALL_PATH}" ]] || die "tarball not found: ${TARBALL_PATH}"
fi

for cmd in gcc make bc bison flex awk perl gzip xz tar sha256sum python3; do
  require_cmd "${cmd}"
done
if [[ -z "${TARBALL_PATH}" ]]; then
  require_cmd curl
fi

if [[ -z "${JOBS}" ]]; then
  JOBS="$(getconf _NPROCESSORS_ONLN 2>/dev/null || nproc 2>/dev/null || printf '4')"
fi

CLEAN_WORK_DIR="0"
if [[ -z "${WORK_DIR}" ]]; then
  WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/build-unified-vmlinux.XXXXXX")"
  CLEAN_WORK_DIR="1"
else
  mkdir -p "${WORK_DIR}"
fi

cleanup() {
  if [[ "${CLEAN_WORK_DIR}" == "1" && -d "${WORK_DIR}" ]]; then
    rm -rf "${WORK_DIR}"
  fi
}
trap cleanup EXIT INT TERM

mkdir -p "${OUTPUT_DIR}"
OUTPUT_DIR="$(cd "${OUTPUT_DIR}" && pwd)"
FRAGMENT_PATH="$(cd "$(dirname "${FRAGMENT_PATH}")" && pwd)/$(basename "${FRAGMENT_PATH}")"
WORK_DIR="$(cd "${WORK_DIR}" && pwd)"

if [[ -z "${TARBALL_PATH}" ]]; then
  TARBALL_PATH="${WORK_DIR}/${TARBALL_NAME}"
  printf 'Downloading %s ...\n' "${KERNEL_URL}"
  curl -fsSL -o "${TARBALL_PATH}" "${KERNEL_URL}"
fi
verify_sha256 "${TARBALL_PATH}" "${EXPECTED_TARBALL_SHA256}"

RESOLVED_BASE_CONFIG="${WORK_DIR}/base.config"
if [[ -n "${BASE_VMLINUX}" ]]; then
  printf 'Extracting IKCONFIG from %s ...\n' "${BASE_VMLINUX}"
  python3 - "${BASE_VMLINUX}" "${RESOLVED_BASE_CONFIG}" <<'PY'
import gzip
import pathlib
import sys

src = pathlib.Path(sys.argv[1]).read_bytes()
start = src.find(b"IKCFG_ST\x1f\x8b")
if start < 0:
    raise SystemExit("ERROR: IKCFG_ST gzip header not found in base vmlinux")
end = src.find(b"IKCFG_ED", start)
if end < 0:
    raise SystemExit("ERROR: IKCFG_ED trailer not found in base vmlinux")
cfg = gzip.decompress(src[start + 8 : end])
pathlib.Path(sys.argv[2]).write_bytes(cfg)
PY
else
  cp "${BASE_CONFIG}" "${RESOLVED_BASE_CONFIG}"
fi
printf 'Base config SHA-256: %s\n' "$(sha256sum "${RESOLVED_BASE_CONFIG}" | awk '{print $1}')"

SRC_DIR="${WORK_DIR}/linux-${KERNEL_VERSION}"
BUILD_DIR="${WORK_DIR}/build"
rm -rf "${SRC_DIR}" "${BUILD_DIR}"
mkdir -p "${BUILD_DIR}"

printf 'Extracting unmodified %s (zero C patches) ...\n' "${TARBALL_NAME}"
tar -xJf "${TARBALL_PATH}" -C "${WORK_DIR}"
[[ -f "${SRC_DIR}/Makefile" && -x "${SRC_DIR}/scripts/kconfig/merge_config.sh" ]] \
  || die "unexpected kernel source layout under ${SRC_DIR}"

printf 'Merging Kconfig fragment %s ...\n' "${FRAGMENT_PATH}"
KCONFIG_CONFIG="${BUILD_DIR}/.config" \
  "${SRC_DIR}/scripts/kconfig/merge_config.sh" -m -O "${BUILD_DIR}" \
  "${RESOLVED_BASE_CONFIG}" "${FRAGMENT_PATH}"

make -C "${SRC_DIR}" O="${BUILD_DIR}" ARCH=x86_64 olddefconfig

printf 'Verifying fragment symbols in resolved .config ...\n'
python3 - "${FRAGMENT_PATH}" "${BUILD_DIR}/.config" <<'PY'
import pathlib
import sys

fragment_lines = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
actual = set(pathlib.Path(sys.argv[2]).read_text(encoding="utf-8").splitlines())
missing = []
for raw in fragment_lines:
    line = raw.strip()
    if not line:
        continue
    if line.startswith("#") and not line.endswith("is not set"):
        continue
    if line not in actual:
        missing.append(line)
if missing:
    raise SystemExit(
        "ERROR: resolved .config does not satisfy fragment lines:\n  "
        + "\n  ".join(missing)
    )
print(f"OK verified all required Kconfig lines from {sys.argv[1]}")
PY

printf 'Building uncompressed vmlinux (ARCH=x86_64, -j%s, no modules, no initrd) ...\n' "${JOBS}"
make -C "${SRC_DIR}" O="${BUILD_DIR}" ARCH=x86_64 -j"${JOBS}" vmlinux

[[ -f "${BUILD_DIR}/vmlinux" ]] || die "build completed without producing ${BUILD_DIR}/vmlinux"

install -m 0444 "${BUILD_DIR}/vmlinux" "${OUTPUT_DIR}/vmlinux"
install -m 0444 "${BUILD_DIR}/.config" "${OUTPUT_DIR}/vmlinux.config"

ACTUAL_VMLINUX_SHA256="$(sha256sum "${OUTPUT_DIR}/vmlinux" | awk '{print $1}')"
printf 'Built %s/vmlinux (SHA-256: %s)\n' "${OUTPUT_DIR}" "${ACTUAL_VMLINUX_SHA256}"
printf 'Saved %s/vmlinux.config\n' "${OUTPUT_DIR}"

if [[ "${ACTUAL_VMLINUX_SHA256}" != "${EXPECTED_VMLINUX_SHA256}" ]]; then
  if [[ "${ALLOW_DIFF_VMLINUX_SHA}" == "1" ]]; then
    printf 'WARNING: vmlinux SHA-256 %s differs from reference %s (different toolchain/build env?)\n' \
      "${ACTUAL_VMLINUX_SHA256}" "${EXPECTED_VMLINUX_SHA256}" >&2
  else
    die "vmlinux SHA-256 mismatch: expected ${EXPECTED_VMLINUX_SHA256}, got ${ACTUAL_VMLINUX_SHA256} (pass --allow-different-vmlinux-sha256 if rebuilding with a different toolchain)"
  fi
else
  printf 'OK sha256 matches pinned reference %s\n' "${EXPECTED_VMLINUX_SHA256}"
fi
