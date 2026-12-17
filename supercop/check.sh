#!/bin/sh
# Usage: sh supercop/check.sh [SUPERCOP_VERSION] [TARBALL]
# Exports a fresh deterministic zero-Rust SUPERCOP tarball from HEAD (or uses
# TARBALL if passed), extracts it into a SHA-256-verified SUPERCOP tree, and
# runs ./do-part init, crypto_core blake3subtree{8,16,32}, and crypto_hash
# blake3, verifying checksums, zero servil_* compiler/namespace warnings, and
# reporting SUPERCOP's chosen implementation for each primitive.
#
# Supply-chain pinning: known SUPERCOP versions are verified against their
# pinned SHA-256 digest before extraction. To test another version, pass
# SUPERCOP_SHA256=<64-hex> in the environment.
set -eu
v=${1:-20261018}
tarball=${2:-}
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)

case "$v" in
  20261018)
    expected_sha256=${SUPERCOP_SHA256:-9a44c3e619632d140cbad436f5cebbea5f2b8d6efe752946c3e367c4c2ac8288}
    ;;
  *)
    expected_sha256=${SUPERCOP_SHA256:-}
    ;;
esac

if [ -z "$expected_sha256" ]; then
  echo "error: no pinned SHA-256 for supercop-$v.tar.xz (set SUPERCOP_SHA256=<64-hex> to opt in)" >&2
  exit 1
fi

orig_pwd=$(pwd)
mkdir -p "${TMPDIR:-/tmp}"
w=$(mktemp -d "${TMPDIR:-/tmp}/supercop-check.XXXXXX")
cd "$w"

if [ -n "$tarball" ]; then
  case "$tarball" in
    /*) ;;
    *) tarball="$orig_pwd/$tarball" ;;
  esac
  [ -f "$tarball" ] || {
    echo "error: tarball not found: $tarball" >&2
    exit 1
  }
else
  tarball="$w/blake3-servil-supercop-head.tar.gz"
  python3 "$root/tools/supercop_export.py" --out "$w/export" --tarball "$tarball"
fi

archive="$w/supercop-$v.tar.xz"
curl -sSfL -o "$archive" "https://bench.cr.yp.to/supercop/supercop-$v.tar.xz"
if command -v sha256sum >/dev/null 2>&1; then
  printf '%s  %s\n' "$expected_sha256" "$archive" | sha256sum -c -
else
  printf '%s  %s\n' "$expected_sha256" "$archive" | shasum -a 256 -c -
fi
tar -xJf "$archive"
cd "supercop-$v"
tar -xzf "$tarball"
[ -f crypto_hash/blake3/servil_ref/hash.c ] && [ -f crypto_core/blake3subtree32/servil_ref/core.c ] || {
  echo "$tarball is missing expected crypto_core/ and crypto_hash/ entries" >&2
  exit 1
}
./do-part init > ../init.log 2>&1 || true

check_data() {
  label=$1
  data=$2
  awk -v label="$label" '
    $7 == "try" {
      sums[$8]++
      if ($9 != "ok") bad++
      if ($13 ~ /servil_/) ours++
    }
    $7 == "implementation" { chosen = $8 }
    $7 == "fromcompiler" && $8 ~ /servil_/ { warn++ }
    $7 == "namespace" && $8 ~ /servil_/ { ns++ }
    END {
      n = 0; for (s in sums) n++
      printf "%s: chosen=%s checksums=%d_distinct/%d_fail servil_builds=%d warns=%d ns=%d\n", label, chosen, n, bad+0, ours+0, warn+0, ns+0
      if (!ours || bad || n != 1 || warn || ns) {
        printf "FAIL: %s check failed\n", label
        exit 1
      }
    }' "$data"
}

for prim in blake3subtree8 blake3subtree16 blake3subtree32; do
  ./do-part crypto_core "$prim" > "../core-$prim.log" 2>&1 || true
  cp bench/*/data "../data-$prim"
  check_data "crypto_core/$prim" "../data-$prim"
done
./do-part crypto_hash blake3 > ../blake3.log 2>&1 || true
cp bench/*/data ../data-blake3
check_data "crypto_hash/blake3" "../data-blake3"
echo "tarball: $tarball"
echo "logs & data: $w"
