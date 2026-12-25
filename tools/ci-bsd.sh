#!/bin/sh
# The Tier 2 FreeBSD suites, run inside a FreeBSD x86-64 virtual machine
# (ci.yml's `bsd_tier2` job, vmactions):
#
#     sh tools/ci-bsd.sh
#
# CI's pinned compiler comes through rustup (tools/ci-rust.sh stable), from
# a hash-checked rustup-init; nextest is its hash-checked release binary
# (tools/ci-tools.sh).
set -eu
cd "$(dirname "$0")/.."

case "$(uname -sm)" in
	"FreeBSD amd64") ;;
	*) echo "ci-bsd: runs on FreeBSD x86-64, not $(uname -sm)" >&2; exit 1 ;;
esac

pkg install -y curl git
tmp=$(mktemp -d)
# rustup-init 1.29.4, BLAKE3: 23b3836453ac35d66ee121ba1516e910497d3d788264918b29684408be60f3cb
curl --proto '=https' --tlsv1.2 -sSfL -o "$tmp/rustup-init" \
	https://static.rust-lang.org/rustup/archive/1.29.4/x86_64-unknown-freebsd/rustup-init
printf '%s  %s\n' 91fa8da0a23e5589aeac069f2054f62d0e0351dfa8f15b3bb660f9bb24b51e17 "$tmp/rustup-init" > "$tmp/sum"
sha256sum -c "$tmp/sum"
chmod +x "$tmp/rustup-init"
"$tmp/rustup-init" -y --no-modify-path --profile minimal --default-toolchain none
rm -rf "$tmp"
PATH="$HOME/.cargo/bin:$PATH"
export PATH
sh tools/ci-rust.sh stable
sh tools/ci-tools.sh nextest

sh tools/ci-locked.sh check -p blake3-servil-core --lib
sh tools/ci-locked.sh nextest run -p blake3-servil-core -P ci --no-fail-fast
sh tools/ci-locked.sh nextest run -p blake3-servil-core -P ci --release --no-fail-fast
sh tools/ci-locked.sh test --doc -p blake3-servil-core
sh tools/ci-locked.sh nextest run -p blake3-servil -P ci --no-fail-fast
sh tools/ci-locked.sh nextest run -p blake3-servil -P ci --release
sh tools/ci-locked.sh test --doc -p blake3-servil
sh tools/ci-locked.sh nextest run -p test_vectors
