#!/bin/sh
# The Tier 2 BSD suites, run inside a FreeBSD, OpenBSD, or NetBSD virtual
# machine (ci.yml's `bsd_tier2` job, vmactions):
#
#     sh tools/ci-bsd.sh
#
# FreeBSD and NetBSD take CI's pinned compiler through rustup
# (tools/ci-rust.sh stable), from a hash-checked rustup-init; OpenBSD,
# which rustup does not serve, takes the system's packaged Rust. nextest
# is the hash-checked release binary where one is published (FreeBSD
# x86-64) and is built from crates.io, the same version, elsewhere.
set -eu
cd "$(dirname "$0")/.."

rustup_version=1.29.4
nextest_version=0.9.152
os=$(uname -s)
arch=$(uname -m)

install_rustup() {
	target=$1
	sha=$2
	tmp=$(mktemp -d)
	curl --proto '=https' --tlsv1.2 -sSfL -o "$tmp/rustup-init" \
		"https://static.rust-lang.org/rustup/archive/$rustup_version/$target/rustup-init"
	printf '%s  %s\n' "$sha" "$tmp/rustup-init" > "$tmp/sum"
	sha256sum -c "$tmp/sum"
	chmod +x "$tmp/rustup-init"
	"$tmp/rustup-init" -y --no-modify-path --profile minimal --default-toolchain none
	rm -rf "$tmp"
	PATH="$HOME/.cargo/bin:$PATH"
	export PATH
	sh tools/ci-rust.sh stable
}

case "$os $arch" in
	"FreeBSD amd64")
		pkg install -y curl git
		# rustup-init 1.29.4, BLAKE3: 23b3836453ac35d66ee121ba1516e910497d3d788264918b29684408be60f3cb
		install_rustup x86_64-unknown-freebsd 91fa8da0a23e5589aeac069f2054f62d0e0351dfa8f15b3bb660f9bb24b51e17
		sh tools/ci-tools.sh nextest
		;;
	"NetBSD amd64")
		# pkgin's coreutils supplies sha256sum as gsha256sum.
		pkgin -y install curl git coreutils mozilla-rootcerts-openssl
		mkdir -p "$HOME/bin"
		ln -sf /usr/pkg/bin/gsha256sum "$HOME/bin/sha256sum"
		PATH="$HOME/bin:/usr/pkg/bin:$PATH"
		export PATH
		# rustup-init 1.29.4, BLAKE3: a62f8a55df90fe1c465cb1f7601b0969798616cc28f5c5151706f43a847b4241
		install_rustup x86_64-unknown-netbsd 2851eefedcafe0e579d00c7041a6d57fe43f96993f0b2986efab257e21a0218f
		cargo install --locked cargo-nextest --version "$nextest_version"
		;;
	"OpenBSD amd64")
		pkg_add rust git
		rustc -vV
		cargo install --locked cargo-nextest --version "$nextest_version"
		PATH="$HOME/.cargo/bin:$PATH"
		export PATH
		;;
	*)
		echo "ci-bsd: no setup named for $os $arch" >&2
		exit 1
		;;
esac

cargo nextest --version
sh tools/ci-locked.sh check -p blake3-servil-core --lib
sh tools/ci-locked.sh nextest run -p blake3-servil-core -P ci --no-fail-fast
sh tools/ci-locked.sh nextest run -p blake3-servil-core -P ci --release --no-fail-fast
sh tools/ci-locked.sh test --doc -p blake3-servil-core
sh tools/ci-locked.sh nextest run -p blake3-servil -P ci --no-fail-fast
sh tools/ci-locked.sh nextest run -p blake3-servil -P ci --release
sh tools/ci-locked.sh test --doc -p blake3-servil
sh tools/ci-locked.sh nextest run -p test_vectors
