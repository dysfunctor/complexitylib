#!/usr/bin/env bash
# Install elan and the toolchain named in `lean-toolchain`, retrying transient download failures
# (#1426). Each step is retried up to LEAN_INSTALL_ATTEMPTS times (default 4), waiting
# LEAN_INSTALL_DELAY seconds (default 15) before the second attempt and three times longer before
# each later one. An attempt that runs longer than LEAN_INSTALL_TIMEOUT seconds (default 180) is
# stopped and counts as a failure: elan can stall indefinitely on a failed TLS connection instead
# of exiting. An existing elan or toolchain is reused without contacting the network.
#
# Usage: install.sh [lean-toolchain path]   (default: ./lean-toolchain)
set -euo pipefail

toolchain_file="${1:-lean-toolchain}"
attempts="${LEAN_INSTALL_ATTEMPTS:-4}"
first_delay="${LEAN_INSTALL_DELAY:-15}"
attempt_timeout="${LEAN_INSTALL_TIMEOUT:-180}"
elan_home="${ELAN_HOME:-$HOME/.elan}"
elan="$elan_home/bin/elan"

retry() {
  local description="$1" attempt=1 delay="$first_delay"
  shift
  until timeout --kill-after=10 "$attempt_timeout" "$@"; do
    if ((attempt >= attempts)); then
      echo "::error::$description failed after $attempt attempts"
      return 1
    fi
    echo "::warning::$description failed (attempt $attempt of $attempts); retrying in ${delay}s"
    sleep "$delay"
    attempt=$((attempt + 1))
    delay=$((delay * 3))
  done
}

# Pinned `leanprover/elan` release archive and live-verified SHA-256 checksums.
elan_version="v4.5.0"
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64)
    elan_target="x86_64-unknown-linux-gnu"
    elan_sha256="797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4"
    ;;
  Linux-aarch64|Linux-arm64)
    elan_target="aarch64-unknown-linux-gnu"
    elan_sha256="bcbd317af7c5b6a14c55cbaa601045f4bd2513ec36ae38cc0764bd894e270695"
    ;;
  Darwin-x86_64)
    elan_target="x86_64-apple-darwin"
    elan_sha256="bc2d0b6e303237480fe03080469f758748775a3f84d84c979e6ecce0517f425e"
    ;;
  Darwin-arm64|Darwin-aarch64)
    elan_target="aarch64-apple-darwin"
    elan_sha256="168e74a381e01c4d6d322f04dc72ab08fec416cbfb3aaa7805f209231f61acf6"
    ;;
  *)
    echo "::error::Unsupported platform $(uname -s)-$(uname -m) for pinned elan $elan_version" >&2
    exit 1
    ;;
esac
elan_url="https://github.com/leanprover/elan/releases/download/${elan_version}/elan-${elan_target}.tar.gz"

# `timeout` runs a command, not a shell function, so the installer runs in its own shell.
install_elan_script='
set -euo pipefail
url="$1"
expected_sha256="$2"
scratch="$(mktemp -d)"
trap '\''rm -rf "$scratch"'\'' EXIT
curl --proto =https --tlsv1.2 -sSfL "$url" -o "$scratch/elan.tar.gz"
if command -v sha256sum >/dev/null 2>&1; then
  (cd "$scratch" && printf "%s  elan.tar.gz\n" "$expected_sha256" | sha256sum -c -)
else
  (cd "$scratch" && printf "%s  elan.tar.gz\n" "$expected_sha256" | shasum -a 256 -c)
fi
tar -xzf "$scratch/elan.tar.gz" -C "$scratch" elan-init
chmod u+x "$scratch/elan-init"
"$scratch/elan-init" -y --default-toolchain none --no-modify-path
'

if [[ -x "$elan" ]]; then
  echo "Reusing elan at $elan"
else
  retry "elan $elan_version installation" bash -c "$install_elan_script" _ "$elan_url" "$elan_sha256"
fi

toolchain="$(tr -d '[:space:]' < "$toolchain_file")"
if [[ -z "$toolchain" ]]; then
  echo "::error::Toolchain file $toolchain_file is empty" >&2
  exit 1
fi
# `elan toolchain install` fails on an installed toolchain, so check first.
if "$elan" toolchain list | awk '{print $1}' | grep -qxF -- "$toolchain"; then
  echo "Reusing installed toolchain $toolchain"
else
  retry "installation of $toolchain" "$elan" toolchain install "$toolchain"
fi
"$elan" run "$toolchain" lean --version
