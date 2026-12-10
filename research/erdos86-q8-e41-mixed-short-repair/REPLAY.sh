#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
tar -xzf q8-mixed-seven.tar.gz -C "$d"
cmp PROOF.md "$d/repair-seven/PROOF.md"
cd "$d/repair-seven"
sha256sum -c SHA256SUMS
sh replay.sh
