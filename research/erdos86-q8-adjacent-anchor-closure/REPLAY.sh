#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
base="$PWD"
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
tar -xzf "$base/q8-adjacent-closure.tar.gz" -C "$w"
cd "$w/adjacent-closure"
cmp "$base/PROOF.md" PROOF.md
sha256sum -c SHA256SUMS
sh replay.sh
