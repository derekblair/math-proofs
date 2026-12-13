#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
base="$PWD"
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
for n in 5 7; do
 mkdir "$w/$n"
 tar -xzf "$base/q8-d$n-closure.tar.gz" -C "$w/$n"
 p=$(find "$w/$n" -name SHA256SUMS |head -1)
 (
  cd "$(dirname "$p")"
  cmp PROOF.md "$base/DISTANCE-$n.md"
  sha256sum -c SHA256SUMS
  sh replay.sh
 )
done
