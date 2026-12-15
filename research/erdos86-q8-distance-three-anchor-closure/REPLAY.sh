#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
base="$PWD"
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
for s in active closure; do
 mkdir "$w/$s"
 tar -xzf "q8-d3-$s.tar.gz" -C "$w/$s"
 (cd "$(dirname "$(find "$w/$s" -name SHA256SUMS | head -1)")"
  if [ "$s" = active ]; then cmp "$base/ACTIVE.md" PROOF.md; else cmp "$base/PROOF.md" PROOF.md; fi
  sha256sum -c SHA256SUMS
  sh replay.sh)
done
