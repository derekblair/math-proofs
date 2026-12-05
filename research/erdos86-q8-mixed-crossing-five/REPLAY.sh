#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
root=$PWD
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
for k in small-split c5-closure; do
  mkdir "$d/$k"
  tar -xzf "$root/q8-mixed-$k.tar.gz" -C "$d/$k"
  (
    cd "$d/$k/packet"
    if [ "$k" = small-split ]; then cmp PROOF.md "$root/SmallSplits.md"
    else cmp PROOF.md "$root/FiveCrossings.md"; fi
    sha256sum -c SHA256SUMS
    sh replay.sh
  )
done
