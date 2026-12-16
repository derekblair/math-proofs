#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
cp -- JProjections.lean DistributedJGate.lean "$T/"
L=${LEAN:-lean}
(cd "$T"; LEAN_PATH="$T" "$L" -o JProjections.olean JProjections.lean) | diff -u JProjections.log -
(cd "$T"; LEAN_PATH="$T" "$L" DistributedJGate.lean) | diff -u DistributedJGate.log -
"$L" HAnchorParity.lean | diff -u HAnchorParity.log -
python3 DISTRIBUTED-J-ALLEXACT.py | diff -u DISTRIBUTED-J-ALLEXACT.log -
python3 H-ANCHOR-MATCHING-CONTROL.py | diff -u H-ANCHOR-MATCHING-CONTROL.log -
echo COMPLETE
