#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
cp Wheel*.lean "$d/"
cd "$d"
export LEAN_PATH="$d${LEAN_PATH:+:$LEAN_PATH}"
l=${LEAN:-lean}
"$l" -j1 -o WheelCore.olean WheelCore.lean
"$l" -j1 -o WheelCertificate.olean WheelCertificate.lean
for id in 0 1 2 3; do
  "$l" -j1 -o "Wheel7Block$id.olean" "Wheel7Block$id.lean"
done
for name in Wheel5 Wheel6 Wheel7 WheelLength WheelWildcard WheelApplication; do
  "$l" -j1 -o "$name.olean" "$name.lean" > "$name.log"
done
cat Wheel5.log Wheel6.log Wheel7.log WheelLength.log WheelWildcard.log WheelApplication.log > LEAN.log
cmp "$src/LEAN.log" LEAN.log
cat LEAN.log
