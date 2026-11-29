#!/usr/bin/env bash
set -euo pipefail
SRC=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
LEANC=${LEAN_BIN:-lean}
case "$LEANC" in /*) ;; *) LEANC=$(command -v "$LEANC");; esac
JOBS=${JOBS:-4}
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
"$LEANC" --version
python3 "$SRC/render.py" "$T/gen"
diff -qr "$T/gen" "$SRC/gen"
export LEAN_PATH="$T:$T/out"
cd "$T"
mkdir out
cp "$SRC/Core.lean" "$SRC/Sound.lean" "$SRC/Controls.lean" .
"$LEANC" -j1 -o Core.olean Core.lean
"$LEANC" -j1 -o Sound.olean Sound.lean
export LEANC
printf '%s\n' gen/Chart*.lean | xargs -P "$JOBS" -n 1 sh -c '
  set -eu
  n=$(basename "$1" .lean)
  if ! "$LEANC" -j1 -o "out/$n.olean" "$1" >"out/$n.log" 2>&1; then
    cat "out/$n.log" >&2
    exit 1
  fi
' _
for f in out/Chart*.log; do cat "$f"; done
"$LEANC" -j1 Controls.lean
"$LEANC" -j1 -o out/Atlas.olean gen/Atlas.lean
echo PASS
