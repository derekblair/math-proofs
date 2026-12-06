#!/usr/bin/env bash
set -euo pipefail
SRC=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
M=$(CDPATH= cd -- "${1:?provide a prepared Mathlib 4.27.0 checkout}" && pwd)
T=${BUILD_DIR:-$(mktemp -d)}
mkdir -p "$T"
T=$(CDPATH= cd -- "$T" && pwd)
echo "Resumable build: $T"
KERNEL=$(CDPATH= cd -- "$SRC/../image-nine-kernel" && pwd)
ATLAS=$(CDPATH= cd -- "$SRC/../../long-marked-reduction/order-two-partial/image-nine" && pwd)
mode=${MODE:-slow}
if [ -e "$T/reducer-mode" ]; then
  test "$(cat "$T/reducer-mode")" = "$mode" || {
    echo "Resume only with the same reducer mode" >&2
    exit 1
  }
else
  printf '%s\n' "$mode" > "$T/reducer-mode"
fi
python3 -B "$KERNEL/emit_witnesses.py" "$ATLAS" "$T/all-witnesses.jsonl"
printf '%s  %s\n' 6711d77e8d11bd03f2225a2d0587d3a22cfbc1784e03a75da9ace5dcdc611bb6 \
  "$T/all-witnesses.jsonl" | sha256sum -c -
python3 -B "$SRC/data/render.py" "$T/dag"
python3 -B "$SRC/render_all.py" "$T/all-witnesses.jsonl" "$T/evidence" "${MODE:-slow}"
if [ "$mode" = slow ]; then
  (cd "$T/evidence"; sha256sum -c --quiet "$SRC/GENERATED-SHA256SUMS")
fi
mkdir -p "$T/obj"
cp "$SRC"/deps/*.lean "$SRC"/{AlgebraAdapter,Payload,FastPayload,LightPayload,StrictPayload}.lean "$T"
cd "$M"
export LEAN_PATH="$T:$T/obj${LEAN_PATH:+:$LEAN_PATH}"
export BUILD_ROOT="$T"
export JOBS=${JOBS:-4}
lake env bash -euc '
  lean --version
  cd "$BUILD_ROOT"
  for f in Core Sound IntegerWitnessChecker OddRowArithmetic IntegerWitnessSound AtlasImageChecker \
      SignedSlitRows AlgebraAdapter Payload FastPayload LightPayload StrictPayload; do
    lean -j1 -o "$f.olean" "$f.lean"
  done
  for prefix in dag/Chart evidence/Payload; do
    printf "%s\n" "$prefix"*.lean | xargs -P "$JOBS" -n 1 sh -ec '"'"'
      n=$(basename "$1" .lean)
      if [ ! -s "obj/$n.olean" ]; then
        lean -j1 -o "obj/$n.tmp" "$1" >"obj/$n.log" 2>&1 || {
          cat "obj/$n.log"; exit 1;
        }
        mv "obj/$n.tmp" "obj/$n.olean"
      fi
      echo "$n PASS"
    '"'"' _
  done
  lean -j1 -o obj/FullPayload.olean evidence/FullPayload.lean
'
echo PASS
