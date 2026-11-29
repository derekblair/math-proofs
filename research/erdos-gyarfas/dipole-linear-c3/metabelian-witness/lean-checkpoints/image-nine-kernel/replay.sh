#!/bin/sh
set -eu
root=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
atlas=${2:-"$root/../../long-marked-reduction/order-two-partial/image-nine"}
atlas=$(CDPATH= cd -- "$atlas" && pwd)
lean=${1:-lean}
case "$lean" in
  /*) ;;
  */*) lean="$(pwd)/$lean" ;;
esac
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT HUP INT TERM
cp "$root"/IntegerWitnessChecker.lean "$root"/AtlasImageChecker.lean "$build/"
cd "$build"
"$lean" -j1 -o IntegerWitnessChecker.olean IntegerWitnessChecker.lean
"$lean" -j1 -o AtlasImageChecker.olean AtlasImageChecker.lean
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
python3 -B "$root/emit_witnesses.py" "$atlas" witnesses.jsonl > witnesses.log
tail -4 witnesses.log
printf '%s  %s\n' '6711d77e8d11bd03f2225a2d0587d3a22cfbc1784e03a75da9ace5dcdc611bb6' witnesses.jsonl | sha256sum -c -
python3 -B "$root/emit_lean.py" witnesses.jsonl generated
python3 -B "$root/emit_image_lean.py" "$atlas" witnesses.jsonl generated
export LEAN_EXACT="$lean"
find generated -name '*.lean' -print0 | sort -z | xargs -0 -n1 -P "${JOBS:-4}" sh -ec '
  p=$1
  "$LEAN_EXACT" -j1 "$p" > "$p.log" 2>&1 || { cat "$p.log"; exit 1; }
  printf "%s OK\n" "$p"
' _
test "$(grep -h '^theorem ok' generated/AtlasArithmetic*.lean | wc -l)" -eq 765
test "$(grep -h '^theorem ok' generated/AtlasImages*.lean | wc -l)" -eq 158
echo 'PASS: 48,956 integer identities and 10,097 nonzero image checks'
