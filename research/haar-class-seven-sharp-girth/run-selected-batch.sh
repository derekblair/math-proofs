#!/usr/bin/env bash
# Run one bounded owner shard batch. Requires GNU timeout/flock and prebuilt Lean modules.
set -euo pipefail
if [[ $# -ne 7 ]]; then
  echo "usage: $0 MAPDIR WORKDIR JOINDIR DIRECTDIR ROOT DEPTH PREFIX (FILTERDIR env required)" >&2; exit 2
fi
mapdir=$(realpath "$1"); work=$(realpath "$2"); joindir=$(realpath "$3"); directdir=$(realpath "$4")
r=$5; d=$6; p=$7
[[ "$r" =~ ^[0-2]$ && "$d" =~ ^[6-8]$ && "$p" =~ ^(0|[1-9][0-9]{0,2})$ ]] || exit 2
(( p < (1 << d) )) || exit 2
here=$(cd "$(dirname "$0")" && pwd)
: "${LEAN:?set LEAN to the existing Lean 4.34.1 executable}"
l=$(realpath "$LEAN")
"$l" --version | grep -q '5045d0056413266e57c625dcd7c365b10e377c52'
manifest="$mapdir/manifest.json"
expected=5c1a10f5b90264495e18276d890b28ff6b871b5ed664fcc963cf5d4772a9a033
test "$(sha256sum "$manifest" | cut -d' ' -f1)" = "$expected"
cd "$work"
exec 9>.selected-batch.lock
flock -n 9 || { echo "selected batch already running" >&2; exit 3; }
awk '/MemAvailable:/{exit !($2>=12000000)}' /proc/meminfo
filterdir=$(realpath "${FILTERDIR:?set FILTERDIR to the compiled selective module directory}")
export LEAN_PATH=".:$filterdir:$mapdir:$joindir:$directdir"
sha256sum "$manifest" "$mapdir/Haar319OwnerMaps.olean" "$joindir/Haar319OwnerJoin.olean" "$filterdir/Haar319SelectedJoin.olean" "$filterdir/Haar319SelectedTree.olean" "$filterdir/Haar319SelectedCheck.olean" "$filterdir/Haar319Reversal.olean" "$here/row-selected-shards.py" "$here/run-selected-batch.sh" "$here/rss-cap.py" "$l" > .selected-identity.tmp
# Bind the imported map pages and existing core/graph objects too.
find "$mapdir" -maxdepth 1 -type f \( -name 'OwnerShift*.olean' -o -name 'OwnerSlot*.olean' \) -print0 | LC_ALL=C sort -z | xargs -0 -r sha256sum >> .selected-identity.tmp
find "$joindir" "$directdir" -maxdepth 1 -type f -name '*.olean' -print0 | LC_ALL=C sort -zu | xargs -0 -r sha256sum >> .selected-identity.tmp
stamp=$(sha256sum .selected-identity.tmp | cut -d' ' -f1)
export l stamp guard="$here/rss-cap.py"
b="selected-batch-r$r-d${d}p$p"
python3 "$here/row-selected-shards.py" . --root "$r" --depth "$d" --prefix "$p" --extra "$((9-d))" > "$b.txt"
make_receipt() {
  local n=$1 dep
  printf '%s\n' "$stamp"
  sha256sum "$n.lean" "$n.olean" "$n.log" || return
  while read -r dep; do
    sha256sum "$dep.olean" "$dep.pass" || return
  done < <(awk '$1=="import" && $2 ~ /^SelectedProof/ { print $2 }' "$n.lean")
}
build_one() {
  local n=$1 limit=$2
  local receipt="$n.pass"; local tmp="$n.olean.part"; local log="$n.log"
  if [[ -s "$receipt" && -s "$n.olean" && -s "$log" ]]; then
    local expected_receipt
    expected_receipt=$(make_receipt "$n")
    if [[ "$(cat "$receipt")" == "$expected_receipt" ]]; then printf 'reuse %s\n' "$n"; return 0; fi
  fi
  timeout --kill-after=2 "$limit" /usr/bin/time -f '%e s %M KiB' python3 "$guard" 5500000 "$l"     -j1 --trust=0 -DwarningAsError=true -o "$tmp" "$n.lean" > "$log.part" 2>&1
  grep -F "Haar319Row.$n" "$log.part"
  mv "$tmp" "$n.olean"; mv "$log.part" "$log"
  make_receipt "$n" > "$receipt.part"
  mv "$receipt.part" "$receipt"
}
export -f build_one make_receipt
grep D09 "$b.txt" | timeout --kill-after=2 145 xargs -r -P2 -n1 bash -ec 'build_one "$1" 45' _
while read -r n; do
  case "$n" in *D09*) continue;; esac
  build_one "$n" 20
done < "$b.txt"
tail -n1 "$b.txt"
