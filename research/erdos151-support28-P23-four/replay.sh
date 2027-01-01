#!/usr/bin/env bash
set -euo pipefail
here="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
cd "$here"; sha256sum -c SOURCE.sha256
mode="${1:-}"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
if [[ "$mode" == --atlas-dir && $# == 2 ]]; then
  atlas="$(CDPATH= cd -- "$2" && pwd)"
elif [[ -z "$mode" || ( "$mode" == --atlas-source && $# == 2 ) ]]; then
  source="${2:-$here/../erdos151-support28-surplus-two/atlas28-subcube.js}"
  atlas="$tmp/atlas"; mkdir -p "$atlas"
  pids=()
  for d in 8 9 10; do node "$source" "$d" > "$atlas/ATLAS-$d.log" & pids+=("$!"); done
  for pid in "${pids[@]}"; do wait "$pid"; done
else
  echo 'usage: replay.sh [--atlas-dir DIRECTORY | --atlas-source SCRIPT]' >&2; exit 2
fi
(cd "$atlas"; sha256sum -c "$here/ATLAS.sha256")
unset MODES NOCOMPLETE STATUS DS
export ATLAS="$atlas" LOG="$tmp/replay"
mkdir -p "$LOG/three" "$LOG/at-most-two"
python3 p4_atlas.py "$atlas" | diff -u ATLAS-PROJECTIONS.log -
{
  for family in 6 7 14 15 30 31; do printf '%s %s %s\n' three P4only.js "$family"; done
  for family in 0 1 2 3 6 7 10 11 12 13 14 15 30 31; do printf '%s %s %s\n' at-most-two P4remain.js "$family"; done
} | xargs -n 3 -P "${JOBS:-3}" bash -euo pipefail -c '
  FAMILY="$3" node "$2" "$ATLAS" > "$LOG/$1/$3.log"
  diff -u "$1/$3.log" "$LOG/$1/$3.log"
' _
python3 p4_audit.py "$LOG/three" | diff -u THREE.log -
python3 remain_audit.py "$LOG/at-most-two" | diff -u ATMOSTTWO.log -
echo 'PASS excludes four ordinary common high neighbors of the degree-ten exceptions'
