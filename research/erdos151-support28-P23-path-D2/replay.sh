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
mkdir -p "$LOG"
python3 p4_atlas.py "$atlas" | diff -u ATLAS-PROJECTIONS.log -
cat JOBS.tsv | xargs -n 3 -P "${JOBS:-4}" bash -euo pipefail -c '
    variant="$1"; family="$2"; status="$3"
    if [[ "$status" != ALL ]]; then export STATUS="$status"; fi
    target="$family-$status"; FAMILY="$family" node "code/$variant.js" "$ATLAS" > "$LOG/$target.log"
    test "$(grep -c "^Fano flag positive signed typed-completion passes mode " "$LOG/$target.log")" = 2
    grep "^$family statuses " "$LOG/$target.log" > "$LOG/$target.rows"
  ' _
while IFS=$'\t' read -r variant family status; do cat "$LOG/$family-$status.rows"; done < JOBS.tsv | diff -u EXPECTED.log -
python3 audit.py "$LOG" | diff -u SUMMARY.log -
echo 'PASS P3 with exactly two reciprocal bridges excluded'
