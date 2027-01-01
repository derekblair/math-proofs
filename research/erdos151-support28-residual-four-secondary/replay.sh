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
cat JOBS.tsv | xargs -n 6 -P "${JOBS:-5}" bash -euo pipefail -c '
  variant="$1"; family="$2"; status="$3"; shard="$4"; rep="$5"; skip="$6"
  unset SHARD SHARDS REP SKIP
  if [[ "$shard" != - ]]; then export SHARDS=6 SHARD="$shard"; fi
  if [[ "$rep" != - ]]; then export REP="$rep"; fi
  if [[ "$skip" != - ]]; then export SKIP="$skip"; fi
  target="$family-$status-$shard-$rep"
  FAMILY="$family" STATUS="$status" CMODE=1 node "code/$variant.js" "$ATLAS" > "$LOG/$target.log"
  test "$(grep -c "^Fano flag positive signed typed-completion passes mode " "$LOG/$target.log")" = 2
  echo "JOB $family $status $shard $rep" > "$LOG/$target.rows"
  grep -E "^($family statuses $status |exact seed completion 31 34444 1 |isolated rep complete |shard coverage 31 34444 1 )" "$LOG/$target.log" >> "$LOG/$target.rows"
' _
while IFS=$'\t' read -r variant family status shard rep skip; do cat "$LOG/$family-$status-$shard-$rep.rows"; done < JOBS.tsv > "$LOG/COMBINED"
diff -u EXPECTED.log "$LOG/COMBINED"
python3 audit.py "$LOG/COMBINED" | diff -u SUMMARY.log -
echo 'PASS two pending four-high second-mode checks'
