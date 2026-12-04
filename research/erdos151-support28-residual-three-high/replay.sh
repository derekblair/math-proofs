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
cat ROSTER.tsv | xargs -n2 -P "${JOBS:-5}" bash -euo pipefail -c '
  unset REP SHARD SHARDS SKIP OMIT
  f="$1"; c="$2"
  FAMILY="$f" STATUS="$c" CMODE=0 node ThreeFast.js "$ATLAS" > "$LOG/$f-$c.log"
  test "$(grep -c "^Fano flag positive signed typed-completion passes mode " "$LOG/$f-$c.log")" = 2
  grep "^$f statuses $c " "$LOG/$f-$c.log" > "$LOG/$f-$c.rows"
' _
while read -r f c; do cat "$LOG/$f-$c.rows"; done < ROSTER.tsv > "$LOG/COMBINED"
diff -u EXPECTED.log "$LOG/COMBINED"
python3 audit.py "$LOG/COMBINED" | diff -u SUMMARY.log -
echo 'PASS excludes all three-high residual graphs in exact completion mode 0'
