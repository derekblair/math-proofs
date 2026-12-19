#!/usr/bin/env bash
set -euo pipefail
here="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
cd "$here"
sha256sum -c SOURCE.sha256
mode="${1:-}"
if [[ "$mode" == --atlas-dir && $# == 2 ]]; then
  atlas="$(CDPATH= cd -- "$2" && pwd)"
elif [[ -z "$mode" || ( "$mode" == --atlas-source && $# == 2 ) ]]; then
  prior="${2:-$here/../erdos151-support28-surplus-two/atlas28-subcube.js}"
  atlas="$(mktemp -d)"; trap 'rm -rf "$atlas"' EXIT
  pids=()
  for d in 8 9 10; do
    node "$prior" "$d" > "$atlas/ATLAS-$d.log" & pids+=("$!")
  done
  for pid in "${pids[@]}"; do wait "$pid"; done
else
  echo 'usage: replay.sh [--atlas-dir DIRECTORY | --atlas-source SCRIPT]' >&2; exit 2
fi
(cd "$atlas"; sha256sum -c "$here/ATLAS.sha256")
unset MODES NOCOMPLETE STATUS DS LOW_TENS MID_HIGH
python3 p4_atlas.py "$atlas"
FAMILY=35 MID_HIGH=1 STATUS=433 node control.js "$atlas" | diff -u single-35-433.log -
echo 'PASS family 35 status 433 in both modes and the reciprocal P4 local atlas obstruction'
