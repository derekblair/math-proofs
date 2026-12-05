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
unset MODES NOCOMPLETE STATUS DS FORMULA_ONLY FULL
cd "$tmp"
FAMILY=62 STATUS=23433 DUMPSEED=1 node "$here/seed-build.js" "$atlas" > seed.log
diff -u "$here/EXPECTED-SEED.log" seed.log
python3 "$here/visibility.py" seed.log
cmp "$here/EXPECTED-MEM.json" seed.log.mem.json
python3 "$here/occupancy.py" "$atlas/ATLAS-8.log" seed.log
cmp "$here/EXPECTED-OCC.json" seed.occ.json
python3 "$here/ledger-verify.py" "$atlas/ATLAS-8.log" seed.log "$here/certificate.json"
export HERE="$here" TIME_MS="${TIME_MS:-300000}"
printf '%s\n' 0 1 2 3 4 5 6 7 | xargs -n1 -P "${JOBS:-4}" bash -euo pipefail -c '
  FD=1 LOCAL=1 SELECT=1 python3 "$HERE/graphsat2.py" seed.log "$1" "$TIME_MS" > "$1.log"
  grep -E "^$1 UNSAT +round 0" "$1.log"
' _
for i in 0 1 2 3 4 5 6 7; do grep '^.* formula sha256 ' "$i.log"; done | diff -u "$here/FORMULAS.log" -
echo 'PASS the entire 62:23433 all-Wagner seed, no typed expansion'
