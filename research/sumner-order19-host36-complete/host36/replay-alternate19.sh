#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$src"
primary="$(cd "${1:?existing primary proof data}" && pwd)"
mkdir -p "${2:?new directory for alternate cold data}"; stage="$(cd "$2" && pwd)"
cold="$stage/cold"; wide="$stage/wide"; mkdir -p "$cold" "$wide" bin-cold
python3 port19.py
for l in $(seq 8 16); do g++ -O3 -std=c++17 -DLEAF_COUNT="$l" leaf-stratum.cpp -o "bin-cold/leaf-$l"; done
python3 measure.py cold19-prefix bash replay19-cold.sh "$primary" "$cold" > "$stage/COLD19-PREFIX.log" 2>"$stage/COLD19-PREFIX.time"
grep -Fxq 'COLD MATCH exact unbatched raw/score/Hall/open IDs all 138 shards, alternate signed re-key' "$stage/COLD19-PREFIX.log"
python3 - "$primary/OPEN36.ndjson" "$cold/OPEN36.ndjson" <<'PY'
import json,sys
def keys(f):return {(x['leaf'],x['j'],x['m']) for x in map(json.loads,open(f))}
assert keys(sys.argv[1])==keys(sys.argv[2])
PY
cp "$primary"/{OPEN36.ndjson,SK8.txt,SK9.txt,SK10.txt,SK11.txt,SK12.txt,SK13.txt,SK14.txt} "$wide"/
for h in 7 8; do
 python3 measure.py "cold19-width$h" bash narrow19-cold.sh "$wide" "$h" > "$stage/COLD19-WIDTH$h.log" 2>"$stage/COLD19-WIDTH$h.time"
 cmp "EXPECTED-WIDTH$h.log" "$stage/COLD19-WIDTH$h.log"
 cmp "$primary/NARROW$h-OPEN.ndjson" "$wide/NARROW$h-OPEN.ndjson"
done
python3 check-last19.py "$wide" > "$stage/COLD19-TERMINAL.log"
cmp LAST19-ROWS.log "$stage/COLD19-TERMINAL.log"
test ! -s "$wide/NARROW8-OPEN.ndjson"
printf '%s\n' 'ORDER19-HOST36 INDEPENDENT COLD MATCH, ZERO OPEN'
