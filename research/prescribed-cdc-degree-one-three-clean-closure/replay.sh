#!/bin/sh
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$root"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
"${LEAN:-lean}" Witness.lean
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT INT TERM HUP
cp PREVIOUS-GEOMETRY.txt *.py "$t/"
"${CXX:-c++}" -O3 -std=c++20 allcorners.cpp -o "$t/allcorners"
"${CXX:-c++}" -O3 -std=c++20 audit_scales.cpp -o "$t/audit_scales"
cd "$t"
printf '0 8 1 7 5 6\n' | ./allcorners 3 > corner-tables.txt
python3 fastscales.py
./audit_scales > audit-risks.txt
python3 - <<'PY'
import json
data={(tuple(a.split()),tuple(map(int,b.split()))) for a,b in (l.split('|') for l in open('audit-risks.txt'))}
assert data=={(tuple(a),tuple(b)) for a,b in json.load(open('riskyflags.json'))}
PY
python3 check.py
python3 audit.py
python3 audit_catalog.py > audit-catalog.json
python3 - <<'PY'
from catalog import main
import json
assert json.loads(json.dumps(main()))==json.load(open('audit-catalog.json'))
PY
for engine in fullscan auditfull; do
 timeout "${MAX_SECONDS:-120}s" python3 "$engine.py" > "$engine.log"
 tail -1 "$engine.log" | tee "$engine.result"
 cmp "$root/EXPECTED.txt" "$engine.result"
done
