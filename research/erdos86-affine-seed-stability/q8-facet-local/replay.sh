#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
python "$here/pack.py" "$here/SOURCE-50.json" > base.in
test "$(wc -l < base.in)" -eq 798
${CXX:-c++} -std=c++17 -O3 "$here/search-two.cpp" -o two
${CXX:-c++} -std=c++17 -O3 "$here/search-three.cpp" -o three
./two 2 682 < base.in > base-ties.out 2> base-two.log
./three 3 683 < base.in > base-three.out 2> base-three.log
test ! -s base-three.out
diff -u "$here/all-ties.log" base-two.log
diff -u "$here/r3.log" base-three.log
python "$here/audit.py" "$here/SOURCE-50.json" ties base-ties.out new.json
cmp "$here/NEW-682.json" new.json
python - "$here/SOURCE-50.json" <<'PY'
import json,sys
from pathlib import Path
a=json.loads(Path(sys.argv[1]).read_text())
b=json.loads(Path('new.json').read_text())
Path('expanded.json').write_text(json.dumps(a+b))
PY
python "$here/pack.py" expanded.json > expanded.in
test "$(wc -l < expanded.in)" -eq 828
head -n 798 expanded.in | cmp base.in
./two 2 682 798 < expanded.in > fresh-ties.out 2> fresh-two.log
./three 3 683 798 < expanded.in > fresh-three.out 2> fresh-three.log
test ! -s fresh-three.out
diff -u "$here/fresh-r2.log" fresh-two.log
diff -u "$here/fresh-r3.log" fresh-three.log
cat base-ties.out fresh-ties.out > all-expanded-ties.out
python "$here/audit.py" expanded.json ties all-expanded-ties.out fresh.json
test "$(cat fresh.json)" = '[]'
python "$here/audit.py" expanded.json connector
python "$here/signature.py" "$here/PRIOR-NONODD-682.json" "$here/NEW-682.json"
echo 'PASS: exact original and fresh facet searches and independent literal checks'
