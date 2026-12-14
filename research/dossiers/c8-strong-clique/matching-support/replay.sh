#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
mode="${1:-}"
if [[ "$mode" != "" && "$mode" != "--degree-six" && "$mode" != "--degree-five" && "$mode" != "--degree-three-four" && "$mode" != "--matching-five-simplified" && "$mode" != "--matching-four-simplified" && "$mode" != "--matching-four-early-cuts" ]]; then exit 2; fi
# Dump the rows from the existing minimal-skeleton generator.
python3 - "$src/../seven_matching_skeleton_degree7.cpp" <<'PY'
import sys
from pathlib import Path
s = Path(sys.argv[1]).read_text()
old = '  L.swap(D);'
assert s.count(old) == 1
add = """
  for (auto const& a : L) {
    std::cerr << m;
    for (int i=0;i<2*m;++i) std::cerr << ' ' << a[i];
    std::cerr << '\\n';
  }
"""
Path('skeleton.cpp').write_text(s.replace(old, old+add))
PY
cxx="${CXX:-c++}"
"$cxx" -std=c++17 -O3 skeleton.cpp -o skeleton
"$cxx" -std=c++17 -O3 "$src/completions.cpp" -o completions
"$cxx" -std=c++17 -O3 "$src/dual.cpp" -o dual
./skeleton > skeleton.log 2> banks.txt
python3 - <<'PY'
from collections import Counter
from pathlib import Path
rows = [list(map(int, x.split())) for x in Path('banks.txt').read_text().splitlines()]
assert Counter(x[0] for x in rows) == {2:1,3:4,4:15,5:19,6:3,7:1}
assert all(len(x) == 2*x[0]+1 for x in rows)
PY
if [[ "$mode" == "--degree-five" || "$mode" == "--degree-three-four" ]]; then
  for k in 3 4 5; do
    ./completions "$k" < banks.txt > "c8supportUnique$k.data" 2> "unique$k.log"
  done
  if [[ "$mode" == "--degree-five" ]]; then
    python3 -B "$src/small_degree.py" banks.txt 5
  else
    for cap in 3 4; do
      python3 -B "$src/small_degree.py" banks.txt "$cap"
    done
  fi
  exit 0
fi
if [[ "$mode" == "--matching-four-simplified" || "$mode" == "--matching-four-early-cuts" ]]; then
  ./completions 4 < banks.txt > c8supportUnique4.data 2> unique4.log
  grep -Fx 'total 103098 unique 2637' unique4.log
  if [[ "$mode" == "--matching-four-early-cuts" ]]; then
    python3 -B "$src/k4_pair_branch.py" c8supportUnique4.data early-cuts.json
    python3 -B "$src/verify_k4_pair_branch.py" c8supportUnique4.data early-cuts.json
  else
    python3 -B "$src/k4_simplified.py" c8supportUnique4.data
  fi
  exit 0
fi
if [[ "$mode" == "--matching-five-simplified" ]]; then
  ./completions 5 < banks.txt > c8supportUnique5.data 2> unique5.log
  grep -Fx 'total 15590 unique 471' unique5.log
  python3 -B "$src/k5_simplified.py" c8supportUnique5.data
  exit 0
fi
for k in 4 5 6; do
  ./completions "$k" < banks.txt > "c8supportUnique$k.data" 2> "unique$k.log"
done
python3 "$src/inside.py" 4 5 6
if [[ "$mode" == "--degree-six" ]]; then
  for k in 4 5 6; do
    ./dual "$k" 6 < "c8supportInside$k.data" > "c8supportInside$k.idu" 2> "dual$k.log"
  done
  python3 "$src/compatibility.py" --degree-six 4 5 6
  python3 - <<'PY6'
from pathlib import Path
import json
for k, totals in {4:(181,2377,79,2604,29),5:(144,325,2,191,1),6:(10,4,0,0,0)}.items():
    led = Path(f'c8supportInside{k}.idu').read_text().splitlines()
    baddeg, dual, unresolved, passes, residual = totals
    assert sum(l.startswith('X ') for l in led) == baddeg
    assert sum(l[0].isdigit() for l in led) == dual
    assert sum(l.startswith('U ') for l in led) == unresolved
    assert len(led) == baddeg + dual + unresolved
    certs = json.loads(Path(f'c8supportTypes{k}.cert').read_text())
    rest = json.loads(Path(f'c8supportTypes{k}.rem').read_text())
    passed = {tuple(c[:2]) for c in certs}
    failed = {tuple(x[:2]) for x in rest}
    assert len(certs) == len(passed) == passes
    assert len(rest) == len(failed) == residual and passed.isdisjoint(failed)
PY6
  python3 "$src/exact_degree6.py" 4 5 6 | tee exact.log
  grep -Fx '4 29 1616 0' exact.log
  grep -Fx '5 1 63 0' exact.log
  grep -Fx '6 0 0 0' exact.log
  echo 'Degree-six replay passed.'
  exit 0
fi
for k in 4 5 6; do
  ./dual "$k" < "c8supportInside$k.data" > "c8supportInside$k.idu" 2> "dual$k.log"
done
grep -Fx 'total 103098 unique 2637' unique4.log
grep -Fx 'total 15590 unique 471' unique5.log
grep -Fx 'total 268 unique 14' unique6.log
grep -Fx 'matched 4 charts 2637 binary 2425 one double 44 uncovered 168' dual4.log
grep -Fx 'matched 5 charts 471 binary 457 one double 9 uncovered 5' dual5.log
grep -Fx 'matched 6 charts 14 binary 14 one double 0 uncovered 0' dual6.log
python3 "$src/compatibility.py" 4 5
python3 - <<'PY'
from pathlib import Path
import json
for k, expected_pass, expected_rest in [(4,4274,141),(5,241,3)]:
    certs = json.loads(Path(f'c8supportTypes{k}.cert').read_text())
    rest = json.loads(Path(f'c8supportTypes{k}.rem').read_text())
    passed = {tuple(c[:2]) for c in certs}
    failed = {tuple(x[:2]) for x in rest}
    assert len(certs) == len(passed) == expected_pass
    assert len(rest) == len(failed) == expected_rest and passed.isdisjoint(failed)
PY
python3 "$src/exact_forced.py" 4 5 | tee exact.log
grep -Fx "4 DONE {'tests': 564, 'calls': 5736} bad 0" exact.log
grep -Fx "5 DONE {'tests': 33, 'calls': 1618} bad 0" exact.log
echo 'Matching-support replay passed.'
