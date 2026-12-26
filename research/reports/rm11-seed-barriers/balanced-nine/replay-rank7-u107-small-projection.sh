#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
g++ -O3 -std=c++20 "$src/rank7-u107-small-projection.cpp" -o ./lift
g++ -O3 -std=c++20 "$src/rank7-u107-ten-fibre-phase.cpp" -o ./ten
./ten | tee ten.log
grep -Fxq "rank-five spatial patterns 645120 unsigned-quotient 0 main-phase-tests 0 main-cost-six 0 all-unsigned 0" ten.log
python3 -u "$src/rank7-u107-small-profiles.py" --emit
python3 -u - <<'PY'
import subprocess,os
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
def test(args):
    x,i=args
    line=subprocess.check_output(['./lift',*x.split(),*(['reverse'] if i else [])],text=True).strip()
    s=line.split()
    assert s[-2]=='four' and int(s[s.index('topology')+1])>0,line
    if int(s[-1]):
        assert x=='10 9 8 8 8 6 2 2 2',line
    return line
workers=int(os.environ.get('U107_WORKERS','4'))
assert 1<=workers<=8
with ThreadPoolExecutor(max_workers=workers) as pool:
    for q in (14,13,12,11,10):
        cases=Path(f'q{q}-u107-exact.txt').read_text().splitlines()
        assert len(cases)=={14:20,13:40,12:63,11:38,10:39}[q]
        for line in pool.map(test,((x,i) for x in cases for i in (0,1))):
            print(line)
        print(f'q={q} COMPLETE: {len(cases)} profiles in each orientation')
for q in (9,8,7,6):
    assert not Path(f'q{q}-u107-exact.txt').read_text().strip()
print('COMPLETE: 200 small-q exact cost scopes in two orientations; unique support survivor excluded by unsigned rank-five obstruction; q=6 to 9 separately excluded')
PY
