#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mode=${1:-verify}
case "$mode" in verify|full) ;; *) exit 2;; esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
python3 "$src/u98-coordinate-control.py"
python3 "$src/u98-affine-hist-control.py"
python3 "$src/u98-plane-stabilizer.py" | tee group.log
grep -Fxq 'principal target automorphisms: 144 all three conditions: 48' group.log
cmp u98-plane-actions.inc "$src/u98-plane-actions.inc"
g++ -O3 -std=c++20 "$src/u98-projection-hist.cpp" -o ./hist
g++ -O3 -std=c++20 "$src/u98-q20-late.cpp" -o ./late
./hist 0 >u98-projection-hist-0.log &
pid0=$!
./hist 1 >u98-projection-hist-1.log &
pid1=$!
wait "$pid0" "$pid1"
python3 "$src/u98-projection-profiles.py" >profiles.log
./late | tee late.log
grep -Fxq 'disjoint shifted targets; 512 unique weight-19 cost-one phases; exceptional q20 mode: 0 support matches, 0 unsigned layouts, 0 phase attempts, 0 matches' late.log
if [[ "$mode" == full ]];then
 g++ -O3 -std=c++20 "$src/u98-projection-affine.cpp" -o ./affine
fi
python3 -u - "$src" "$mode" <<'PY'
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess,sys
src=Path(sys.argv[1]);mode=sys.argv[2]
cnt=total=0;runs=[]
counts=(0,0,1,1,55,130,250,302,374,344,299,190,144,77,48,7)
for q,n in enumerate(counts,6):
    cases=Path(f'q{q}-u98-explore.txt').read_text().splitlines()
    assert len(cases)==n and len(set(cases))==n
    if n==0:continue
    rows=(src/f'u98-recorded-q{q:02}.tsv').read_text().splitlines()
    assert len(rows)==n
    for case,row in zip(cases,rows):
        tok=row.split()
        assert tok[:9]==case.split() and tok[9] in ('lazy','affine')
        assert sorted(tok[10])==list('0123') and int(tok[11])>0
        assert tok[-2:]==['0','0']
        phases=int(tok[-3]);assert phases>=0
        cnt+=1;total+=phases;runs.append(case)
assert cnt==2222 and total==70711
print('RECORDED: 2222 exact profiles; 70711 final-phase trials; zero compatible signings')
if mode=='full':
    def run(case):
        out=subprocess.check_output(['./affine',*case.split()],text=True).strip().splitlines()
        a,b=out
        assert a.split()[2:]==['shared-parity','0','full','0'],a
        t=b.split()
        assert [t[1],*t[3:7],*t[8:12]]==case.split(),b
    with ThreadPoolExecutor(max_workers=8) as pool:
        for _ in pool.map(run,runs):pass
    print('COMPLETE: all 2222 exact profiles replayed with affine symmetry')
PY
