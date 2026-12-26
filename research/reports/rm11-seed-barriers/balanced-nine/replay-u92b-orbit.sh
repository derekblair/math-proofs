#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mode=${1:-verify}
case "$mode" in verify|full) ;; *) exit 2;; esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
python3 "$src/u92b-coordinate-control.py"
python3 "$src/rank7-generic-plane-stabilizer.py" u92b 80040446 d5505002 0,4,8,9,10,15,16,32,64,116 2 | tee group.log
grep -Fxq 'u92b small target cardinality 6 automorphisms 720 compatible 48' group.log
cmp u92b-plane-actions.inc "$src/u92b-plane-actions.inc"
g++ -O3 -std=c++20 "$src/u92b-projection-hist.cpp" -o ./hist
./hist 0 >u92b-projection-hist-0.log &
pid0=$!
./hist 1 >u92b-projection-hist-1.log &
pid1=$!
wait "$pid0" "$pid1"
python3 "$src/u92b-projection-profiles.py" >profiles.log
if [[ "$mode" == full ]];then
 g++ -O3 -std=c++20 "$src/u92b-projection-affine-bounded.cpp" -o ./affine
fi
python3 -u - "$src" "$mode" <<'PY'
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess,sys
src=Path(sys.argv[1]);mode=sys.argv[2]
cnt=total=0;runs=[]
counts=(2,2,5,6,7,14,55,206,441,571,693,371,104,56,48,7)
for q,n in enumerate(counts,6):
    cases=Path(f'q{q}-u92b-explore.txt').read_text().splitlines()
    assert len(cases)==n and len(set(cases))==n
    if n==0:continue
    rows=(src/f'u92b-recorded-q{q:02}.tsv').read_text().splitlines()
    assert len(rows)==n
    for case,row in zip(cases,rows):
        tok=row.split()
        assert tok[:9]==case.split() and tok[9] in ('bounded','affine')
        assert sorted(tok[10])==list('0123') and int(tok[11])>0
        assert tok[-2:]==['0','0']
        phases=int(tok[-3]);assert phases>=0
        cnt+=1;total+=phases;runs.append(case)
assert cnt==2588 and total==8971
print('RECORDED: 2588 exact profiles; 8971 final-phase trials; zero compatible signings')
if mode=='full':
    def run(case):
        out=subprocess.check_output(['./affine',*case.split()],text=True).strip().splitlines()
        a,b=out
        assert a.split()[2:]==['shared-parity','0','full','0'],a
        t=b.split()
        assert [t[1],*t[3:7],*t[8:12]]==case.split(),b
    with ThreadPoolExecutor(max_workers=3) as pool:
        for _ in pool.map(run,runs):pass
    print('COMPLETE: all 2588 exact profiles replayed with affine symmetry')
PY
