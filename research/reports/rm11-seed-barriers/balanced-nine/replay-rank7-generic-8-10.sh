#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mode=${1:-verify}
case "$mode" in verify|full) ;; *) exit 2;; esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
cp "$src/rank7-generic-short-catalogue-input.log" rank7-short-orbits.log
g++ -O3 -std=c++20 "$src/rank7-generic-hist.cpp" -o ./rank7-generic-hist
g++ -O3 -std=c++20 "$src/rank7-generic-late-8-10.cpp" -o ./late
for i in 8 10;do
 python3 "$src/rank7-generic-configure.py" "$i" --plane 6 10
 cmp "generic-$i.cfg" "$src/generic-$i.cfg"
 cmp "generic-$i.json" "$src/generic-$i.json"
 python3 "$src/rank7-generic-profile-sweep.py" "generic-$i"
done
./late generic-8.cfg 0 | tee late0.log
./late generic-10.cfg 1 | tee late1.log
./late generic-10.cfg 2 | tee late2.log
grep -Fxq 'mode 0 anchor masks 32 unsigned layouts 7 split 0 phase pair trials 2 matches 0' late0.log
grep -Fxq 'mode 1 anchor masks 730784 unsigned layouts 3833 split 0 phase pair trials 48 matches 0' late1.log
grep -Fxq 'mode 2 anchor masks 92224 unsigned layouts 47804 split 215 phase pair trials 415 matches 0' late2.log
if [[ "$mode" == full ]];then
 g++ -O3 -std=c++20 "$src/rank7-generic-projection-solver.cpp" -o ./solver
fi
python3 -u - "$src" "$mode" <<'PY'
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os,subprocess,sys
src=Path(sys.argv[1]);mode=sys.argv[2]
jobs=[];skip={(8,19,80),(10,18,293),(10,19,40)};seen=set()
for orb,expected,total in [(8,5050,25079),(10,5204,92184)]:
 raw=[]
 for file in sorted(src.glob(f'generic-{orb}-records-*.tsv')):
    raw.extend(file.read_text().splitlines())
 cases=0;trials=0
 for q in range(6,22):
    rows=Path(f'generic-{orb}-q{q}.cases').read_text().splitlines()
    assert len(set(rows))==len(rows)
    for i,r in enumerate(rows):
        key=(orb,q,i)
        if key in skip:seen.add(key);continue
        t=raw[cases].split()
        assert len(t)==12 and t[:9]==r.split() and t[10:]==['0','0']
        trials+=int(t[9]);cases+=1
        jobs.append((orb,r))
 assert (len(raw),cases,trials)==(expected,expected,total)
 print(f'RECORDED orbit {orb}: {cases} generic profiles; {trials} phase trials')
assert seen==skip
if mode=='full':
    def run(job):
        orb,r=job
        a,b=subprocess.check_output(['./solver',f'generic-{orb}.cfg',*r.split()],text=True).strip().splitlines()
        assert a.split()[2:]==['shared-parity','0','full','0'],a
        t=b.split();assert [t[1],*t[3:7],*t[8:12]]==r.split()
    with ThreadPoolExecutor(max_workers=int(os.environ.get('RANK7_WORKERS','3'))) as pool:
        for _ in pool.map(run,jobs):pass
    print('COMPLETE: freshly reran all 10254 generic profiles and three special checks')
PY
