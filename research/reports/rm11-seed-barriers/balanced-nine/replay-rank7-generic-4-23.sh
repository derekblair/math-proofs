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
g++ -O3 -std=c++20 "$src/rank7-generic-projection-solver.cpp" -o ./solver
python3 "$src/rank7-generic-configure.py" 4 --plane 1 8 | tee gc4.log
python3 "$src/rank7-generic-configure.py" 23 --plane 6 10 | tee gc23.log
for i in 4 23;do
 cmp "generic-$i.cfg" "$src/generic-$i.cfg"
 cmp "generic-$i.json" "$src/generic-$i.json"
 python3 "$src/rank7-generic-profile-sweep.py" "generic-$i"
done
python3 - <<'PY'
from pathlib import Path
p=Path('generic-23.cfg').read_text().splitlines()
Path('generic-23-translations.cfg').write_text('\n'.join([*p[:3],'1',' '.join(map(str,range(32)))])+'\n')
PY
./solver generic-23-translations.cfg 19 18 19 19 19 9 1 1 1 | tee translation.log
grep -Fxq 'phase-test 882 shared-parity 2 full 0' translation.log
python3 -u - "$src" "$mode" <<'PY'
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os,subprocess,sys
src=Path(sys.argv[1]);mode=sys.argv[2]
jobs=[]
for orb,expected,total in [(4,3530,14105),(23,4141,64117)]:
    cases=0;trials=0
    record={}
    for f in sorted(src.glob(f'generic-{orb}-records-*.tsv')):
        for row in f.read_text().splitlines():
            q=int(row.split()[0])
            record.setdefault(q,[]).append(row)
    for q in range(6,22):
        rows=Path(f'generic-{orb}-q{q}.cases').read_text().splitlines()
        if not rows:continue
        raw=record.pop(q)
        assert len(rows)==len(raw)==len(set(rows))
        for i,(r,s) in enumerate(zip(rows,raw)):
            t=s.split();assert len(t)==12 and t[:9]==r.split()
            p,k,f=map(int,t[9:]);assert p>=0 and f==0
            assert k==int((orb,q,i)==(23,19,57))
            cases+=1;trials+=p;jobs.append((orb,r,k))
    assert (cases,trials)==(expected,total) and not record
    print(f'RECORDED orbit {orb}: {cases} profiles; {trials} final-phase trials')
if mode=='full':
    def run(job):
        orb,r,k=job
        out=subprocess.check_output(['./solver',f'generic-{orb}.cfg',*r.split()],text=True).strip().splitlines()
        p,t=out;p=p.split();t=t.split()
        assert p==['phase-test',p[1],'shared-parity',str(k),'full','0'],out
        assert [t[1],*t[3:7],*t[8:12]]==r.split(),out
    with ThreadPoolExecutor(max_workers=int(os.environ.get('RANK7_WORKERS','3'))) as pool:
        for _ in pool.map(run,jobs):pass
    print('COMPLETE: freshly reran all generic profiles and the physical exception')
PY
