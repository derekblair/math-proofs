#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mode=${1:-verify}
case "$mode" in verify|full) ;; *) exit 2;; esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
python3 "$src/u92-coordinate-control.py"
python3 "$src/u92-plane-stabilizer.py" >group.log
grep -Fxq 'all affine target automorphisms: 144 quotient and modulation compatible linear actions: 48' group.log
cmp u92-plane-actions.inc "$src/u92-plane-actions.inc"
g++ -O3 -std=c++20 "$src/u92-projection-hist.cpp" -o ./hist
g++ -O3 -std=c++20 "$src/u92-q18-late.cpp" -o ./late
./hist >u92-projection-hist.log
python3 "$src/u92-projection-profiles.py" >profile.log
./late 2 | tee late2.log
./late 57 | tee late57.log
grep -Fxq 'q18 scope 2: matched support layouts 5376, unsigned layouts 0, sign-pair work 0, compatible phases 0' late2.log
grep -Fxq 'q18 scope 57: matched support layouts 506880, unsigned layouts 18432, sign-pair work 38400, compatible phases 0' late57.log
if [[ "$mode" == full ]];then
 for item in 'lazy u92-projection-lazy.cpp' 'translation u92-projection-lazy-translated.cpp' 'pair-translation u92-projection-pair-cached-translated.cpp' 'affine u92-projection-lazy-affine.cpp';do
  read -r exe file <<<"$item"
  g++ -O3 -std=c++20 "$src/$file" -o "$exe"
 done
fi
python3 -u - "$src" "$mode" <<'PY'
import subprocess,sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
src=Path(sys.argv[1]);mode=sys.argv[2]
runs=[]
n=trials=0
def check(a,b,c):
    p=a.split();k=b.split()
    assert p[0]=='phase-test' and p[2:]==['shared-parity','0','full','0'],a
    assert c==tuple(map(int,[k[1],*k[3:7],*k[8:12]])),b
    return int(p[1])
for q,m in [(14,222),(15,201),(16,131),(17,99),(18,95)]:
    cases=[tuple(map(int,s.split())) for s in Path(f'q{q}-u92-explore.txt').read_text().splitlines()]
    assert len(cases)==m and len(set(cases))==m
    if q==18:cases=[c for i,c in enumerate(cases) if i not in (2,57)]
    rows=(src/f'u92-middle-q{q}-recorded.log').read_text().splitlines()
    assert len(rows)==len(cases)*3
    for c,exe,a,b in zip(cases,rows[::3],rows[1::3],rows[2::3]):
        name=exe.removeprefix('solver ')
        assert name in {'lazy','translation','pair-translation','affine'}
        n+=1;trials+=check(a,b,c);runs.append((name,c,(a,b)))
assert n==746 and trials==601354
print('RECORDED: 746 generic scopes, 601354 phase tests, zero compatible signings; two specialized scopes also excluded')
if mode=='full':
    def run(r):
        name,c,baseline=r
        raw=subprocess.check_output(['./'+name,*map(str,c)],text=True).strip().splitlines()
        assert len(raw)==2,raw
        check(*raw,c)
        assert raw[0]==baseline[0],(name,c,raw,baseline)
    with ThreadPoolExecutor(max_workers=5) as p:
        for _ in p.map(run,runs):pass
    print('COMPLETE: freshly replayed all 746 generic scopes')
PY
