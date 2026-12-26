#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mode=${1:-ledger}
case "$mode" in ledger|verify|full) ;; *) exit 2;; esac
for group in first q11-12-14 q15-20 q16 q19 q17-18; do
  bash "$src/replay-rank7-row9-$group.sh" "$mode"
done
python3 - "$src" <<'PY'
from collections import Counter
from pathlib import Path
import sys
s=Path(sys.argv[1])
expected=dict(zip(range(6,22),(0,0,0,1,67,97,216,724,2207,1912,1413,1491,1290,640,90,70)))
census={}; tried=compatible=0;bounds=0
for group in ('first','q11-12-14','q15-20','q16','q19','q17-18'):
 rows={}
 for f in sorted(s.glob(f'row9-{group}-ledger-*.tsv')):
  for line in f.read_text().splitlines():
   i,q,*v=line.split()
   d=rows.setdefault(int(q),[Counter(),0,0,0])
   assert int(i)==d[3] and len(v)==12
   d[0][v[-4]]+=1;d[1]+=int(v[-2]);d[2]+=int(v[-1]);d[3]+=1
 for line in (s/f'row9-{group}-counts.log').read_text().splitlines():
  q,types,a,b=line.split();q=int(q)
  assert q not in census
  counter,x,y,n=rows.pop(q,(Counter(),0,0,0))
  r=Counter() if types=='-' else Counter({k:int(v) for k,v in [z.split(':') for z in types.split(',')]})
  assert counter==r and (int(a),int(b))==(x,y)
  census[q]=n;tried+=x;compatible+=y;bounds+=counter['A']
 assert not rows
assert census==expected and sum(census.values())==10218
assert (tried,compatible,bounds)==(14794,1542,36)
print('ROW 9 COMPLETE:',sum(census.values()),'profiles;',bounds,'affine exclusions;',tried,'nominal phase trials;',compatible,'compatible projected signings; zero physical survivors.')
PY
