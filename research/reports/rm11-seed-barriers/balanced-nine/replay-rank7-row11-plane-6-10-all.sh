#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mode=${1:-ledger}
case "$mode" in ledger|verify|full) ;; *) exit 2;; esac
for group in first q13-15 close; do
 bash "$src/replay-rank7-row11-plane-6-10-$group.sh" "$mode"
done
python3 - "$src" <<'PY'
from collections import Counter
from pathlib import Path
import sys
s=Path(sys.argv[1])
expected=dict(zip(range(6,22),(0,0,1,13,110,237,439,878,944,721,500,504,319,137,48,7)))
census={};tried=compatible=bounds=0
for group in ('first','q13-15','close'):
 rows={}
 for f in sorted(s.glob(f'row11-plane-6-10-{group}-ledger-*.tsv')):
  for l in f.read_text().splitlines():
   i,q,*v=l.split();d=rows.setdefault(int(q),[Counter(),0,0,0])
   assert int(i)==d[3] and len(v)==12
   d[0][v[-4]]+=1;d[1]+=int(v[-2]);d[2]+=int(v[-1]);d[3]+=1
 for l in (s/f'row11-plane-6-10-{group}-counts.log').read_text().splitlines():
  q,types,a,b=l.split();q=int(q);assert q not in census
  cnt,x,y,n=rows.pop(q,(Counter(),0,0,0))
  r=Counter() if types=='-' else Counter({k:int(v) for k,v in [z.split(':') for z in types.split(',')]})
  assert cnt==r and (x,y)==(int(a),int(b))
  census[q]=n;tried+=x;compatible+=y;bounds+=cnt['A']
 assert not rows
assert census==expected and sum(census.values())==4858
assert (tried,compatible,bounds)==(55687,3,84)
print('ROW 11 COMPLETE:',sum(census.values()),'profiles;',bounds,'affine exclusions;',tried,'nominal phase trials;',compatible,'compatible projected signings; zero physical survivors.')
PY
