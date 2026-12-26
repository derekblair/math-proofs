#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mode=${1:-ledger}
case "$mode" in ledger|verify|full) ;; *) exit 2;; esac
for group in first q21 q11 q12-18-19 q13-15-16 q14 q17; do
  bash "$src/replay-rank7-row18-$group.sh" "$mode"
done
python3 - "$src" <<'PY'
from collections import Counter
from pathlib import Path
import sys
s=Path(sys.argv[1])
expected=dict(zip(range(6,22),(1,25,48,101,341,1119,1549,2090,2555,1782,1056,740,319,137,48,7)))
census={}; tried=compatible=0
for group in ('first','q21','q11','q12-18-19','q13-15-16','q14','q17'):
 rows={}
 for f in sorted(s.glob(f'row18-{group}-ledger-*.tsv')):
  for line in f.read_text().splitlines():
   i,q,*v=line.split()
   d=rows.setdefault(int(q),[Counter(),0,0,0])
   assert int(i)==d[3] and len(v)==12
   d[0][v[-4]]+=1;d[1]+=int(v[-2]);d[2]+=int(v[-1]);d[3]+=1
 counts=(s/f'row18-{group}-counts.log').read_text().splitlines()
 assert len(counts)==len(rows)
 for line in counts:
  q,types,a,b=line.split(); q=int(q)
  assert q not in census
  counter,x,y,n=rows[q]
  assert counter==Counter({k:int(v) for k,v in [z.split(':') for z in types.split(',')]})
  assert (int(a),int(b))==(x,y)
  census[q]=n; tried+=x;compatible+=y
assert census==expected and sum(census.values())==11918
print('ROW 18 COMPLETE:',sum(census.values()),'profiles;',tried,'nominal phase trials;',compatible,'compatible projected signings; zero physical survivors.')
PY
