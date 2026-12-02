from pathlib import Path
import ast
from itertools import accumulate,combinations
from collections import Counter
import sys,os
BREG=[tuple(map(int,z)) for z in Path('breaks.txt').read_text().splitlines()]
assert len(BREG)==358
expected={'contiguous':set(range(358)),'one':set(),'many':set()}
for k,G in enumerate(BREG):
 B=tuple(accumulate((0,)+G[:-1]))
 pairs=[]
 for i,g in enumerate(G):
  if g!=5:continue
  s=(B[i]+2+15)%30
  if s in B and G[B.index(s)]==1:pairs.append((i,B.index(s)))
 for x in pairs:expected['one'].add((k,x))
 for n in (2,3):
  for W in combinations(pairs,n):
   starts=tuple(B[i]%15 for i,j in W)
   if all(min((a-b)%15,(b-a)%15)>=4 for a,b in combinations(starts,2)):
    expected['many'].add((k,W))
assert set(map(len,expected.values()))=={358,210,47}
timeline=[]
for prefix in sys.argv[1:]:
 C=Counter();seen=set()
 for j in range(3):
  measure=(0,0,0)
  assert Path(f'{prefix}{j}.log').read_bytes()==b''
  for l in Path(f'{prefix}{j}.stats').read_text().splitlines():
   if l.startswith('('):
    d=ast.literal_eval(l[l.index('{'):l.index('}')+1])
    measure=tuple(d.get(k,0) for k in ('nodes','quotient nodes','learned'))
    C.update(dict(zip(('nodes','quotients','learned'),measure)))
   elif l.startswith('#'):
    w=l.split(' ',2);k=int(w[1]);assert k%3==j and l.split()[-1]=='0'
    if prefix=='many':
     W=ast.literal_eval(w[2].rsplit(' ',1)[0]);tag=(k,W);C[f'{len(W)}-exception scopes']+=1
    elif prefix=='one':
     r,s,res=map(int,w[2].split());tag=(k,(r,s))
    else:
     assert w[0]=='#' and w[2]=='0';tag=k
    assert tag not in seen;seen.add(tag);C['scopes']+=1
    timeline.append(f'{prefix} {j} {tag!r} {measure!r}')
    measure=(0,0,0)
 assert seen==expected[prefix],(prefix,expected[prefix]-seen,seen-expected[prefix])
 print(prefix,*sorted(C.items()))
if p:=os.environ.get('SCOPE_OUTPUT'):
 Path(p).write_text(''.join(l+'\n' for l in timeline))
