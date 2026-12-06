"""Project four-label rooted states at exactly three shared labels."""
from itertools import permutations
from collections import defaultdict
from pathlib import Path
import sys
PER=tuple(permutations(range(4)))

def recode(index):
 x=[index&3,index>>2&3,index>>4&3]
 return x+[1^x[0]^x[1]^x[2]]

O4=[]
for line in Path(sys.argv[1]).read_text().splitlines():
 if not line.strip():continue
 f,c=line.split()
 O4.append((int(f,16),tuple(map(int,c))))

def entries():
 for n,(f,c) in enumerate(O4):
  col=[recode(i) for i in range(64) if f>>i&1]
  for q,p in enumerate(PER):
   if not all(c[1<<i] for i in p[:3]):continue
   k=4 if c[1<<p[3]] else 3
   def mask(m):return sum(1<<p[i] for i in range(4) if m>>i&1)
   cm=[c[mask(m)] for m in range(16)]
   fc=frozenset(x[p[0]]+4*x[p[1]] for x in col if x[p[3]]==0)
   if k==3:
    if len(fc)==16:continue
    yield k,fc,tuple(cm[:8]),(n,q)
   if k==4 and cm[8]>=4:
    cc=tuple(min(cm[m],cm[m+8]) for m in range(8))
    if len(fc)==16:continue
    assert fc
    yield k,fc,cc,(n,q)
spaces={3:{},4:{}}
for k,f,c,prov in entries():spaces[k].setdefault((f,c),prov)
print('raw distinct three-label nonfull caps',len(spaces[3]),'four-label nonfull feasible interfaces',len(spaces[4]))
good={};bad=[]
for a in spaces[4]:
 f,c=a
 hits=[b for b in spaces[3] if b[0]<=f and all(y>=x for x,y in zip(c,b[1]))]
 if hits:good[a]=min(hits,key=lambda u:(len(u[0]),tuple(sorted(u[0])),u[1]))
 else:bad.append(a)
print('dominated',len(good),'bad',len(bad))
for f,c in bad[:20]:print(sorted(f),c,spaces[4][f,c])
if not bad:
 print('distinct replacements used',len(set(good.values())))

# Relative five-mark tests on the larger side using every cap profile whose
# cut array dominates the projected interface of the smaller side.
PAL=tuple((0,)+p for p in permutations((1,2,3)))
def palsum(A,B):
 return {p[(x^y)&3]+4*p[(x^y)>>2] for x in A for y in B for p in PAL}
left=[]
for a in bad:
 f,c=a
 Z=frozenset(range(16))-f
 tested=[b for b in spaces[3] if all(y>=x for x,y in zip(c,b[1]))]
 fail=[b for b in tested if len(palsum(Z,b[0]))!=16]
 if fail:good[a]=fail[0]
 else:left.append(a)
print('additional relative exclusions',len(bad)-len(left),'left',len(left))
for f,c in left:print(sorted(f),c)
tests2=[({0},1,0),({1},0,1),({2,3},1,1),({0,2,3},1,2),({1,2,3},2,1),({0,1,2,3},4,4)]
test4left=[]
for f,c in left:
 demand=frozenset(range(16))-f
 fail=False
 for i in range(3):
  xx = { ((x&3) if i==0 else (x>>2) if i==1 else (1^(x&3)^(x>>2))) for x in demand }
  for S,p,q in tests2:
   if p>=c[7^(1<<i)] and q>=c[1<<i]:
    if len({a^b for a in S for b in xx})!=4:
     fail=True;break
  if fail:break
 if not fail:test4left.append((f,c))
print('fixed-stem four projections exclude',len(left)-len(test4left),'left',len(test4left))
for f,c in test4left:print('remaining',sorted(f),c)
if len(sys.argv)>2:
 labels={}
 for ln in Path(sys.argv[2]).read_text().splitlines():
  f,ch,fl=ln.split()
  labels[int(f,16),tuple(map(int,ch))]=int(fl,16)
 kept={}
 for k,f,c,prov in entries():
  if k!=4 or (f,c) not in test4left:continue
  n,p=prov
  if labels[O4[n]]>>(PER[p][3])&1:kept[(f,c)]=prov
 print('LCA-support4 filter removes',len(test4left)-len(kept),'left',len(kept))
 for f,c in kept:print('LCA remaining',sorted(f),c,kept[(f,c)])
