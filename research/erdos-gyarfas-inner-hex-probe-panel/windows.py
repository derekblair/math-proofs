from itertools import combinations
from collections import defaultdict
PWR={4,8,16,32,64,128}
pairs=tuple(combinations(range(4),2))
match=(((0,1),(2,3)),((0,3),(1,2)))
S=(15,16,17,2)
def make(mode):
 K=23-mode
 E=[(i,(i+1)%15) for i in range(15)]+[(1,15),(15,16),(16,17),(17,3)]
 p=[0,*range(18,K),4+mode];E.extend(zip(p,p[1:]))
 H=defaultdict(set)
 for a,b in E:H[a].add(b);H[b].add(a)
 return H
def paths(g,a,b):
 R=[]
 def go(L):
  if L[-1]==b:R.append(L);return
  for v in sorted(g[L[-1]]):
   if v not in L:go(L+(v,))
 go((a,));return R
def supports(mode):
 g=make(mode)
 A={p:paths(g,S[p[0]],S[p[1]]) for p in pairs}
 W={p:{len(x)-1 for x in L} for p,L in A.items()}
 pack={}
 for M in (*match,((0,2),(1,3))):
  P,Q=M
  pack[M]={len(u)+len(v)-2 for u in A[P] for v in A[Q] if set(u).isdisjoint(v)}
 return W,pack
def local_targets(mode,cap,powers):
 W,F=supports(mode)
 P=[[(p,sorted(t)) for p,t in W.items()], [(M,sorted(t)) for M,t in F.items()]]
 left={}
 for p in pairs:
  e=int(p not in cap)
  a={d-2-e for d in PWR}
  left[p]=sorted(s for s in a if s>0 and all(s+b+2 not in powers for b in W[p]))
 l4=sorted(d-4 for d in PWR if d>=8 and all(d+b not in powers for b in F[cap]))
 return P,left,l4
if __name__=='__main__':
 for mode in (0,1):
  W,F=supports(mode)
  assert F[match[0]]==F[match[1]]=={3,11,16} and not F[((0,2),(1,3))]
  print('mode',mode,'paths',[(p,sorted(t)) for p,t in W.items()],'pack',[(M,sorted(t)) for M,t in F.items()])
  for cap,p in zip(match,((1,2),(0,1))):
   for powers in (PWR&{4,8,16,32},PWR):
    _,left,l4=local_targets(mode,cap,powers)
    assert all(x not in left[p] for x in (1,5,13,29))
    assert 12 not in l4
    if powers==PWR:assert not left[p]
    print('cap',cap,'excluded exterior targets',sorted(powers),'spectrum rows still allowed',left,l4)
