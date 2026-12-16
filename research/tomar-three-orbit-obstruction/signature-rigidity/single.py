"""All base KTS re-resolutions preserving one chosen compatible auxiliary resolution."""
from search import PG,LINE,GOOD,chart,compatible
from signature import Fixed,read
from itertools import product,combinations
from collections import Counter,defaultdict
from math import prod
import argparse

def scan(path):
 W,T,A,B0=read(path)
 for t,R0 in enumerate(A):
  F=Fixed(T,[R0])
  regs=[]
  for s,R in sorted(F.sigs.items()):
   Y=list(F.split(R,F.classes(R)));regs.append(Y)
   assert Y
  candidates=F.classes(range(117))
  N=prod(map(len,regs)); tot=Counter(); hist=Counter(); picks=Counter(); maxr=0
  for Bparts in product(*regs):
   B=sum(Bparts,())
   owner=[-1]*117
   for j,C in enumerate(B):
    for b in C:owner[b]=j
   fixed={j for j,C in enumerate(B) if not F.tags[C[0]]}
   J=defaultdict(list)
   for X in candidates:
    v=0
    for a in X:v|=1<<owner[a]
    if v.bit_count()!=9:continue
    m={j for j in range(13) if not v>>j&1}
    if len(m&fixed)==1:J[v].append(X)
   possible=[]
   for v,X in J.items():
    U=[b for j,C in enumerate(B)if v>>j&1 for b in C]
    R=list(F.split(U,X))
    tot['new_resolutions']+=len(R)
    if not R:continue
    possible.append(({j for j in range(13) if not v>>j&1},R))
   mx=1+(len(possible)>0)
   for (m,X),(n,Y) in combinations(possible,2):
    if len(m&n)!=1:continue
    for RX,RY in product(X,Y):
     if compatible(RX,RY):
      mx=3
      tot['triples']+=1
      for s,Z in possible:
       if s in (m,n) or len(s&m)!=1 or len(s&n)!=1 or chart([fixed,m,n,s]) not in GOOD:continue
       for RZ in Z:
        if compatible(RX,RZ) and compatible(RY,RZ):
         print('FOUND FOUR',path,t, B, R0,RX,RY,RZ,flush=True);return
   hist[mx]+=1
   picks[len(possible)]+=1
  print(path,'fixed',t,'base re-resolutions',N,'one-fixed compatible candidate classes',len(candidates),
        'max compatible histogram',dict(hist), 'live additional mask counts',dict(picks),'stats',dict(tot),flush=True)
if __name__=='__main__':
 q=argparse.ArgumentParser();q.add_argument('path',nargs='?',default='THREE-WITNESS.json');a=q.parse_args();scan(a.path)
