"""Exact re-resolutions of a fixed STS preserving fixed compatible auxiliary resolutions."""
from itertools import combinations, product
from collections import Counter
import json
def lowbits(n):
 while n:
  b=n&-n;yield b.bit_length()-1;n^=b
def bit(v):return 1<<v
class Fixed:
 def __init__(self,tr,aux):
  self.T=tuple(tr);self.R=aux
  self.TM=[sum(bit(x) for x in t) for t in tr]
  assert len(self.T)==117 and Counter(e for t in tr for e in combinations(t,2))==Counter(combinations(range(27),2))
  self.P=tuple(sum(bit(i) for i,t in enumerate(tr) if p in t) for p in range(27))
  self.tags=[{} for t in tr]; self.sigs={}
  for r,A in enumerate(aux):
   assert len(A)==9 and len({x for C in A for x in C})==81
   for c,C in enumerate(A):
    assert len(C)==9 and sum(1 for x in range(27) if any(x in tr[i] for i in C))==27
    for x in C:self.tags[x][r]=c
   for B in aux[:r]:
    assert all(len(set(C)&set(D))<=1 for C in A for D in B)
  for i,t in enumerate(self.tags): self.sigs.setdefault(tuple(sorted(t)),[]).append(i)
  self.same=[sum(bit(b) for b in range(117)
                 if a==b or self.TM[a]&self.TM[b] or any(self.tags[b].get(k)==v for k,v in self.tags[a].items()))
             for a in range(117)]
 def classes(self,reg):
  U=sum(bit(i) for i in reg)
  def go(Q,P,R):
   if not P:
    yield tuple(sorted(R));return
   opts=min((self.P[p]&Q for p in lowbits(P)),key=int.bit_count)
   for a in lowbits(opts):
    yield from go(Q&~self.same[a],P^self.TM[a],(*R,a))
  return list(go(U,(1<<27)-1,()))
 def split(self,reg,C):
  U=sum(bit(i) for i in reg);S=[sum(bit(i) for i in c)for c in C]
  pair={i:[x for x in S if x>>i&1] for i in reg}
  def stack(todo,cur):
   if not todo:
    yield tuple(sorted(cur));return
   cand=min(([r for r in pair[i] if r&todo==r]for i in lowbits(todo)),key=len)
   for x in cand:yield from stack(todo^x,(*cur,tuple(lowbits(x))))
  return stack(U,())
def read(path):
 W=json.load(open(path));T=sorted(tuple(t) for C in W['parallel'] for t in C)
 ix={t:i for i,t in enumerate(T)}
 A=[tuple(tuple(ix[tuple(t)] for t in C) for C in R) for R in W['orthogonal']]
 B=[tuple(sorted(ix[tuple(t)] for t in C)) for C in W['parallel']]
 return W,T,A,B
if __name__=='__main__':
 W,T,A,B=read('THREE-WITNESS.json')
 for cnt in (3,2,1):
  G=Fixed(T,A[:cnt]);n=1
  for s,b in sorted(G.sigs.items()):
   C=G.classes(b)
   F=list(G.split(b,C))
   n*=len(F)
   print(cnt,s,len(b),len(C),len(F),flush=True)
  print('TOTAL',cnt,n,flush=True)
