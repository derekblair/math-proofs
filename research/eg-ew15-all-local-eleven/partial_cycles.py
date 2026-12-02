from pathlib import Path
from collections import Counter
from itertools import combinations,accumulate
from functools import lru_cache
from pair import solve,face,get_graph,edge,RIM
import sys
def pick(g,amb):
 n={a:sum(1<<b for b in gs) for a,gs in g.items()}
 z={a:sum(1<<b for b in amb[a]) for a in g}
 def rec(a,b,used,path):
  j=len(path)
  if j in (4,8,16,32) and n[b]>>a&1:return path
  if j==32:return
  avail=n[b]&~used&~((1<<(a+1))-1)
  while avail:
   t=avail&-avail;avail-=t;c=t.bit_length()-1
   V=rec(a,c,used|t|z[c],path+(c,))
   if V:return V
 for a in g:
  if V:=rec(a,a,(1<<a)|z[a],(a,)):return V
@lru_cache(None)
def prep(G):
 return tuple(accumulate((0,)+G[:-1]))
def run(G,F):
 B=prep(G)
 fs={j:face(i%15,r,f,30+7*j) for j,(i,r,f) in enumerate(zip(B,G,F)) if f}
 g=get_graph(RIM+[e for z in fs.values() for e in edge(z)])
 assert g is not None
 amb={a:set() for a in g}
 for j,k in combinations(fs,2):
  i,r,f=B[j],G[j],F[j];a,q,h=B[k],G[k],F[k];d=(a-i)%15
  rr=solve(r,f,d,q,h)
  if rr is None:return (-1,j,k)
  def g1(x):return ((x+i)%15 if x<15 else 15+((x-15+i)%15)) if x<30 else x-30+30+7*j
  def g2(x):return ((x+i)%15 if x<15 else 15+((x-15+i)%15)) if x<30 else x-40+30+7*k
  for x,y in rr:
   x,y=g1(x),g2(y)
   if x!=y:amb[x].add(y);amb[y].add(x)
 if V:=pick(g,amb):
  assert len(V) in (4,8,16,32) and len(set(V))==len(V)
  assert all(y in g[x] for x,y in zip(V,V[1:]+V[:1]))
  assert all(y not in amb[x] for x,y in combinations(V,2))
  return V
 return ()
if __name__=='__main__':
 counts=Counter()
 for line in sys.stdin:
  k,g,f=line.split()
  G=tuple(int(x) for x in g)
  F=tuple(10 if x=='X' else int(x) for x in f)
  V=run(G,F)
  t=f.count('X'); mult=sum(r*(a==10) for r,a in zip(G,F))
  counts[t,mult,len(V)]+=1
  if not V:print(k,g,f,flush=True)
 print(sorted(counts.items()),file=sys.stderr,flush=True)
