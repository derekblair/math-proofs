from collections import Counter
from itertools import combinations
from pair import solve,face,get_graph,edge,BASE
from core import sched,boundary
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
stats=Counter(); remain=[]; ledger=[]
for A,t in sorted(sched.items()):
 B=boundary(A); fs=[face(i%15,r,f,30+6*j) for j,(i,r,f) in enumerate(B)]
 g=get_graph(BASE+[e for z in fs for e in edge(z)])
 assert g is not None
 amb={a:set() for a in g}
 ok=True
 for j,k in combinations(range(15),2):
  i,r,f=B[j];a,q,h=B[k];d=(a-i)%15
  rr=solve(r,f,d,q,h)
  if rr is None:ok=False;break
  def g1(x):return ((x+i)%15 if x<15 else 15+((x-15+i)%15)) if x<30 else x-30+30+6*j
  def g2(x):return ((x+i)%15 if x<15 else 15+((x-15+i)%15)) if x<30 else x-40+30+6*k
  for x,y in rr:
   x,y=g1(x),g2(y)
   if x!=y:amb[x].add(y);amb[y].add(x)
 key=''.join(str(a)+str(b)+str(s) for _,(a,b),s in A)
 if not ok:
  stats[t,'bad pair']+=1
  ledger.append(f'{t} {key} impossible-pair {j} {k}')
  continue
 if V:=pick(g,amb):
  assert len(V) in (4,8,16,32) and len(set(V))==len(V)
  assert all(y in g[x] for x,y in zip(V,V[1:]+V[:1]))
  assert all(y not in amb[x] for x,y in combinations(V,2))
  stats[t,len(V)]+=1
  ledger.append(f"{t} {key} cycle "+','.join(map(str,V)))
 else:
  stats[t,'residual']+=1
  remain.append((A,t))
assert len(sched)==268 and len(ledger)==268 and len(remain)==0
assert sum(v for (t,k),v in stats.items() if k=='bad pair')==134
assert sum(v for (t,k),v in stats.items() if k==16)==1
assert sum(v for (t,k),v in stats.items() if k==32)==133
print(*ledger,sep='\n')
print(sorted(stats.items(),key=str),flush=True)
print(solve.cache_info(),flush=True)
print(len(remain),flush=True)
