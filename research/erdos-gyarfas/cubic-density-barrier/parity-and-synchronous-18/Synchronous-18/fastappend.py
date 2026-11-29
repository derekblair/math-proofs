from commonN import *
from itertools import combinations
from random import Random
from pathlib import Path

def append_exact(H):
 G=adj(H);S=N*len(H);pair=list(combinations(range(N),2)); elook={x:i for i,x in enumerate(pair)}
 long=set();short=set();med=set()
 for i in range(N):
  a=S+i
  def dfs(u,d,old,trail):
   if u>=S and u>a:
    v=u-S
    if d==2:short.add((i,v))
    elif d==4:
     for x in trail[1:-1]:
      if x>=S:med.add((i,v,x-S))
     # Encode paths by the only possible internal last-layer vertex;
     # if there is none the path is valid irrespective of the junction.
     if not any(x>=S for x in trail[1:-1]):med.add((i,v,-1))
    elif d==6:long.add((i,v))
   if d==6:return
   for v in G[u]:
    if not old>>v&1:dfs(v,d+1,old|1<<v,trail+[v])
  dfs(a,0,1<<a,[a])
 allowed=[e for e in pair if e not in short|long]
 if any(sum(v in e for e in allowed)<2 for v in range(N)):return
 # Length-four paths with a last-layer interior. At most one interior
 # last-layer site (sites at internal distances 1,3 are opposite shore).
 P={}
 for v,u,x in med:P.setdefault((v,u),set()).add(x)
 no=[0]*len(allowed)
 for i,(a,b) in enumerate(allowed):
  for j in range(i):
   c,d=allowed[j];X={a,b}&{c,d}; bad=False
   if X:
    x=next(iter(X));p,q=sorted(({a,b,c,d}-{x}));bad=bool(P.get((p,q),set())-{x})
   else:
    bad=(edge(a,c) in short and edge(b,d) in short) or (edge(a,d) in short and edge(b,c) in short)
   if bad:no[i]|=1<<j;no[j]|=1<<i
 A=[0]*N
 for i,(u,v) in enumerate(allowed):A[u]|=1<<i;A[v]|=1<<i
 def bits(a):
  while a:
   v=(a&-a).bit_length()-1;a&=a-1;yield v
 selected=[set()for _ in range(N)]
 def add_bad(a,b):
  # An 8-cycle with >=3 new sites arises from a completed 3-edge
  # path with ends joined by old 2-path or a completed projected C4.
  for x,y in [(a,b),(b,a)]:
   for u in selected[y]-{x}:
    for v in selected[u]-{x,y}:
     if v!=u and (edge(x,v) in short or v in selected[x]):return True
   for u in selected[x]-{y}:
    for v in selected[y]-{x,u}:
     if edge(u,v) in short or v in selected[u]:return True
  return False
 def f(r,mask,ans):
  if not any(r):yield ans;return
  S=[i for i in range(N) if r[i]]
  h=min(S,key=lambda j:((mask&A[j]).bit_count()-r[j],j))
  U=mask&A[h]
  if U.bit_count()<r[h]:return
  for take in combinations(list(bits(U)),r[h]):
   V=mask & ~A[h];d=r[:];d[h]=0;ls=[];ok=True
   for k in take:
    if any(no[k]>>j&1 for j in ls):ok=False;break
    a,b=allowed[k];v=a+b-h
    if d[v]==0:ok=False;break
    selected[h].add(v);selected[v].add(h);ls.append(k)
    if add_bad(h,v):ok=False;break
    d[v]-=1; V&=~no[k]
    if not d[v]:V&=~A[v]
   if ok:yield from f(d,V,ans+[allowed[j] for j in ls])
   for k in ls:
    a,b=allowed[k];v=a+b-h;selected[h].remove(v);selected[v].remove(h)
 yield from f([2]*N,(1<<len(allowed))-1,[])

if __name__=='__main__':
 lines=Path('seed'+str(N)+'.g6').read_text().splitlines()
 # Capped scout: visit deterministic shuffled catalog to broaden coverage.
 Random(315887).shuffle(lines)
 alive=0
 for j,line in enumerate(lines):
  if j<(int(sys.argv[2]) if len(sys.argv)>2 else 0):continue
  for C,F in factors(graph6(line)):
   E=[edge(u,v) for c in C for u,v in edges_of(c)]
   L=[prepend_l(E),append_l(F)]
   for R in append_exact(L):
    H=L+[append_l(R)]
    assert not cycle_new(H)
    alive+=1
    for Q in append_exact(H):
     P=H+[append_l(Q)]
     assert not cycle_new(P)
     Path('fast-witness5-'+str(N)+'.json').write_text(json.dumps(P))
     print('WITNESS5',j,alive,flush=True)
     sys.exit()
  print('catalogue',j+1,'four layouts',alive,flush=True)
