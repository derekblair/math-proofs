from functools import lru_cache
from itertools import product
from triple import edge,graph,dyad,A
N=15
RIM=[(i,(i+1)%N) for i in range(N)]
BASE=RIM+[(i,N+i) for i in range(N)]
def face(i,r,f,off):
 ends=((i+r)%N+N,i%N+N)
 return tuple((i+j)%N for j in range(r+1))+(ends[0],)+tuple(range(off,off+f-r-3))+(ends[1],)
def get_graph(es):
 g={}
 for a,b in es:
  if a==b:return None
  g.setdefault(a,set()).add(b);g.setdefault(b,set()).add(a)
  if len(g[a])>3 or len(g[b])>3:return None
 return g
def palette(g):
 def rec(a,b,s,j):
  for c in g[b]-s:
   if c<N:
    if c<=a:continue
    d=min(c-a,15-c+a)
    if j==1 and d==1:continue
    if d not in A[j]:return False
   elif j<7 and not rec(a,c,s|{c},j+1):return False
  return True
 return all(rec(a,a,{a},1) for a in range(N))
@lru_cache(None)
def solve(r,f,d,q,h):
 fs=[face(0,r,f,30),face(d,q,h,40)]
 start=set(fs[0])&set(fs[1])
 E=[{frozenset(x) for x in edge(s)} for s in fs]
 if start:
  if len(start)!=2 or frozenset(start) not in E[0]&E[1]:
   return None
  opts=[None]
 else:
  opts=[None]+[(a,b) for a,b in product(edge(fs[0]),edge(fs[1]))]
 survivors=[]
 for e in opts:
  p=list(range(50))
  def rt(a):
   while a!=p[a]:a=p[a]
   return a
  if e:
   a,b=e
   for x,y in zip(a,b[::-1]):
    x,y=rt(x),rt(y);p[max(x,y)]=min(x,y)
  if any(rt(j)!=j for j in range(30)):continue
  zz=[tuple(map(rt,s)) for s in fs]
  if any(len(set(s))!=len(s) for s in zz):continue
  if any({x for x in s if x<15}!={x for x in a if x<15} for s,a in zip(zz,fs)):continue
  if e and len(set(zz[0])&set(zz[1]))!=2:continue
  g=get_graph(RIM+[e for z in zz for e in edge(z)])
  if g is None or not palette(g) or dyad(g):continue
  survivors.append(tuple((a,b) for a,b in product(fs[0],fs[1]) if a!=b and rt(a)==rt(b)))
 if not survivors:return None
 return tuple(sorted(set(x for ss in survivors for x in ss)))
