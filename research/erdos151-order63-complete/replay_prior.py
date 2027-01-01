import itertools,random,time
from pathlib import Path
ns={'__name__':'credited_search'}
source=Path('prior_locally.py').read_text()
assert source.count('import networkx as nx')==1
source=source.replace('import networkx as nx\n','').replace('from networkx.algorithms import isomorphism as iso\n','')
exec(compile(source,'prior_locally.py','exec'),ns)
W=[{(i+1)%8,(i-1)%8,(i+4)%8}for i in range(8)]
L=[{i,(i+1)%7,(i+3)%7}for i in range(7)]
F=[(p,j) for j,l in enumerate(L) for p in sorted(l)]
fano=[{j for j,(q,m) in enumerate(F) if p not in L[m] and q not in L[l]}for p,l in F]
sq={i*i%17 for i in range(1,17)}
paley=[{j for j in range(17)if (j-i)%17 in sq}for i in range(17)]
ref={17:paley,21:fano}
def isom(A,B):
 n=len(A)
 def rec(P,U,V):
  if not U:return P
  opts=[]
  for u in U:
   valid=[v for v in V if all((q in A[u])==(p in B[v])for q,p in P.items())]
   if not valid:return None
   opts.append((len(valid),u,valid))
  _,u,valid=min(opts)
  for v in valid:
   q=rec({**P,u:v},U-{u},V-{v})
   if q is not None:return q
  return None
 return rec({},set(range(n)),set(range(n)))
class Replay(ns['Search']):
 def __init__(self,N):
  self.Xadj=W;self.k=8;self.nmax=N
  self.auts=[P for P in itertools.permutations(range(8))if all(
   (j in W[i])==(P[j] in W[P[i]])for i,j in itertools.combinations(range(8),2))]
  self.found={};self.nodes=0;self.verbose=False;self.t0=time.time();self.maxn=0;self.refused=0
 def record(self,A):
  n=len(A)
  assert n in ref, n
  for u,N in enumerate(A):
   assert len(N)==8
   assert isom([ {k for k,w in enumerate(sorted(N)) if w in A[v]} for v in sorted(N)],W) is not None
  assert isom(A,ref[n]) is not None
  self.found[n]=1+self.found.get(n,0)
def color(A):
 E=[(i,j) for i in range(len(A)) for j in sorted(A[i]) if i<j]
 ids={p:i for i,p in enumerate(E)}
 T=[(ids[i,j],ids[i,k],ids[j,k]) for i,j in E for k in sorted(A[i]&A[j]) if k>j]
 rng=random.Random(53)
 for _ in range(100):
  C=[rng.randrange(2) for _ in E]
  for _ in range(20000):
   bad=[t for t in T if all(C[j]==C[t[0]] for j in t)]
   if not bad:
    assert all(len({C[j]for j in t})==2 for t in T)
    return len(T),''.join(str(x)for x in C)
   C[rng.choice(rng.choice(bad))]^=1
 raise RuntimeError("Didn't find a control coloring within fixed budget")
for n,A in ref.items():
 print('literal control',n,*color(A),flush=True)
S=Replay(63)
S.run()
print('matched terminal labeled graphs', sorted(S.found.items()),'search nodes',S.nodes,'max size',S.maxn,'cap refusals',S.refused)
assert set(S.found)==set(ref)
