from pathlib import Path
from score import setup
from orderkey import ring,visible,cyc
W=tuple(tuple(map(int,g)) for g in Path('breaks.txt').read_text().splitlines())
G=W[10]
M={0,1,2,9,12,13,14}
C={i for i in range(15)}-M
R=ring(G);S={i:(R[i],G[i]) for i in C};P={y for a,r in S.values() for y in (a,(a+r)%15)}
O=tuple(v for v in R if v in P);T,_,ok=setup(G,M)
assert ok
def norm(T,fn=lambda i:i):
 S=set()
 for I,W in T:
  Q=tuple(map(fn,I));p=sorted(range(len(Q)),key=lambda i:Q[i])
  S.add((tuple(Q[i] for i in p),frozenset(tuple(w[i] for i in p) for w in W)))
 return S
A=B=D=0
surv={}
for k,V in enumerate(W):
 Q=ring(V);Z={(a,r):i for i,(a,r) in enumerate(zip(Q,V))}
 for j in range(15):
  for d in (1,-1):
   f=lambda a:(j+d*a)%15
   X={i:(f(a if d==1 else a+r),r) for i,(a,r) in S.items()}
   if not all(z in Z for z in X.values()):continue
   A+=1
   if cyc(tuple(y for y in Q if y in set(map(f,O))))!=cyc(tuple(map(f,O))):continue
   B+=1
   I={i:Z[v] for i,v in X.items()};N=frozenset(range(15))-set(I.values())
   U,n,ok=setup(V,N)
   if not ok:
    print('local-only fresh rejection',k,sorted(N),flush=True);continue
   # Every source tuple needs an exactly equal target allowed-row
   # table (extra target tables, if present, are harmless).
   if not norm(T,I.__getitem__)<=norm(U):continue
   D+=1
   surv.setdefault((k,tuple(sorted(N))),[]).append((j,d,tuple(sorted(I.items()))))
print('projection/raw placements',A,'visible-order matches',B,'typed table inheritance',D,flush=True)
for (k,mask),maps in sorted(surv.items()):
 print(k,''.join(map(str,W[k])),mask,len(maps),maps,flush=True)
assert A==B==D==10 and len(surv)==10
assert len({k for k,_ in surv})==8
