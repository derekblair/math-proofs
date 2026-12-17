# [HP] SAT: is there a 5-fiber R2 configuration in F3^m with |C|+sum|A_i| >= T ?  (m=4, T=65 would give a 520-cap in F3^8)
import sys, itertools, time
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver
m=int(sys.argv[1]); T=int(sys.argv[2])
pts=list(itertools.product(range(3),repeat=m)); idx={p:i for i,p in enumerate(pts)}; N=len(pts)
pool=IDPool(); X=lambda f,x: pool.id((f,x)); cl=[]
third=lambda a,b: idx[tuple((-pts[a][k]-pts[b][k])%3 for k in range(m))]
for f in range(5):
    for a in range(N):
        for b in range(a+1,N):
            c=third(a,b)
            if c>b: cl.append([-X(f,a),-X(f,b),-X(f,c)])
for x in range(N):
    for i in range(1,5): cl.append([-X(0,x),-X(i,x)])
    for i,j,k in itertools.combinations(range(1,5),3): cl.append([-X(i,x),-X(j,x),-X(k,x)])
for a in range(N):
    for b in range(N):
        if a==b: continue
        c=third(a,b)
        for i in range(1,5):
            if a<b: cl.append([-X(0,c),-X(i,a),-X(i,b)])
        for i,j,k in itertools.combinations(range(1,5),3):
            for (p,q,r) in itertools.permutations((i,j,k)):
                if a<b: cl.append([-X(p,a),-X(q,b),-X(r,c)])
cl+=CardEnc.atleast([X(f,x) for f in range(5) for x in range(N)],bound=T,vpool=pool,encoding=EncType.totalizer).clauses
cl.append([X(f,0) for f in range(5)])  # translation symmetry: WLOG point 0 used
t=time.time()
with Solver(name='cadical195',bootstrap_with=cl) as s:
    r=s.solve(); print(f'm={m} T={T} clauses={len(cl)} sat={r} {time.time()-t:.0f}s',flush=True)
