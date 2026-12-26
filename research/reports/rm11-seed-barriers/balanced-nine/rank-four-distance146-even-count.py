"""Solver-free modular exclusions of all odd sector counts at empty root."""
from itertools import product,combinations
from pathlib import Path
from collections import Counter
import json
import numpy as np,runpy
R=runpy.run_path(str(Path(__file__).with_name('rank-four-distance148-odd.py')))
A,Z,H=R['A'],R['Z'],np.array(R['R']['H'],dtype=np.int16)
G=R['symmetries']()
pat=set()
for n in range(1,4):
 for I in combinations(A,n):
    for k in product((2,3,5),repeat=n):
       if sum(k)>6 or all(x%2==0 for x in k):continue
       K=tuple(dict(zip(I,k)).get(a,0) for a in range(16))
       pat.add((min(tuple(K[g[a]] for a in range(16)) for g in G),(0,)*16))

assert len(pat)==6, len(pat)
B=1-2*((np.arange(1<<15)[:,None]>>np.arange(15))&1)
HH=np.array([[1-2*((a&x).bit_count()&1) for x in range(16)] for a in range(16)],dtype=int)
banks={}
for k in (2,3,5):
 S=set();n=0
 for r in range(1,min(4,k-1)+1):
    base=(0,)+tuple(1<<i for i in range(r))
    free=tuple(x for x in range(1<<r) if x not in base)
    for ex in combinations(free,k-len(base)):
        cols=base+ex
        amp=np.full(16,12);amp[list(cols)]=4
        U=np.ones((len(B),16),dtype=int)*amp;U[:,1:]*=B
        U=U[U.sum(1)==0]
        J=U@HH
        J=J[((J%32==0)&(abs(J)<=256)).all(1)]//16
        for x in J:S.add(tuple(sorted(Counter(map(int,abs(x))).items())))
        n+=1
 banks[k]=sorted(S)
 assert n > 0

P={k:[dict(s) for s in v] for k,v in banks.items()}
assert {k:len(v) for k,v in P.items()}=={2:3,3:2,5:5}
def cases():
 for K,J0 in sorted(pat):
    active=tuple(a for a in A if K[a])
    coord=Z+active
    T=np.array(list(product((-1,0,1),repeat=len(coord))),dtype=np.int16)
    u=((T@H[list(coord),:]+1)%3)-1
    w=np.count_nonzero(u,axis=1)
    J=abs(u@H)
    sel=w%2==0
    for a in active:sel&=np.isin(J[:,a],sorted({x for v in P[K[a]] for x in v}))
    J=J[sel];w=w[sel]
    keys=[(a,j) for a in active for j in sorted({x for v in P[K[a]] for x in v})]
    X=np.unique(np.c_[J*J,w,np.ones(len(J),dtype=int),*[(J[:,a]==j) for a,j in keys]],axis=0).T
    h0=16-2*sum(K)
    zeros=[z for z in product((0,4,6,8,10),repeat=6) if sum(z)==h0 and z[0]>=4]
    for ps in product(*(P[K[a]] for a in active)):
      if any(not s.get(J0[a],0) for a,s in zip(active,ps)):continue
      D=dict(zip(active,ps))
      for zs in zeros:
       E=[144-8*K[a] if a in A else 64-4*zs[Z.index(a)] for a in range(16)]
       E=np.array([a-b*b for a,b in zip(E,J0)]+[110,15]+[D[a].get(j,0)-int(J0[a]==j) for a,j in keys])
       Y=X[:,(X<=E[:,None]).all(0)]
       yield K,zs,tuple(tuple(int(t) for t in y) for y in Y.T),tuple(int(t) for t in E),keys


def verify():
    certs=json.loads(Path(__file__).with_name('rank-four-distance146-even-count-certs.json').read_text())
    check=runpy.run_path(str(Path(__file__).with_name('rank-four-distance146-two-deletions.py')))['checked']
    count=Counter()
    moduli=Counter()
    N=0
    for i,(K,zs,X,E,keys) in enumerate(cases()):
        mod,coeff=certs[i]
        assert mod in (144,720)
        check(X,E,(mod,coeff))
        count[tuple(k for k in K if k)]+=1
        moduli[mod]+=1
        N+=1
    assert N==len(certs)==47
    assert count=={(3,):22,(5,):5,(2,3):12,(3,3):8}
    assert moduli=={144:24,720:23}
    print('verified',N,'modular separators',dict(moduli))

if __name__=='__main__':
    verify()
