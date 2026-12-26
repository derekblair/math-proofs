from itertools import product,combinations
from pathlib import Path
from collections import Counter
import numpy as np,runpy
import json
R=runpy.run_path(str(Path(__file__).resolve().parent/'rank-four-distance148-odd.py'))
A,Z,H=R['A'],R['Z'],np.array(R['R']['H'],dtype=np.int16)
G=R['symmetries']()
pat=set()
for p in range(1,16):
 for ph in (-1,1):
    js=tuple(abs(1+ph*(-1)**((a&p).bit_count()&1)) for a in range(16))
    low={a for a in A if js[a]}
    k=len(low);assert k in (4,6)
    for n in range(7-k):
      for I in product(A,repeat=n):
        K=tuple(int(a in low)+I.count(a) for a in range(16))
        if 1 in [K[a] for a in A if not js[a]]:continue
        if max(K)>3:continue
        pat.add(min((tuple(K[g[a]] for a in range(16)),tuple(js[g[a]] for a in range(16))) for g in G))
assert len(pat)==15
P={1:[{2:10,4:6}],2:[{0:6,2:6,4:2,6:2},{0:8,2:4,4:3,8:1},{0:8,2:7,10:1}],
   3:[{0:3,2:9,4:3,6:1},{0:4,2:6,4:6}]}
def verify_profiles():
    for k,ps in P.items():
        ids=(0,1,2)[:k]
        others=[a for a in range(16) if a not in ids]
        S=np.ones((1<<(16-k),16),dtype=np.int16)*4
        signs=(np.arange(len(S))[:,None]>>np.arange(len(others)))&1
        S[:,others]=12-24*signs
        J=S@H
        J=J[((J%32==0)&(abs(J)<=256)).all(1)]//16
        tests={tuple(sorted(Counter(map(int,abs(u))).items())) for u in J}
        assert tests=={tuple(sorted(p.items())) for p in ps}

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
     zeros=[z for z in product((0,4,6,8),repeat=6) if sum(z)==h0 and z[0]>=4]
     for ps in product(*(P[K[a]] for a in active)):
       if any(not s.get(J0[a],0) for a,s in zip(active,ps)):continue
       D=dict(zip(active,ps))
       for zs in zeros:
        E=[144-8*K[a] if a in A else 64-4*zs[Z.index(a)] for a in range(16)]
        E=np.array([a-b*b for a,b in zip(E,J0)]+[108,15]+[D[a].get(j,0)-int(J0[a]==j) for a,j in keys])
        Y=X[:,(X<=E[:,None]).all(0)]
        yield (K,J0,zs),tuple(tuple(int(x) for x in r) for r in Y.T),tuple(int(x) for x in E),keys

def rare_subcases(X,E,j):
    R=[r for r in X if r[j]]
    Y=tuple(r for r in X if not r[j])
    assert all(r[j]==1 for r in R)
    from itertools import combinations_with_replacement
    for rows in combinations_with_replacement(R,E[j]):
        rhs=tuple(e-sum(r[i] for r in rows) for i,e in enumerate(E))
        if min(rhs)<0:continue
        yield Y,rhs

def checked(X,E,c):
    m,y=c
    assert len(y)==len(E)
    dot=lambda x:sum(a*b for a,b in zip(x,y))
    if m:
        assert m>1 and dot(E)%m!=0 and all(dot(r)%m==0 for r in X)
    else:
        assert dot(E)<0 and all(dot(r)>=0 for r in X)

def verify():
    verify_profiles()
    p=Path(__file__).with_name('rank-four-distance146-two-deletions-certs.json')
    D=json.loads(p.read_text())
    totals=Counter()
    for i,(_,X,E,keys) in enumerate(cases()):
        m,y=D[i]
        if m>=0:
            checked(X,E,(m,y));totals['direct']+=1
        else:
            j=-m-1
            assert keys[j-18][1] in (6,8,10) and E[j] in (1,2)
            total=0
            for n,(Y,rhs) in enumerate(rare_subcases(X,E,j)):
                mod,c,limited=y[n]
                Z=[r for r in Y if all(a<=b for a,b in zip(r,rhs))] if limited else Y
                checked(Z,rhs,(mod,c));total+=1
            assert total==len(y)
            totals['refined']+=1;totals['rare rows']+=total
    assert totals['direct']==59 and totals['refined']==3 and len(D)==62
    print(dict(totals))

if __name__=='__main__':
    verify()
