from itertools import combinations_with_replacement
from pathlib import Path
K=(5,6,7,9,10,11,12,13,14)
types=[]
for ln in (''.join(q.read_text() for q in sorted(Path('.').glob('INPUT-*.log')))).splitlines():
    if ' centered ' in ln:
        k=int(ln.split()[0]); continue
    row=list(map(int,ln.split(':')[0].split()))
    assert len(row)==k and all(x in K for x in row)
    types.append((k,tuple(row.count(x) for x in K)))
assert len(set(types)) == len(types)
nt=len(types)
pairs=tuple(combinations_with_replacement(K,2))
ix={p:nt+i for i,p in enumerate(pairs)}
D0=nt+len(pairs); N=D0+len(K)
def v(): return [0]*N
w=[int(j<nt or j>=D0) for j in range(N)]
curv=[0]*N
dirty=[0]*N
for j,(k,_) in enumerate(types): curv[j]=6-k
for i,k in enumerate(K): curv[D0+i]=6-k; dirty[D0+i]=1
E=[curv,dirty]
PAIR_ROWS=[]
for ja,a0 in enumerate(K):
    for jb,b0 in enumerate(K):
        z=v()
        for j,(k,row) in enumerate(types):
            if k==a0:z[j]=-row[jb]
        z[ix[(min(a0,b0),max(a0,b0))]]=1
        PAIR_ROWS.append(z)
CLEAN_CAP=[]
for j,k in enumerate(K):
    z=v()
    for i,(_,row) in enumerate(types):z[i]=row[j]
    for b0 in K:z[ix[(min(k,b0),max(k,b0))]]=-1
    CLEAN_CAP.append(z)
def cases():
    for b,a in pairs:
        for d in range(3,34):
            U=[]; B=[]
            for i,k in enumerate(K):
                lo=int(k in (a,b)) if a!=b else (2 if k==a else 0)
                hi=1 if a!=b and k==a else None
                if k>a or (a>b and b<k<a) or d>k+a+b-9: hi=0
                if hi is not None and lo>hi: break
                if lo:
                    z=v(); z[D0+i]=-1; U.append(z);B.append(-lo)
                if hi is not None:
                    z=v();z[D0+i]=1;U.append(z);B.append(hi)
            else:
                U.extend(PAIR_ROWS);B.extend([0]*len(PAIR_ROWS))
                for j,k in enumerate(K):
                    z=list(CLEAN_CAP[j])
                    z[D0+j]=-max(0,min(k-2,k+a+b-9-d))
                    U.append(z);B.append(0)
                for cut in (6,7,9,10,11,12,13,14):
                    low=max(k for k in K if k<cut)
                    z=v()
                    for i,k in enumerate(K):
                        z[D0+i]=int(d>k+2*low-9)+int(d>k+max(K)+low-9) if k<cut else -k
                    for i,k in enumerate(K):
                        if k>=cut:z=[p+q for p,q in zip(z,CLEAN_CAP[i])]
                    U.append(z);B.append(0)
                yield (a,b,d),U,B,E,[6,d]
