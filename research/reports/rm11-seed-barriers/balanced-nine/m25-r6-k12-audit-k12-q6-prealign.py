"""Direct character/ANF audit of every full-palette row before sign alignment."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from sys import argv
import numpy as np

base,atlas,source,ledger=map(Path,argv[1:])
C=np.array([[1-2*((x&y).bit_count()%2) for y in range(128)] for x in range(128)],dtype=np.int64)
_,*d=base.read_text().split()
F=np.array(list(map(int,d[:64]))*2,dtype=np.int64)
A=np.array(list(map(int,d[64:]))+[0]*64,dtype=np.int64)
assert np.array_equal(F@C,A)
palette=np.array([6,-2,-10,-18],dtype=np.int64)
pairs=list(combinations(range(7),2))
mon=[0,*(1<<i for i in range(7)),*((1<<i)|(1<<j) for i,j in pairs)]
E=np.array([[int((x&m)==m) for m in mon] for x in range(128)],dtype=np.int64)
fixed={}
for l in atlas.read_text().splitlines():
    a=list(map(int,l.split()));fixed[a[0]]=list(zip(a[1:-1:2],a[2:-1:2]))
need={int(i):int(n) for i,n in (l.split() for l in ledger.read_text().splitlines())}
rows=[];hist=Counter();done=Counter()
def test(batch):
    X=np.zeros((len(batch),128),dtype=np.int64)
    for j,(i,z,h,t) in enumerate(batch):
        for x,s in t:X[j,x]=s
    D=A[None,:]-3*(X@C)
    pos=np.isin(D,palette);neg=np.isin(D,-palette)
    assert np.all(pos^neg)
    sig=pos.astype(np.int64)-neg.astype(np.int64)
    W=sig@C
    Q=neg.astype(np.int64); b=Q[:,[0]];L=Q[:,mon[1:8]]^b
    Z=np.stack([Q[:,(1<<i)|(1<<j)]^Q[:,1<<i]^Q[:,1<<j]^Q[:,0] for i,j in pairs],axis=1)
    assert np.array_equal((np.hstack((b,L,Z))@E.T)%2,Q)
    for j,(i,z,h,t) in enumerate(batch):
        w=W[j];x=X[j]
        assert np.array_equal(np.abs(w),16*(C[z]==1-2*h))
        assert int(np.sum((w==0)&(F==0))-np.sum((w==0)&(F!=0)&(x!=0)))>=30
        wrong=[k for k,s in t if w[k] not in (0,16*s)]
        assert wrong
        hist['fixed zero' if any(not F[k] for k in wrong) else 'only nonzero-base']+=1
        done[i]+=1

for l in source.read_text().splitlines():
    a=l.split()
    if a[0]=='pin':assert False,'unexpected fully aligned local pin'
    if a[0]!='prealign':continue
    i,z,h=map(int,a[1:4]);assert i in need
    t=tuple(tuple(map(int,p.split(':'))) for p in a[4:])
    assert len(t)==len(dict(t))==12
    assert list((x,s) for x,s in t if not F[x])==fixed[i]
    assert all(0<=x<128 and (F[x]==0 or F[x]==s) and s in (-1,1) for x,s in t)
    rows.append((i,z,h,t))
    if len(rows)==256:test(rows);rows=[]
if rows:test(rows)
assert dict(done)==need
print(f'{len(need)} atlas cases with palette survivors; audited {sum(done.values())} pre-alignment rows; sign rejection reasons {sorted(hist.items())}')
