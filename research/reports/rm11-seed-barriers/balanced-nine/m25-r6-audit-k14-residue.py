"""Check each emitted correction by direct integer matrix multiplication."""
from collections import Counter
from itertools import combinations
from functools import reduce
from operator import xor
from pathlib import Path
from sys import argv
import numpy as np

base, directory=map(Path,argv[1:3])
M,q,K=map(int,argv[3:6])
_,*vals=base.read_text().split()
F=np.array(list(map(int,vals[:64]))*2,dtype=np.int64)
A=np.array(list(map(int,vals[64:]))+[0]*64,dtype=np.int64)
C=np.array([[1-2*((x&y).bit_count()%2) for y in range(128)] for x in range(128)],dtype=np.int64)
assert np.array_equal(F@C,A)
target=sum(1<<i for i in range(7) if (A[1<<i]-A[0])&2)
pal=np.array([6,-2,-10,-18],dtype=np.int64)
halfZeros={(z,h):sum(F[x]==0 and ((x&z).bit_count()%2)!=h for x in range(128)) for z in range(1,128) for h in range(2)}
pairs=list(combinations(range(7),2))
mon=[0,*(1<<i for i in range(7)),*((1<<i)|(1<<j) for i,j in pairs)]
E=np.array([[int((x&m)==m) for m in mon] for x in range(128)],dtype=np.int64)
def audit(batch):
    n=len(batch); V=np.zeros((n,128),dtype=np.int64)
    for i,(z,h,t) in enumerate(batch):
        for x,s in t: V[i,x]=s
    W=A[None,:]-3*(V@C)
    pos=np.isin(W,pal); neg=np.isin(W,-pal)
    assert np.all(pos^neg)
    phase=pos.astype(np.int64)-neg.astype(np.int64)
    spec=phase@C
    bits=neg.astype(np.int64)
    const=bits[:,[0]]
    linear=bits[:,mon[1:8]]^const
    quad=np.stack([bits[:,(1<<i)|(1<<j)]^bits[:,1<<i]^bits[:,1<<j]^bits[:,0] for i,j in pairs],axis=1)
    assert np.array_equal((np.hstack((const,linear,quad))@E.T)%2,bits)
    for i,(z,h,t) in enumerate(batch):
        assert np.array_equal(np.abs(spec[i]),16*(C[z]==1-2*h))
        assert all(not spec[i,x] or spec[i,x]==16*s for x,s in t)
total=0; shapes=Counter()
for path in sorted(directory.glob('residue-*.tsv')):
    r=int(path.stem.split('-')[-1])
    assert 0<=r<M
    lines=path.read_text().splitlines()
    tag,*summary=lines[-1].split()
    assert tag=='terminal' and len(summary)==7 and int(summary[-1])==len(lines)-1
    batch=[]; seen=set()
    for row in lines[:-1]:
        tag,k,z,h,*pts=row.split();z,h=int(z),int(h)
        assert (tag,k)==('pin',str(K)) and 1<=z<128 and h in (0,1)
        t=tuple(tuple(map(int,p.split(':'))) for p in pts)
        assert len(t)==K and t not in seen
        x=[a for a,_ in t]
        assert x==sorted(set(x)) and x[0]>=0 and x[-1]<128
        assert reduce(xor,x)==target and reduce(xor,x[:K//2])%M==r
        seen.add(t)
        assert all(b in (-1,1) and F[a] in (b,0) for a,b in t)
        assert sum(F[a]==0 for a,b in t)==q
        assert halfZeros[z,h]-sum(F[a]!=0 and ((a&z).bit_count()%2)!=h for a,b in t)>=2*K-18+4*q
        shapes[z>=64]+=1
        batch.append((z,h,t))
        if len(batch)==512:
            audit(batch);batch=[]
    if batch:audit(batch)
    total+=len(seen)
    print(f'residue {r}/{M} quota {q} exact direct pins {len(seen)}',flush=True)
print(f'quotient-rank-six full frequency checks {total}; interior {shapes[False]} transverse {shapes[True]}')
