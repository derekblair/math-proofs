"""Compare the fixed-triple index with literal enumeration on held-out pools."""
from itertools import combinations
from pathlib import Path
from subprocess import run
from sys import argv
import numpy as np

base,table,atlas,exe,ids=map(Path,argv[1:6])
size=int(argv[6]);C=np.array([[1-2*((x&y).bit_count()%2) for y in range(128)] for x in range(128)],dtype=np.int64)
_,*d=base.read_text().split()
F=np.array(list(map(int,d[:64]))*2,dtype=np.int64)
A=np.array(list(map(int,d[64:]))+[0]*64,dtype=np.int64)
assert np.array_equal(F@C,A)
palette=np.array([6,-2,-10,-18],dtype=np.int64)
fixed={}
for l in atlas.read_text().splitlines():
    a=list(map(int,l.split()));i=a[0]
    fixed[i]=list(zip(a[1:-1:2],a[2:-1:2]))
jobs=[int(x) for x in ids.read_text().splitlines()]
sub=run([str(exe.resolve()),str(base),str(table),str(atlas),str(ids),str(size)],check=True,capture_output=True,text=True)
actual={};term={}
for l in sub.stdout.splitlines():
    t=l.split()
    if t[0]=='case':i=int(t[1]);actual[i]=set()
    elif t[0]=='pin':actual[i].add((int(t[2]),int(t[3]),tuple(tuple(map(int,s.split(':'))) for s in t[4:])))
    elif t[0]=='static-terminal':term[int(t[1])]=int(t[4])
points=list(np.flatnonzero(F))[:size]
tickets=list(combinations(points,6))
nall=0; passed=0
for i in jobs:
    expected=set()
    assert len(fixed[i])==6 and all(F[x]==0 and s in (-1,1) for x,s in fixed[i])
    b=0
    for j in range(0,len(tickets),128):
        P=tickets[j:j+128]
        X=np.zeros((len(P),128),dtype=np.int64)
        for a,p in enumerate(P):
            X[a,list(p)]=F[list(p)]
            for x,s in fixed[i]:X[a,x]=s
        D=A[None,:]-3*(X@C)
        pos=np.isin(D,palette);neg=np.isin(D,-palette)
        for a in np.flatnonzero(np.all(pos^neg,axis=1)):
            W=(pos[a].astype(np.int64)-neg[a].astype(np.int64)) @ C
            if not np.all((W==0)|(np.abs(W)==16)):continue
            idx=np.where(np.all(np.abs(W)[None,:]==16*(C==1-2*int(W[0]==0)),axis=1))[0]
            if len(idx)!=1 or idx[0]==0:continue
            z,h=int(idx[0]),int(W[0]==0)
            x=X[a]
            cap=int(np.sum((W==0)&(F==0))-np.sum((W==0)&(F!=0)&(x!=0)))
            if cap<30:continue
            b+=1
            if not np.all((x==0)|(W==0)|(W==16*x)):continue
            expected.add((z,h,tuple((int(j),int(x[j])) for j in np.flatnonzero(x))))
    assert actual[i]==expected and term[i]==b,(i,len(actual[i]),len(expected),term[i],b)
    nall+=len(tickets);passed+=b
    print(f'case {i} literal support choices {len(tickets)}; capacity-passing spectra {b}; pins {len(expected)}')
print(f'{len(jobs)} controls; {nall} literal choices; {passed} capacity-passing spectra')
