#!/usr/bin/env python3
"""Find, then independently verify, an integer-profile first-moment obstruction."""
from fractions import Fraction as F
from pathlib import Path
from math import comb
import numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
import json
from edge_pair_moment import K,blocks
from moment_scout import local_features

n=8;m=683;V=256;E=1024;faces=1792;p=F(m,E)
D=[E]+[E*comb(7,t)//2 for t in range(1,8)]+[comb(8,2)*V*comb(6,t) for t in range(7)]
Q,den=local_features(); Q=Q.astype(int)
k=len(D)+Q.shape[1]+2
A=[];lo=[];hi=[]
def add(row,a,b=None):
    A.append(row);lo.append(a);hi.append(a if b is None else b)
def blank():return [F(0)]*k
a=blank();a[0]=1;add(a,m)
a=blank();a[len(D):-2]=[1]*Q.shape[1];add(a,faces)
for feat,i,d in zip(range(5),[0,1,2,n,n+1],[12,*den]):
    a=blank();a[i]=-F(d*faces,D[i]);a[len(D):-2]=list(map(int,Q[feat]));add(a,0)
for w in range(n):
    a=blank();a[:n]=[F(K(n-1,t,w),D[t]) for t in range(n)]
    if w<n-1:
        b=blank();b[n:2*n-1]=[F(2*K(n-2,t,w),D[n+t]) for t in range(n-1)]
        add([x-y for x,y in zip(a,b)],0,np.inf)
        a=[x+(n-w-1)*y for x,y in zip(a,b)]
    if w==0:add(a,m*p)
    else:add(a,0,np.inf)
# Degree-{5,6} hypothesis is not required of actual candidates; here we
# intentionally search for a feasible relaxation with even that condition.
a=blank();a[len(D):-2]=list(map(int,Q[7]));add(a,3420)
a=blank();a[n]=1;add(a,2990)
for feat,pos in [(5,-2),(6,-1)]:
    a=blank();a[len(D):-2]=list(map(int,Q[feat]));a[pos]=-6;add(a,0)
a=blank();a[-2]=1;a[-1]=-1;add(a,1)
a=blank();a[-2]=1;add(a,6,np.inf)
L=[max(0,2*p-1)*d for d in D]+[0]*(k-len(D))
H=[p*d for d in D]+[faces]*(k-len(D))
def verify(y):
    assert len(y)==k
    for l,x,h in zip(L,y,H):assert l<=x<=h
    for a,l,h in zip(A,lo,hi):
        v=sum(x*yj for x,yj in zip(a,y))
        assert l<=v<=h,(l,v,h)
    print('Exact witnesses of feasibility for the relaxation only')
    print('683 edge count; empty and opposite hypotheses',y[-2:])
    print('Nonzero local profile rows',sum(x!=0 for x in y[len(D):-2]))
    print('pair spectral inequalities and every local/counting row checked rationally')
if __name__=='__main__':
    import sys
    if len(sys.argv)>1 and sys.argv[1]=='check':
        verify(json.loads(Path('INTEGER-MOMENT.json').read_text()))
    else:
        res=milp(np.zeros(k),integrality=np.ones(k),bounds=Bounds(list(map(float,L)),list(map(float,H))),
          constraints=LinearConstraint(np.array(A,float),list(map(float,lo)),list(map(float,hi))),
          options={'time_limit':40})
        print('solver status',res.status,flush=True)
        if res.x is not None:
            y=[round(x) for x in res.x]
            verify(y)
            Path('INTEGER-MOMENT.json').write_text(json.dumps(y)+'\n')
