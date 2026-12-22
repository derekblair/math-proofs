#!/usr/bin/env python3
"""Numerical probes of the first edge-moment LP (not an exact certificate)."""
from collections import Counter
from itertools import combinations
from math import comb
import numpy as np
from scipy.optimize import linprog
from check_controls import local_graph
from edge_pair_moment import K

def local_features():
    E,Q=local_graph(3)
    def kind(e,f):
        a,b=e;c,d=f
        i=a^b;j=c^d
        t=((a^c)&~(i|j)).bit_count()
        return (int(i!=j),t)
    categories=[(0,1),(0,2),(1,0),(1,1)]
    pairs=[tuple((e,f) for e,f in combinations(E,2) if kind(e,f)==c)
           for c in categories]
    counts=set()
    for mask in range(1<<len(E)):
        S={e for i,e in enumerate(E) if mask>>i&1}
        if any(q<=S for q in Q):continue
        P=[sum(e in S and f in S for e,f in T) for T in pairs]
        D=Counter(v for e in S for v in e)
        z=sum(not(q&S) for q in Q)
        o=sum(len(q&S)==2 and len({x^y for x,y in q&S})==1 for q in Q)
        c=sum(D[v]==3 for v in D)
        counts.add((len(S),*P,z,o,c))
    return np.array(sorted(counts),float).T,[len(p) for p in pairs]

def solve(n,m):
    Q,den=local_features()
    size=2*n-1+Q.shape[1]
    def row():return np.zeros(size)
    A=[];rhs=[];U=[];ub=[]
    p=m/(n*2**(n-1))
    a=row();a[0]=1;A.append(a);rhs.append(p)
    a=row();a[2*n-1:]=1;A.append(a);rhs.append(1)
    for feature,variable,d in zip(range(5),[0,1,2,n,n+1],[12,*den]):
        a=row();a[variable]=-d;a[2*n-1:]=Q[feature]
        A.append(a);rhs.append(0)
    for w in range(n):
        a=row();a[:n]=[K(n-1,t,w) for t in range(n)]
        if w<n-1:
            b=row();b[n:2*n-1]=[2*K(n-2,t,w) for t in range(n-1)]
            U.append(-(a-b));ub.append(0)
            a+=(n-w-1)*b
        if w==0:A.append(a);rhs.append(m*p)
        else:U.append(-a);ub.append(0)
    # Convex lower bound on the number of 3-stars on both parity sides.
    k,l=divmod(2*m,2**n)
    stars=(2**n-l)*comb(k,3)+l*comb(k+1,3)
    a=row();a[2*n-1:]=-Q[7];U.append(a);ub.append(-stars/(comb(n,3)*2**(n-3)))
    if n==8 and m==683:
        a=row();a[2*n-1:]=-Q[5];U.append(a);ub.append(-6*6/(comb(n,3)*2**(n-3)))
    b=[(max(0,2*p-1),p)]*(2*n-1)+[(0,1)]*Q.shape[1]
    z=linprog(row(),A_eq=np.array(A),b_eq=rhs,A_ub=np.array(U),b_ub=ub,bounds=b,method='highs')
    print('dimension',n,'candidate edges',m,'Q3 features',Q.shape[1],'HiGHS status',z.status,flush=True)
    if z.x is not None:
        print('  min PSD slack',float(np.min(ub-np.array(U)@z.x)),'max equality residual',float(np.max(np.abs(np.array(A)@z.x-rhs))),flush=True)
        if n==8:
            print('  candidate moments',list(z.x[:2*n-1]),flush=True)
            print('  Q3 weights',[(tuple(int(i) for i in Q[:,j]),float(v)) for j,v in enumerate(z.x[2*n-1:]) if v>1e-8],flush=True)
            np.save('moment_q8_float.npy',z.x)
if __name__=='__main__':
    for n,m in [(4,24),(4,25),(5,56),(5,57),(6,132),(6,133),(7,304),(7,305),(8,682),(8,683),(8,684)]:solve(n,m)
