"""Exact residue-path reconstruction, using a 2×4×2 rank-14 base identity."""
from itertools import product
from fractions import Fraction as F
from random import Random

# Strassen's seven summands: input forms and their coefficient in every output cell.
u=[{(0,0):1,(1,1):1},{(1,0):1,(1,1):1},{(0,0):1},{(1,1):1},
   {(0,0):1,(0,1):1},{(1,0):1,(0,0):-1},{(0,1):1,(1,1):-1}]
v=[{(0,0):1,(1,1):1},{(0,0):1},{(0,1):1,(1,1):-1},
   {(1,0):1,(0,0):-1},{(1,1):1},{(0,0):1,(0,1):1},{(1,0):1,(1,1):1}]
w=[{(0,0):1,(1,1):1},{(1,0):1,(1,1):-1},{(0,1):1,(1,1):1},
   {(0,0):1,(1,0):1},{(0,0):-1,(0,1):1},{(1,1):1},{(0,0):1}]
U=[];V=[];W=[]
for z in range(2):
    for a,b,c in zip(u,v,w):
        U.append({(i,k+2*z):x for (i,k),x in a.items()})
        V.append({(k+2*z,j):x for (k,j),x in b.items()})
        W.append(c)
BASE=2,4,2

def zap(a,b): return [[0]*b for _ in range(a)]
def dense_leaf(A,B,k):
    if k==0:return [[A[0][0]*B[0][0]]]
    x,y,z=(d**(k-1) for d in BASE)
    C=zap(2*x,2*z)
    for left,right,out in zip(U,V,W):
        A1=zap(x,y);B1=zap(y,z)
        for (i,j),f in left.items():
            for a,b in product(range(x),range(y)):
                A1[a][b]+=f*A[i*x+a][j*y+b]
        for (i,j),f in right.items():
            for a,b in product(range(y),range(z)):
                B1[a][b]+=f*B[i*y+a][j*z+b]
        C1=dense_leaf(A1,B1,k-1)
        for (i,j),f in out.items():
            for a,b in product(range(x),range(z)):C[i*x+a][j*z+b]+=f*C1[a][b]
    return C

def locate(i,j,k,path,rad1,rad2,tables):
    coeff=1
    for z,c in enumerate(path):
        p=k-1-z
        a,i=divmod(i,rad1**p);b,j=divmod(j,rad2**p)
        coeff*=tables[c].get((a,b),0)
        if not coeff:return 0,0,0
    return i,j,coeff

def masked(A,B,Q,k,S):
    assert S>=len(A)+len(B)+len(Q)
    h=max(BASE[i]*BASE[j] for i,j in [(0,1),(1,2),(0,2)])
    k2=k
    while h**k2>S:k2-=1
    visits=0;p=k-k2
    a,b,c=(d**k2 for d in BASE)
    C={p:0 for p in Q}
    for path in product(range(len(U)),repeat=p):
        X=zap(a,b);Y=zap(b,c);visits+=1
        for (i,j),x in A.items():
            r,s,t=locate(i,j,k,path,2,4,U)
            X[r][s]+=t*x
        for (i,j),y in B.items():
            r,s,t=locate(i,j,k,path,4,2,V)
            Y[r][s]+=t*y
        if not any(map(any,X)) or not any(map(any,Y)):continue
        Z=dense_leaf(X,Y,k2)
        for i,j in Q:
            r,s,t=locate(i,j,k,path,2,2,W)
            C[i,j]+=t*Z[r][s]
    assert visits==len(U)**p
    return C,p

def control(A,B,Q,k,S):
    ref={(i,j):sum(X*B.get((t,j),0) for (r,t),X in A.items() if r==i) for i,j in Q}
    got,p=masked(A,B,Q,k,S)
    assert got==ref
    return p

if __name__=='__main__':
    rng=Random(4321);levels={}
    for k in (1,2,3,4):
        for n in range(32):
            x,y,z=(d**k for d in BASE)
            A={ (rng.randrange(x),rng.randrange(y)):F(rng.randrange(-5,6),rng.randrange(1,10)) for _ in range(11)}
            B={ (rng.randrange(y),rng.randrange(z)):F(rng.randrange(-5,6),rng.randrange(1,10)) for _ in range(13)}
            Q={(rng.randrange(x),rng.randrange(z)) for _ in range(8)}
            if k==4 and n%2==0:
                # Force nontrivial long-middle matches across frontier paths.
                i=rng.randrange(x);j=rng.randrange(z);t=rng.randrange(y)
                A[i,t]=F(5,7);B[t,j]=F(-6,11);Q.add((i,j))
            p=control(A,B,Q,k,len(A)+len(B)+len(Q))
            levels[p]=levels.get(p,0)+1
    assert max(levels)>=3
    print('128 signed rational rectangular controls; frontier-depth histogram',levels)
