"""Independent small checks for five homogeneous envelopes and unary routes."""
from collections import defaultdict
from itertools import product
from heapq import heapify,heappop,heappush

def mul(A,B):
    d=len(A)
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(d)) for j in range(d)) for i in range(d))
def direct(A,B,C,word,s,t):
    d=len(A);D=tuple(tuple(int(i==j) for j in range(d)) for i in range(d))
    for x in word:
        M=tuple(tuple(A[i][j]+x*B[i][j]+x*x*C[i][j] for j in range(d)) for i in range(d))
        D=mul(D,M)
    return D[s][t]
def zero(d):return [[0]*d for _ in range(d)]
def matrix(d,*E):
    A=[[int(i==j) for j in range(d)] for i in range(d)]
    for i,j,v in E:A[i][j]=v
    return A

def families():
    yield ((matrix(1),zero(1),zero(1),0,0),lambda w:1)
    A=matrix(2,(0,1,1));B=zero(2);B[0][1]=1
    yield ((A,B,zero(2),0,1),lambda w:len(w)+sum(w))
    A=matrix(3,(0,1,1),(1,2,2),(0,2,1));B=zero(3);B[0][1]=1;B[1][2]=2;B[0][2]=2;C=zero(3);C[0][2]=1
    yield ((A,B,C,0,2),lambda w:(len(w)+sum(w))**2)
    A=matrix(3,(0,1,1),(1,2,1),(0,2,1));B=zero(3);B[0][2]=B[1][2]=1;C=zero(3);C[0][2]=1
    yield ((A,B,C,0,2),lambda w:sum(x*x+i*x+i for i,x in enumerate(w,1)))

def slope_only_exact(n):
    best=None
    for k in range(1,n//2+1):
        if best is not None and k*(k+3)//2>=best:break
        H=[(i+3,i,1) for i in range(1,k+1)];heapify(H)
        c=k*(k+3)//2
        for _ in range(n-2*k):
            inc,i,v=heappop(H);c+=inc;heappush(H,(inc+2,i,v+1))
        best=c if best is None else min(best,c)
    return best

def unary_replay():
    # A unit directed cycle of each length 2, 3 and 1; optional advances along a fixed chain.
    A=zero(6)
    for i,j in ((0,1),(1,0),(2,3),(3,4),(4,2),(5,5),(0,2),(2,5)):A[i][j]=1
    V=tuple(tuple(int(i==j) for j in range(6)) for i in range(6))
    out=[]
    for s in range(96):
        out.append(V[0][5])
        assert out[-1]==sum(1 for a in range(s//2+1) for b in range(s//3+1) if 2*a+3*b+2<=s)
        V=mul(V,A)
    for r in range(6):
        F=out[12+r::6]
        assert all(F[i+3]-3*F[i+2]+3*F[i+1]-F[i]==0 for i in range(len(F)-3))
        assert F[0]>0 and F[1]-F[0]>=0 and F[2]-2*F[1]+F[0]>=0
    return len(out)

if __name__=='__main__':
    N=0
    for f,g in families():
        for k in range(1,7):
            for w in product(range(1,5),repeat=k):
                assert direct(*f[:3],w,*f[3:])==g(w);N+=1
    A=matrix(5,(0,1,1),(1,3,2),(0,3,1),(0,2,1),(2,4,1))
    C=zero(5);C[2][4]=1
    # Two disjoint branches with a common unit-loop root: K² and K+sum x².
    # Routing from the root into a nonfinal row of the sum branch would
    # add a spurious rank multiplier; instead use simple additive entry root→4.
    A[0][2]=A[2][4]=0;A[0][4]=1;C[2][4]=0;C[0][4]=1
    for k in range(1,6):
        for w in product(range(1,5),repeat=k):
            f=direct(A,zero(5),C,w,0,3)+direct(A,zero(5),C,w,0,4)
            assert f==k*k+k+sum(x*x for x in w);N+=1
    assert slope_only_exact(600)==16709
    print(N,'exact homogeneous transfer checks over five envelope types;',
          unary_replay(),'unary residue sequence samples; slope optimum n=600 verified')
