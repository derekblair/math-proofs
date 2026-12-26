"""Independent signed exact control for the positive-mask rank oracle."""
from fractions import Fraction as F
from itertools import product
import random

def solve(a,b):
    v=[list(map(F,x))+[F(y)] for x,y in zip(a,b)]
    k=len(v)
    for i in range(k):
        p=next(j for j in range(i,k) if v[j][i])
        v[i],v[p]=v[p],v[i]
        g=v[i][i]
        v[i]=[x/g for x in v[i]]
        for j in range(k):
            if j==i:continue
            g=v[j][i]
            v[j]=[x-g*y for x,y in zip(v[j],v[i])]
    return [p[-1] for p in v]

def factors(A,I,J):
    rows=[A[i] for i in I]
    pivot=[[A[i][j] for j in J] for i in I]
    # Solve u * pivot = A[g,J].
    up=[solve(list(zip(*pivot)),[a[j] for j in J]) for a in A] if I else [[] for _ in A]
    return up,rows

def elementary(A):
    I=[];J=[]
    while True:
        U,V=factors(A,I,J)
        q=next(((i,j) for i,row in enumerate(A) for j,v in enumerate(row)
                if v!=sum(U[i][k]*V[k][j] for k in range(len(I)))),None)
        if q is None:return U,V
        i,j=q
        assert i not in I and j not in J
        I.append(i);J.append(j)

def checker(N,AB,CD,Fc,Fd,M,la,lb):
    MC,MD=elementary(M)
    H=[[Fc[g][c]*Fd[g][d] for c,d in CD] for g in AB]
    assert CD and AB
    I=[];J=[];tests=0;zeros=0
    def within(S,C,D):
        nonlocal tests,zeros
        tests+=1; U,V=factors(H,I,J)
        row=lambda k,c,d: Fc[I[k]][c]*Fd[I[k]][d]
        literal=sum(M[c][d]*(H[g][j]-sum(U[g][k]*V[k][j] for k in range(len(I))))**2
                    for g in S for j,(c,d) in enumerate(CD) if c in C and d in D)
        first=sum(sum(MC[c][s]*Fc[g][c]**2 for c in C)*sum(MD[s][d]*Fd[g][d]**2 for d in D)
                  for s in range(len(MD)) for g in S)
        mid=sum(U[g][k]*sum(MC[c][s]*Fc[g][c]*Fc[I[k]][c] for c in C)
                       *sum(MD[s][d]*Fd[g][d]*Fd[I[k]][d] for d in D)
                for s in range(len(MD)) for k in range(len(I)) for g in S)
        end=sum(sum(U[g][k]*U[g][l] for g in S)*
                sum(M[c][d]*row(k,c,d)*row(l,c,d) for c,d in CD if c in C and d in D)
                for k in range(len(I)) for l in range(len(I)))
        assert literal==first-2*mid+end and literal>=0
        zeros+=literal==0
        return bool(literal)
    SS=list(AB);CC=list(la);DD=list(lb)
    def reduce(v,f):
        while len(v)>1:
            p=len(v)//2
            v=v[:p] if f(v[:p]) else v[p:]
        return v
    while within(SS,CC,DD):
        q=reduce(SS,lambda q:within(q,CC,DD))
        c=reduce(CC,lambda a:within(q,a,DD))
        d=reduce(DD,lambda a:within(q,c,a))
        assert (c[0],d[0]) in CD
        j=CD.index((c[0],d[0]));i=q[0]
        assert i not in I and j not in J
        I.append(i);J.append(j)
    gt=elementary(H)[1]
    assert len(gt)==len(I)
    return tests,zeros,len(I),len(MD)

r=random.Random(12043); T=[]
for i in range(32):
    n=4+i%2
    AB=list(range(3+i%4))
    # Shared squared carrier is positive exactly off the diagonal.
    M=[[(c-d)**2 for d in range(n)] for c in range(n)]
    Fc=[[r.choice([-2,-1,0,0,1,2]) for _ in range(n)] for _ in AB]
    Fd=[[r.choice([-2,-1,0,0,1,2]) for _ in range(n)] for _ in AB]
    if i%5==0:Fc[0]=[0]*n
    if i%5==1:Fd[-1]=Fd[0][:];Fc[-1]=Fc[0][:]
    CD=[(c,d) for c,d in product(range(n),repeat=2) if M[c][d]]
    T.append(checker(n,AB,CD,Fc,Fd,M,range(n),range(n)))
print(len(T),'fixtures;',sum(t[0] for t in T),'exact masked norms;',
      sum(t[1] for t in T),'zero norms;',sum(t[2] for t in T),'valid pivots;',
      'all carrier ranks',sorted({t[3] for t in T}))
