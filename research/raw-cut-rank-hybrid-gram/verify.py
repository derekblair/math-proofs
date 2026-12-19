from fractions import Fraction
from random import Random
from itertools import product

def trans(A):return list(map(list,zip(*A)))
def mm(A,B,p):return [[sum(x*y for x,y in zip(a,b))%p for b in trans(B)] for a in A]
def rankids(A,p=None):
    a=[list(map(Fraction,r)) if p is None else [x%p for x in r] for r in A]
    n=len(a); o=list(range(n)); k=0
    for j in range(len(a[0]) if n else 0):
        i=next((i for i in range(k,n) if a[i][j]),None)
        if i is None:continue
        a[i],a[k]=a[k],a[i];o[i],o[k]=o[k],o[i]
        q=1/a[k][j] if p is None else pow(a[k][j],-1,p)
        for i in range(k+1,n):
            v=a[i][j]*q;a[i]=[u-v*w for u,w in zip(a[i],a[k])]
            if p is not None:a[i]=[x%p for x in a[i]]
        k+=1
        if k==n:break
    return o[:k]

def inv(A,p):
    n=len(A);T=[[x%p for x in row]+[int(i==j) for j in range(n)] for i,row in enumerate(A)]
    for j in range(n):
        i=next(i for i in range(j,n) if T[i][j]); T[i],T[j]=T[j],T[i]
        q=pow(T[j][j],-1,p);T[j]=[q*x%p for x in T[j]]
        for i in range(n):
            if i!=j:
                c=T[i][j];T[i]=[(x-c*y)%p for x,y in zip(T[i],T[j])]
    return [row[n:] for row in T]

def square_gram(A,cap):
    d=len(A);G=[[0]*d for _ in A]
    heavy=[]
    for col in trans(A):
        P=[i for i,x in enumerate(col) if x]
        if len(P)>cap:heavy.append(col)
        else:
            for i,j in product(P,repeat=2):G[i][j]+=col[i]*col[j]
    for start in range(0,len(heavy),d):
        tile=heavy[start:start+d]
        for i,j in product(range(d),repeat=2):G[i][j]+=sum(c[i]*c[j] for c in tile)
    return G,len(heavy)

PS=[2,3,5,7,11,13,17,19,23,29,31]
rng=Random(283899)
maxheavy=maxlight=0
for test in range(270):
    n,h=rng.randrange(1,18),rng.randrange(1,21)
    A=[[int(rng.randrange(n)<j%n) for j in range(h)] for i in range(n)]
    t=rng.randrange(1,n+1)
    G,k=square_gram(A,t)
    maxheavy+=bool(k);maxlight+=k<h
    assert G==[[sum(x*y for x,y in zip(a,b)) for b in A] for a in A]
assert maxheavy and maxlight
print("PASS 270 heavy-light exact Gram controls")

def fpair(A,U,p,J):
    d=len(U)
    if d==0:return ([[] for _ in A],[])
    if len(set(J))!=d or any(not 0<=i<len(A[0]) for i in J):return None
    P=[[x[j] for j in J] for x in U]
    if len(rankids(P,p))<d:return None
    return mm([[x[j] for j in J] for x in A],inv(P,p),p),U

acc=rej=drop=0
for test in range(220):
    n,h=rng.randrange(1,15),rng.randrange(1,15)
    p=rng.choice(PS)
    A=[[rng.randrange(2) for j in range(h)] for i in range(n)]
    U=[A[j] for j in rankids(A)]
    if not U:continue
    J=rankids(trans(U),p)
    d=len(U)
    random_proposal=rng.sample(range(h),d)
    assert fpair(A,U,p,[h]*d) is None
    guess=fpair(A,U,p,random_proposal)
    if guess is None:rej+=1
    else:assert mm(*guess,p)==A
    good=fpair(A,U,p,J)
    if good is None:
        assert len(J)<d;drop+=1
    else:
        assert len(J)==d and mm(*good,p)==A;acc+=1
assert acc and rej
print("PASS 220 rational-basis pivot layouts and failed-mapped-minor adversaries")

U=[[1,1,0],[1,0,1]]
G,_=square_gram(U,1)
assert len(rankids(G,3))==1
assert mm(*fpair(U,U,3,[1,2]),3)==U
print("PASS Gram-isotropic prime accepted via valid pivot minor")
B=[[1,1,0],[0,1,1],[1,0,1]]
assert len(rankids(B))==3 and fpair(B,B,2,[0,1,2]) is None
assert mm(*fpair(B,B,3,[0,1,2]),3)==B
print("PASS actual rank-dropping prime rejected without rational denominator")
