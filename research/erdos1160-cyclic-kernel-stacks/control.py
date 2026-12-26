"""Exact orders of invariant H^2 of small elementary quotient/cyclic kernel pairs."""
from itertools import product
from collections import Counter

def orbits(n,d,action):
    labels={}
    reps=[]
    for p in product(range(1,n),repeat=d):
        if p in labels: continue
        i=len(reps)
        reps.append(p)
        while p not in labels:
            labels[p]=i
            p=tuple(action(x) for x in p)
    return labels,reps

def ker_order(A,m):
    # Diagonalize over the residue ring using a pivot of least 2-adic valuation.
    # Unit row/column operations preserve kernel size.
    W=[[a%m for a in row] for row in A]
    nr,nc=len(W),len(W[0])
    ans=1
    for k in range(min(nr,nc)):
        cand=min(((W[i][j]&-W[i][j],i,j)
                  for i in range(k,nr) for j in range(k,nc) if W[i][j]),
                 default=None)
        if cand is None:
            return ans*m**(nc-k)
        div,i,j=cand
        W[k],W[i]=W[i],W[k]
        if j!=k:
            for row in W:
                row[k],row[j]=row[j],row[k]
        u=pow(W[k][k]//div,-1,m)
        W[k]=[a*u%m for a in W[k]]
        assert W[k][k]==div
        for i in range(k+1,nr):
            assert W[i][k]%div==0
            f=W[i][k]//div
            if f:
                W[i][k:]=[(b-f*a)%m for a,b in zip(W[k][k:],W[i][k:])]
            assert W[i][k]==0
        # Clear the pivot row by column operations. Every affected entry
        # below the pivot row is unchanged because its pivot column is zero.
        assert all(a%div==0 for a in W[k][k:])
        ans*=div
    return ans*m**max(0,nc-nr)


def h2_size(s,t,m,u):
    n=2**(s+2*t)
    def rotate(v):
        if not t:return v
        x,y=(v>>s)&1,(v>>(s+1))&1
        return (v&((1<<s)-1)) | (y<<s)|((x^y)<<(s+1))
    def mult(v):
        a=1
        for i in range(s):
            if v>>i&1:a=a*u[i]%m
        return a
    P={d:orbits(n,d,rotate) for d in (1,2,3)}
    def differential(d,formula):
        I,A=P[d]
        _,B=P[d+1]
        M=[]
        for p in B:
            r=[0]*len(A)
            for q,c in formula(*p):
                if q in I:r[I[q]]+=c
            M.append(r)
        return M
    delta1=differential(1,lambda x,y:[((y,),mult(x)),((x^y,),-1),((x,),1)])
    delta2=differential(2,lambda x,y,z:[((y,z),mult(x)),((x^y,z),-1),((x,y^z),1),((x,y),-1)])
    Z=ker_order(delta2,m)
    B=m**len(P[1][1])//ker_order(delta1,m)
    assert Z%B==0
    return Z//B

result=Counter()
for s,t in [(1,0),(2,0),(1,1)]:
    m0=s*(s+1)//2+t*t
    for r in range(1,7):
        m=2**r
        A=[u for u in range(1,m,2) if u*u%m==1]
        for u in product(A,repeat=s):
            h=h2_size(s,t,m,u)
            assert h<=2**m0
            result[s,t,h]+=1
print("CYCLIC-KERNEL-INVARIANT-BAR-H2", sorted(result.items()))
