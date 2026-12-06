from collections import defaultdict
from fractions import Fraction
from random import Random

def pivot_rows(G):
    if not G:return []
    A=[[Fraction(z) for z in row] for row in G]
    ids=list(range(len(A)));d=0
    for j in range(len(A[0])):
        k=next((i for i in range(d,len(A)) if A[i][j]),None)
        if k is None:continue
        A[d],A[k]=A[k],A[d];ids[d],ids[k]=ids[k],ids[d]
        for i in range(d+1,len(A)):
            if A[i][j]:
                q=A[i][j]/A[d][j]
                A[i]=[u-q*v for u,v in zip(A[i],A[d])]
        d+=1
        if d==len(A):break
    return ids[:d]

def basis(rows):
    charges=[];checked=0
    def rec(lo,hi):
        nonlocal checked
        if hi-lo==1:
            return ([lo],[[len(rows[lo])]]) if rows[lo] else ([],[])
        m=(lo+hi)//2
        L,X=rec(lo,m);R,Y=rec(m,hi)
        l,r=len(L),len(R)
        U=defaultdict(list);V=defaultdict(list)
        for i,a in enumerate(L):
            for j in rows[a]:U[j].append(i)
        for i,a in enumerate(R):
            for j in rows[a]:V[j].append(i)
        C=[[0]*r for _ in L]
        W=0
        for j,H in U.items():
            K=V.get(j,[])
            W+=len(H)*len(K)
            for i in H:
                for k in K:C[i][k]+=1
        G=[X[i]+C[i] for i in range(l)]+[
          [C[j][i] for j in range(l)]+Y[i] for i in range(r)]
        ids=L+R
        assert G==[[len(rows[i]&rows[j]) for j in ids] for i in ids]
        q=pivot_rows(G)
        J=[ids[j] for j in q]
        D=[[G[i][j] for j in q] for i in q]
        charges.append((hi-lo,W,l,r,U,V))
        checked+=1
        return (J,D)
    L,G=rec(0,len(rows))
    return L,G,charges,checked

def conservation(charges,n):
    full=diag=cross=0
    for size,W,l,r,U,V in charges:
        deg=[len(U.get(j,[]))+len(V.get(j,[])) for j in set(U)|set(V)]
        full+=sum(d*d for d in deg)
        diag+=sum(deg)
        cross+=W
    H=(n-1).bit_length()
    assert diag+2*cross<=full<=diag+2*H*cross

rng=Random(77321)
count=0
for i in range(96):
    a,b=rng.randrange(1,20),rng.randrange(1,28)
    A=[{j for j in range(b) if rng.random()<0.08+(i%10)/11} for _ in range(a)]
    if i%7==0:A[:a//2]=[set() for _ in range(a//2)]
    if i%8==0:A[a//2:]=A[0:1]*(a-a//2)
    L,G,charges,num=basis(A)
    assert len(L)==len(pivot_rows([[int(j in R) for j in range(b)] for R in A]))
    conservation(charges,a)
    count+=num
print("PASS 96 raw matrices;",count,"reused-block Grams against literal all-pair intersections")

def fixture(g):
    s=g**3;u=s.bit_length()-1;n=g*s
    A=[set() for _ in range(n)]
    for i in range(g):
        p=i*s
        # First block reserves its last right-column slot for global universal column.
        v=s-u-int(i==0)
        for a in range(s-u):
            A[p+a]|={p+j for j in range(u) if (a+1)>>j&1}
            A[p+a].update(range(p+u,p+u+v))
        for a in range(u):
            A[p+s-u+a]|={p+u+k for k in range(v) if (k+1)>>a&1}
    for R in A:R.add(s-1)
    return A,s,u
for g in (2,4):
    A,s,u=fixture(g);n=len(A)
    C=[set() for _ in range(n)]
    for i,row in enumerate(A):
        for j in row:C[j].add(i)
    assert len(set(map(frozenset,A)))==len(set(map(frozenset,C)))==n
    assert C[s-1]==set(range(n)) and all(C)
    J,G,charges,num=basis(A)
    assert 2*g*u<=len(J)<=g*(2*u+1)+1
    for size,W,l,r,U,V in charges:
        if size<=s:assert l<=2*u+2 and r<=2*u+2
        else:assert set(U).intersection(V)=={s-1} and W==l*r
    assert len(J)<=n
    conservation(charges,n)
    print("PASS connected twin-free fixture",n,"rows",sum(map(len,A)),"edges",len(J),"rank")
print("PASS cumulative pair conservation on all 98 inputs")

def grouped(A,L,R):
    left=defaultdict(list);right=defaultdict(list)
    for i in L:
        for j in A[i]:left[j].append(i)
    for i in R:
        for j in A[i]:right[j].append(i)
    groups=defaultdict(lambda: defaultdict(int))
    raw=0
    for j,height in left.items():
        tail=right.get(j)
        if not tail:continue
        hist=groups[tuple(height)]
        raw+=len(height)*len(tail)
        for z in tail:hist[z]+=1
    acc={(a,b):0 for a in L for b in R}
    work=0
    for I,H in groups.items():
        work+=len(I)*len(H)
        for a in I:
            for b,v in H.items():acc[a,b]+=v
    assert work<=raw
    assert all(v==len(A[a]&A[b]) for (a,b),v in acc.items())
    return work,raw

for i in range(100):
    n,h=rng.randrange(2,32),rng.randrange(1,53)
    A=[{j for j in range(h) if (j%rng.randrange(1,8))<3} for _ in range(n)]
    L=[a for a in range(n) if a%3 != 1]
    R=[a for a in range(n) if a%2 != 0]
    grouped(A,L,R)
print('PASS 100 exact one-sided trace Gram blocks including shared rows')

def hard_fixture(r,t,q,b):
    assert b%(2*r)==0 and r%q==0 and t%(r//q)==0
    c=b//(2*r);bits=(c-1).bit_length();h=q*q
    support=[]
    for i in range(q):
        for j in range(q):
            L=[(i*(r//q)+a)%r for a in range(t)]
            R=[r+((j*(r//q)+a)%r) for a in range(t)]
            support.append(set(L+R))
    support += [{j} for j in range(2*r)]
    S=[{v+2*r*i for v in col for i in range(c)} for col in support]
    S += [{v for v in range(b) if (v//(2*r))>>i&1} for i in range(bits)]
    slack=b-len(S);u=(slack+1).bit_length()
    S += [{v for v in range(u) if j>>v&1} for j in range(1,slack+1)]
    A=[set() for _ in range(b)]
    for col,U in enumerate(S):
        for v in U:A[v].add(col)
    assert all(S) and len(set(map(frozenset,S)))==b==len(set(map(frozenset,A)))
    assert all(len(S[j])==2*t*c for j in range(h))
    assert any(col >= h+2*r+bits for col in A[0])
    # Both active full-type copies at a repeated merge; the coordinate bit
    # automatically picks the correct base halves.
    z=list(range(4*r))
    z0=[i for i in z if i&r==0];z1=[i for i in z if i&r]
    work=raw=0
    for X in (z0,z1):
        for Y in (z0,z1):
            w,v=grouped(A,X,Y)
            work+=w;raw+=v
    assert work<raw
    print('PASS twin-free stride-split fixture tokens',work,'vs all-posting',raw)

hard_fixture(32,8,8,256)
