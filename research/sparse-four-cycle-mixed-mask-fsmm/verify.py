from fractions import Fraction as F
from collections import Counter
from random import Random

def make(h,b):
    assert b*b<=h<=b**3
    A=[{(r+j)%h for j in range(b*b)} for r in range(h)]
    E=[{((i+b*t)%h,j) for t in range(b)} for i in range(h) for j in range(b)]
    B=[{(i+(h*t)//b)%h for t in range(b)} for i in range(h) for j in range(b)]
    D=[{(i+k)%h for k in range(b)} for i in range(h)]
    return A,B,E,D

rng=Random(4132254)
N=0
for b in range(2,9):
    for h in sorted({b*b,b**3,b*b*2-1,(b*b+b**3)//2}):
        A,B,E,D=make(h,b)
        assert all(sum(len(s) for s in X)==h*b*b
           for X in (A,B,E,[(D[i]) for i in range(h) for j in range(b)]))
        assert set(Counter(z for R in A for z in R).values())=={b*b}
        assert set(Counter(z for R in B for z in R).values())=={b*b}
        assert set(Counter(z for R in E for z in R).values())=={b}
        assert set(Counter(z for R in D for z in R).values())=={b}
        assert all(len(set.union(*(A[u] for u in R)))==h for R in B)
        W=[Counter(z for u,j in R for z in D[u]) for R in E]
        assert len(set.union(*(set(w) for w in W)))==h
        assert all(len(w)==b*b and set(w.values())=={1} for w in W)
        assert sum(len(W[x])*len(B[x]) for x in range(h*b))==h*b**4
        N+=1
print('actual layered supports',N)

def weights(X):
    return [{j:rng.randrange(-4,5) for j in l} for l in X]
M=0
for b in range(2,5):
    for h in [b*b,b*b+1,2*b*b-1,b**3]:
        A,B,E,D=map(weights,make(h,b))
        def marked_coeffs(x):
            QQ=Counter()
            for (i,j),c in E[x].items():
                for z,w in D[i].items():QQ[z]+=c*w
            P={z:sum(v*A[r].get(z,0) for r,v in B[x].items()) for z in QQ}
            return sum(P[z]*w for z,w in QQ.items())
        mask=sum(marked_coeffs(x) for x in range(h*b))
        literal=0
        for r,row in enumerate(A):
            for z,w in row.items():
                for x in range(h*b):
                    if r not in B[x]:continue
                    for (i,j),c in E[x].items():
                        if z in D[i]:literal+=w*B[x][r]*c*D[i][z]
        assert mask==literal
        M+=1
print('signed exact mixed scalar controls',M)

def W(x,y,z):
    x,y,z=sorted((x,y,z),reverse=True)
    return x+y if z*(x+y)<=x*y else (x*y+x*z+y*z)**2/(4*x*y*z)

def g(s,r):return s-W(s-1,2-s,1+r-s)
def bracket(r0,r1,s0,s1):
    assert g(s0,r0)<0 and g(s1,r1)>0
a0=F(4401835094,10**10);a1=F(4401835095,10**10)
p=lambda a:6*a*a-14*a+5
assert p(a0)>0>p(a1)
bracket(2-3*a1/2,2-3*a0/2,F(1458169763,10**9),F(1458169765,10**9))
bracket(1+a0/2,1+a1/2,F(1410746256,10**9),F(1410746258,10**9))
bracket(F(5,4),F(5,4),F(1422122967,10**9),F(1422122970,10**9))
assert g(1+a0,F(1295952937,10**9))>0
assert g(1+a1,F(1295952940,10**9))<0
print('certified rational exponent brackets',5)

G=0
for a in range(0,26):
    for b in range(0,26):
        for c in range(0,26):
            x,y,z=F(a,25),F(b,25),F(c,25);d=F(1,25)
            f=W(x,y,z)
            assert all(f<=q<=f+d for q in (W(x+d,y,z),W(x,y+d,z),W(x,y,z+d)))
            G+=1
print('curve-coordinate monotonic and Lipschitz checks',G)
