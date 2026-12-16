from itertools import combinations, product
from math import gcd
from random import Random
# Independent graph control: create a color-neighbor graph from forward maps.
def graph(m,As,Bs):
    G={}
    for j in range(3):
        for i in range(2):
            for z in range(m):
                u=(0,i,j,z)
                adj=[(1,i,j,z),(1,1-i,j,As[j](z) if i==0 else Bs[j].index(z))]
                if j<2:adj+=[(1,i,j+1,z)]
                for c,v in enumerate(adj):
                    assert (u,c) not in G and (v,c) not in G
                    G[u,c]=v;G[v,c]=u
    return G

def check(G,w,z):
    a=(0,0,0,z); P=[a]
    for c in w: P.append(G[P[-1],int(c)])
    return P[-1]==a and len(set(P[:-1]))==len(w)
W32='01012012101021020121021010201201'
WANTI='1020121021010102'
LIFT={(0,1):('0101012010210212',1),
      (1,0):('0101012101201202',2),
      (1,1):('0101202101010212',2)}
for marks,(w,l) in LIFT.items():
    bit=(0,)+marks
    sites=[];s=i=j=e=h=0
    for c in w:
        sites.append((s,i,j,e))
        if c=='2':
            j+=1-2*s
            assert 0<=j<=2
        if c=='1':
            e+=(1-2*s)*(bit[j] if i==s else bit[j]-1)
            h+=(2*s-1)*(i!=s)
            i=1-i
        s=1-s
    assert (s,i,j,e,h)==(0,0,0,0,l)
    assert {abs(a[3]-b[3]) for a,b in combinations(sites,2) if a[:3]==b[:3]}=={1}

rng=Random(20261129); n0=n1=n2=0
def trans(m,d):return lambda x:(x+d)%m
def affine(m,l,b):return [(l*x+b)%m for x in range(m)]
Z=[]
for m in range(3,121):
    for l in range(1,m):
        if gcd(l,m)>1:continue
        J={(l*x-x)%m for x in range(m)}
        if len(J)<5:continue
        for _ in range(3):
            t=rng.randrange(m)
            if l*t%m not in (t,-t%m) and len(J)<m:
                Z.append((m,l,t,J))
for m,l,t,J in rng.sample(Z,min(200,len(Z))):
    a=next(x for x in range(m) if x not in J); b=rng.randrange(m)
    BG=affine(m,l,a);BK=affine(m,l,b)
    G=graph(m,[trans(m,i) for i in (0,t,0)],[BG,BK,BG])
    assert any(check(G,W32,z) for z in range(m))
    n0+=1
for m in range(3,101):
    for l in range(1,m):
        if gcd(l,m)>1:continue
        J={(l*x-x)%m for x in range(m)}
        X=[x for x in range(m) if x not in J]
        if not X:continue
        t=next((x for x in range(1,m) if l*x%m==-x%m and x!=-x%m),None)
        if t is None:continue
        a=rng.choice(X);b=(rng.choice(X)+t)%m
        BG=affine(m,l,a);BK=affine(m,l,b)
        G=graph(m,[trans(m,i) for i in (0,t,0)],[BG,BK,BG])
        assert any(check(G,WANTI,z) for z in range(m))
        n1+=1
for m in range(9,91,9):
    for l in (1+m//3,1+2*m//3):
        J={(l*x-x)%m for x in range(m)}
        assert J=={0,m//3,2*m//3}
        for marks,(w,_) in LIFT.items():
            for _ in range(12):
                t=rng.choice([x for x in range(m) if (l*x-x)%m])
                bit=(0,)+marks
                A=[trans(m,j*t+(rng.choice(sorted(J)) if i else 0)) for i,j in enumerate(bit)]
                B=[affine(m,l,(1-j)*t+rng.choice(sorted(J))) for j in bit]
                G=graph(m,A,B)
                assert any(check(G,w,z) for z in range(m))
                n2+=1
print(f'PASS: exact exponent and projected collisions of 3 order-three tapes; {n0} generic, {n1} anti-gap, {n2} rank-one-order-three actual graph controls')
