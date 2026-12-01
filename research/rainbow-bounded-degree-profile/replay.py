from collections import Counter
from itertools import product
from math import prod
from random import Random
from profile_sieve import count,functional,prepare,constants,assignments,choose

def roundrobin(n,deleted=None):
    V=list(range(n));R=[]
    labels={v:i for i,v in enumerate(v for v in V if v!=deleted)}
    for _ in range(n-1):
        R.append([(labels[V[i]],labels[V[-1-i]]) for i in range(n//2) if deleted not in (V[i],V[-1-i])])
        V=[V[0],V[-1]]+V[1:-1]
    return R

def refinements(R,m):
    R=[x.copy() for x in R]
    while len(R)<m:
        i=max(range(len(R)),key=lambda j:len(R[j]))
        assert len(R[i])>1
        R.append([R[i].pop()])
    return R

def isolate_cross_colors(R):
    out=[]
    for C in R:
        cross=[edge for edge in C if (edge[0]<3)!=(edge[1]<3)]
        rest=[edge for edge in C if edge not in cross]
        assert cross
        out.append([cross[0]]+rest);out.extend([[edge] for edge in cross[1:]])
    assert len(out)==9
    return out

def literal(R,d):
    return sum(Counter(z for e in W for z in e)==dict(enumerate(d)) for W in product(*R))

def dp(R,d):
    D={(0,)*len(d):1}
    for C in R:
        E=Counter()
        for v,w in D.items():
            for x,y in C:
                if v[x]>=d[x] or v[y]>=d[y]:continue
                z=list(v);z[x]+=1;z[y]+=1;E[tuple(z)]+=w
        D=E
    return D.get(d,0)

for k in range(1,13):
    W,S=functional(k)
    A=[x for x,_ in W]
    assert len(set(A))==len(A)==k+1 and sorted(-x for x in A)==A
    assert all(sum(w*x**j for x,w in W)==(S if j==k else 0) for j in range(k+1))
print('Lagrange nodes and common signed integer denominators',12)

F=[(4,6,refinements(roundrobin(4),6)),(6,9,refinements(roundrobin(6),9)),(6,9,isolate_cross_colors(roundrobin(6))),
   (5,10,refinements(roundrobin(6,0),10)),(7,14,refinements(roundrobin(8,0),14)),
   (6,15,refinements(roundrobin(6),15))]
reg=[]
for n,m,R in F:
    d=(2*m//n,)*n
    assert sum(d)==2*m
    wanted=literal(R,d)
    assert wanted==dp(R,d)
    for b in ([1,2,n//2] if n>=7 else [0,2,n//2]):
        assert count(R,d,b,2,audit=True)[0]==wanted
    reg.append((n,d[0],wanted))
print('regular proper-color cases at demands 3 to 5',reg)

rng=Random(73799)
n=4;R=refinements(roundrobin(n),4)
D=[d for d in product(range(1,5),repeat=n) if sum(d)==2*len(R)]
K=0;P=0
for mask in range(64):
    C=[[] for _ in R];t=0
    for i,edges in enumerate(R):
        for e in edges:
            if mask>>t&1:C[i].append(e)
            t+=1
    for j,d in enumerate(D):
        w=literal(C,d);assert w==dp(C,d)
        a=[rng.randrange(-1,2) for _ in C]
        assert count(C,d,1+j%3,1,shift=a,audit=True)[0]==w
        if mask%13==0:
            assert count(C,d,1+j%2,1,audit=True)[0]==w
        K+=1;P+=int(w>0 and min(d)!=max(d))
assert P>0
print('mixed exact restrictions and demands',K,'positive nonuniform',P)

# Check exact conditional scores with heterogeneous high grid and ineligible colors.
R=refinements(roundrobin(6),5);d=(1,2,1,2,2,2);b=2;M=1;T=sum(d[:b])
P=prepare(R,b,len(d));H=[functional(x)[0] for x in d[b:]]
V=[constants(P,h) for h,_ in assignments(H)]
assert any(abs(c)>M for C in V for c in C)
a,z,init,tr=choose(P,H,T,M)
def live(a):return sum(sum(x==y for x,y in zip(a,C))<=T for C in V)
for j, (num,den) in enumerate(tr):
    suffix=list(product(range(-M,M+1),repeat=len(R)-j-1))
    sc=[sum(live(a[:j]+(w,)+v) for v in suffix) for w in range(-M,M+1)]
    assert min(sc)==sc[a[j]+M]==num and len(suffix)==den
assert z*init[1]<=init[0] and z==live(a)
print('mixed conditional scores verified against actual completions')
