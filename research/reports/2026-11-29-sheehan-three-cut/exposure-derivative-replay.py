from itertools import combinations
from collections import Counter

def e(x,y):return tuple(sorted((x,y)))
def cyc(P):return frozenset(e(x,y) for x,y in zip(P,P[1:]+P[:1]))
def near(C,z):
    n=len(C);j=C.index(z)
    return frozenset(e(C[(j+k)%n],C[(j+k+1)%n]) for k in range(1,n,2))
def paths(E,V,a,b):
    G={u:{v for v in V if e(u,v) in E} for u in V}
    def go(P,S):
        if not S:
            if P[-1]==b:yield P
        elif P[-1]!=b:
            for w in sorted(G[P[-1]]&S):yield from go(P+[w],S-{w})
    yield from go([a],set(V)-{a})

def cycles(E,V,u,v):
    G={a:{b for b in V if e(a,b) in E} for a in V}
    def go(P,S):
        if not S:
            if u in G[P[-1]]:yield cyc(P)
        else:
            for w in sorted(G[P[-1]]&S):yield from go(P+[w],S-{w})
    yield from go([u,v],set(V)-{u,v})

def check(C,u,v):
    V=list(range(sum(map(len,C)))); n=len(V)
    i=next(j for j in range(3) if u in C[j])
    j=next(j for j in range(3) if v in C[j])
    assert i!=j
    B=C[3-i-j]
    assert (u+1)%n==v
    M=near(C[i],u)|near(C[j],v)
    R=cyc(V);U=n
    Q=V[:u]+[U]+V[v+1:]
    if v==0: Q=[U]+V[1:u]
    P=cyc(Q)
    H={z:set(cycles(R|M|near(B,z),V,u,v)) for z in B}
    rows=[]
    for j,z in enumerate(B):
        a,b=B[(j+1)%len(B)],B[(j+2)%len(B)]
        L=near(B,z);M2=near(B,b)
        assert L-M2=={e(a,b)} and M2-L=={e(z,a)}
        K=P|M|(L&M2)
        p=(sum(1 for _ in paths(K,Q,a,b)),sum(1 for _ in paths(K,Q,a,z)),sum(1 for _ in paths(K,Q,a,U)))
        assert len(H[z]) + len(H[b]) - 2*len(H[z]&H[b]) == p[0]+p[1]
        assert (len(H[z])+len(H[b])-p[2])%2==0
        rows.append((z,a,b,p))
    sig=Counter(tuple(z for z in B if W in H[z]) for W in set().union(*H.values())-{R})
    print('choice',u,v,'counts',[len(H[z]) for z in B],'derivative rows',rows,'support multiplicities',dict(sig))
    return H,rows,sig

C=[[0,2,6,1,5],[3,9,11,4,10],[7,13,8,12,14]]
H,rows,sig=check(C,2,3)
assert [len(H[z]) for z in C[2]]==[3]*5
for n in range(3,60,2):
    B=list(range(n)); k=(n-1)//2
    phase=[2*i%n for i in range(n)]
    for a in B:
        hit={z for z in B if e(a,(a+1)%n) in near(B,z)}
        assert len(hit)==k
        assert any(hit=={phase[(i+j)%n] for j in range(k)} for i in B)
print('odd-cycle single-edge arcs checked through order 59')


checks=0
for n in range(3,16,2):
    k=(n-1)//2
    phases=[2*i%n for i in range(n)]
    edges=[e(i,(i+1)%n) for i in range(n)]
    A=[{j for j,z in enumerate(phases) if w in near(list(range(n)),z)} for w in edges]
    possible={frozenset({(start+off)%n for off in range(length)}) for start in range(n) for length in range(1,k+1)}
    for mask in range(1,1<<n):
        support=set(range(n))
        for i in range(n):
            if mask>>i&1:support.intersection_update(A[i])
        if support:
            assert frozenset(support) in possible
            assert len(support)<=k-mask.bit_count()+1
        checks+=1
print(checks,'literal multi-edge exposure intersection checks')
