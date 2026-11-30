from itertools import permutations
from math import factorial
from random import Random

def cyc(p):
    unseen=set(range(len(p))); C=[]
    while unseen:
        i=min(unseen); c=[]
        while i in unseen:
            unseen.remove(i);c.append(i);i=p[i]
        assert i==c[0]
        C.append(c)
    return C

def compare(n,U,a,b):
    t=len(U)
    p=list(range(n))
    for j,i in enumerate(U):
        p[2*i]=2*U[a[j]]
        p[2*i+1]=2*U[b[j]]+1
    S={2*i+h for i in U for h in (0,1)}
    assert {p[i] for i in S}==S
    O=[*a,t];E=[0,*(x+1 for x in b)]
    inv=[E.index(i) for i in range(t+1)]
    psi=[inv[x] for x in O]
    comps=len(cyc(psi))
    G=[[] for _ in range(2*n)]
    def add(i,j):G[i].append(j);G[j].append(i)
    cuts={2*i for i in U}
    for j in range(n-1):
        if j not in cuts:add(j,j+1);add(n+j,n+j+1)
    for i in S:add(i,n+p[i])
    ends={0,n-1,n,2*n-1}
    assert all(len(N)==(1 if i in ends else 2) for i,N in enumerate(G))
    def parts():
        seen=set()
        for i in range(2*n):
            if i in seen: continue
            c=[i];seen.add(i)
            for j in c:
                for x in G[j]:
                    if x not in seen:c.append(x);seen.add(x)
            yield ends.intersection(c)
    good={frozenset(x) for x in parts()}=={frozenset((0,n-1)),frozenset((n,2*n-1))}
    add(0,n);add(n-1,2*n-1)
    assert len(list(parts()))==comps
    assert good==(comps==1)
    return good

def main():
    examined=0
    for t in range(1,6):
        P=list(permutations(range(t)))
        counts={}
        for a in P:
            yes=0
            for b in P:
                r=compare(2*t,list(range(t)),a,b);yes+=r
                if r: assert b[-1]!=t-1
                counts[b]=counts.get(b,0)+r
                examined+=1
            assert yes==(0 if a[0]==0 else factorial(t-1))
        assert all(c==(0 if b[-1]==t-1 else factorial(t-1)) for b,c in counts.items())
    rng=Random(6905601)
    joined=0
    for _ in range(2200):
        t=rng.randint(2,35)
        n=2*(t+rng.randrange(10))+rng.randrange(2)
        U=sorted(rng.sample(range(n//2),t))
        a=list(range(t));rng.shuffle(a)
        if a[0]==0:a[0],a[1]=a[1],a[0]
        C=cyc([*a,t])
        selected=[rng.choice([x for x in B if x]) for B in C]
        E=list(range(t+1));rng.shuffle(selected)
        for x,y in zip(selected,selected[1:]+selected[:1]):E[x]=y
        b=[x-1 for x in E[1:]]
        assert compare(n,U,a,b)
        joined+=1
    rotations=0
    for t in range(3,60):
        for s in range(1,t):
            a=[(j+s)%t for j in range(t)]
            assert not compare(2*t,list(range(t)),a,a)
            rotations+=1
    print(f'{examined} exhaustive paired permutations; {joined} representative splices with gaps; {rotations} full rotation obstructions')
if __name__=='__main__':main()
