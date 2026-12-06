from collections import Counter
from itertools import combinations,permutations,product
from math import factorial,comb

def state(E):return tuple(frozenset(x) for x in E)
cnt=Counter()
for n,B in ((4,2),(6,2),(6,3),(8,2),(8,4)):
    out={state(p[i:i+B] for i in range(0,n,B)) for p in permutations(range(n))}
    assert len(out)==factorial(n)//factorial(B)**(n//B)
    cnt['raw rank assignments']+=factorial(n)
    cnt['unordered sorted placements']+=len(out)
    for a,b in combinations(range(n//B),2):
        src=state(range(i,i+B) for i in range(0,n,B))
        U=sorted(src[a]|src[b]);D=set()
        for f in product(range(4),repeat=len(U)):
            A=frozenset(u for u,m in zip(U,f) if m&1)
            C=frozenset(u for u,m in zip(U,f) if m&2)
            if len(A)<=B and len(C)<=B:D.add((A,C))
        assert len(D)<=4**len(U)
        assert any(A&C for A,C in D)
        cnt['raw one-step two-word states']+=len(D)

def run(n,B,duo):
    # Word/address and copy choices change if an observed equality appears.
    W=[list(range(j,j+B)) for j in range(0,n,B)]
    p=0;hist=[];touch=set()
    for s in range(6):
        a=s%len(W);b=(p+s+1)%len(W)
        U=list(dict.fromkeys(W[a]+W[b]))
        pairs={tuple(sorted(z)) for z in combinations(U,2)}
        touch|=pairs
        yes=int(duo in pairs);hist.append((a,b,yes));p+=yes
        W[a]=U[s%len(U):]+U[:s%len(U)];W[a]=W[a][:B]
    return tuple(hist),touch

for n,B in ((12,2),(12,3),(20,4),(24,3)):
    H,T=run(n,B,None)
    assert len(T)<=6*comb(2*B,2)
    for pair in combinations(range(n),2):
        J,_=run(n,B,pair)
        assert (J!=H)==(pair in T)
        cnt['exact duplicate-transcript comparisons']+=1
print('PASS',dict(sorted(cnt.items())))
