"""Exact proof controls for synthetic AND-of-OR custody and receipt groups."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, inf
from random import Random


def normalize(edges):
    lowest = {}
    for A, w in edges:
        A=frozenset(A)
        assert len(A)>0 and w>=0
        lowest[A]=min(w,lowest.get(A,inf))
    return [(A,w) for A,w in lowest.items()]


@lru_cache(maxsize=100000)
def hit(F,b):
    if not F:
        return True
    if b==0:
        return False
    A=min(F,key=len)
    return any(hit(frozenset(B for B in F if x not in B),b-1) for x in A)


def deletion_core(edges,b):
    E=[A for A,w in normalize(edges)]
    if hit(frozenset(E),b):
        return None
    for A in E[:]:
        T=[B for B in E if B!=A]
        if not hit(frozenset(T),b):
            E=T
    return E


def sunflower(E,q):
    """Constructive sunflower lemma; input has uniform rank and > r!(q-1)^r members."""
    r=len(E[0])
    assert len(E) > factorial(r)*(q-1)**r
    U=set()
    M=[]
    for A in E:
        if not U&A:
            U.update(A)
            M.append(A)
            if len(M)==q:
                return M
    freq=Counter(x for A in E for x in A if x in U)
    x=max(freq,key=freq.get)
    sub=sunflower([A-{x} for A in E if x in A],q)
    return [A|{x} for A in sub]


def kernel(edges,b,r):
    weights=dict(normalize(edges))
    assert all(len(A)<=r for A in weights)
    B=comb(b+r,r)
    q=r*(B-1)+2
    groups=defaultdict(list)
    for A in weights:
        groups[len(A)].append(A)
    for j,E in groups.items():
        cap=factorial(j)*(q-1)**j
        while len(E)>cap:
            F=sunflower(E,q)
            core=frozenset.intersection(*F)
            petals=[A-core for A in F]
            assert all(petals) and not any(P&Q for P,Q in combinations(petals,2))
            worst=max(F,key=weights.get)
            E.remove(worst)
            weights.pop(worst)
    return list(weights.items())


def cap_search(edges,b,r):
    E=kernel(edges,b,r)
    G=frozenset(A for A,w in E)
    if hit(G,b):
        return None
    B=comb(b+r,r)
    answer=inf
    for k in range(1,min(B,len(E))+1):
        for S in combinations(E,k):
            cost=sum(w for A,w in S)
            if cost<answer and not hit(frozenset(A for A,w in S),b):
                answer=cost
    assert answer < inf
    return answer


def exhaustive(edges,b):
    F=normalize(edges)
    U=set().union(*(A for A,w in F)) if F else set()
    outcomes=[frozenset(S) for k in range(min(b,len(U))+1) for S in combinations(U,k)]
    ans=inf
    for k in range(1,len(F)+1):
        for S in combinations(F,k):
            w=sum(w for _,w in S)
            if w<ans and all(any(not A&V for A,_ in S) for V in outcomes):
                ans=w
    return None if ans==inf else ans


def b1_exact_edges(edges):
    """Independent rank-2 b=1 oracle: disjoint pair or triangle."""
    F=dict(normalize(edges))
    best=inf
    for A,B in combinations(F,2):
        if not A&B:
            best=min(best,F[A]+F[B])
        elif len(A)==len(B)==2:
            C=A^B
            if C in F:
                best=min(best,F[A]+F[B]+F[C])
    return None if best==inf else best


def main():
    rng=Random(202612031630)
    for _ in range(350):
        n,r,b=rng.randint(1,8),rng.randint(1,4),rng.randint(0,3)
        E=[(frozenset(rng.sample(range(n),rng.randint(1,min(r,n)))),rng.randint(0,8))
            for j in range(rng.randint(0,11))]
        assert cap_search(E,b,r)==exhaustive(E,b)
        C=deletion_core(E,b)
        if C is not None:
            assert len(C)<=comb(b+r,r)
            for A in C:
                assert hit(frozenset(C)-{A},b)


    for _ in range(120):
        L=rng.randint(1,4);R=rng.randint(1,4);b=rng.randint(0,2)
        E=[(frozenset((i,L+j)),rng.randint(0,15))for i,j in product(range(L),range(R))
           if rng.randrange(3)==0]
        v=min((sum(w for A,w in S) for S in combinations(E,b+1)
               if len(set().union(*(A for A,w in S)))==2*(b+1)), default=inf)
        assert exhaustive(E,b)==(None if v==inf else v)

    forced=0
    for n in [11,12,15,18]:
        for _ in range(5):
            E=[(frozenset(A),rng.randint(1,300))for A in combinations(range(n),2)]
            F=kernel(E,1,2);assert len(F)<=50 and len(F)<len(E)
            assert b1_exact_edges(E)==b1_exact_edges(F)
            assert cap_search(F,1,2)==b1_exact_edges(E)
            forced+=1

    # b=2, rank 2: weighted feasible core with exact lower bound 3, enforced by
    # three isolated disjoint unit-cost groups. Thousands of larger-cost groups
    # on disjoint authorities force a substantial real kernel reduction.
    A=[(frozenset(range(2*j,2*j+2)),1)for j in range(3)]
    heavy=[(frozenset(v),2)for v in combinations(range(100,161),2)]
    kept=kernel(A+heavy,2,2)
    assert all(x in kept for x in A)
    assert len(kept)<len(A+heavy)

    for b in range(4):
        for r in range(1,5):
            E=[(frozenset(A),1) for A in combinations(range(b+r),r)]
            C=deletion_core(E,b)
            assert len(C)==len(E)==comb(b+r,r)
    print("350 exhaustive weighted fixtures, 120 bipartite cost fixtures,",forced,"forced-kernel weighted fixtures, 16 sharp cores")
    print("heavy fixture:",len(A+heavy),"groups ->",len(kept),"with all three min-cost witnesses retained")


if __name__=="__main__":
    main()
