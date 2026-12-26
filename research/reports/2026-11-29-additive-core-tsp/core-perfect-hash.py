"""Streaming deterministic perfect colorings with O(k) colors.

A transparent single-exponential implementation for explicit label lists.
The associated report also gives the separate tighter bound using the
known exactly k-color polynomial-space splitter.
"""
from itertools import combinations, combinations_with_replacement, product
from math import factorial, isqrt


def prime_at_least(x):
    x=max(x,2)
    while any(x % j == 0 for j in range(2,isqrt(x)+1)):
        x+=1
    return x


def small_family(M,L):
    """List only polynomially many maps; never store the uncovered subsets."""
    selected=[]
    scores=[factorial(L-q)*L**q for q in range(L+1)]
    while True:
        assignment=[]
        for index in range(M):
            values=[0]*L
            saw=False
            for S in combinations(range(M),L):
                if any(len({h[i] for i in S})==L for h in selected):
                    continue
                saw=True
                occupied={assignment[i] for i in S if i<index}
                q=sum(i<index for i in S)
                if len(occupied)<q:
                    continue
                if index not in S:
                    for a in range(L):
                        values[a]+=scores[q]
                else:
                    for a in range(L):
                        if a not in occupied:
                            values[a]+=scores[q+1]
            if not saw:
                return selected
            assignment.append(max(range(L),key=values.__getitem__))
        selected.append(tuple(assignment))


def perfect_colorings(labels,k):
    """Yield mappings onto palettes of at most L ceil(k/L) possible colors.

    For every k labels some emitted mapping is injective on those labels.
    O(k) colors and 2^O(k) times polynomial input time; polynomial storage.
    Unused palette colors are allowed even when all special slots are used.
    """
    labels=tuple(labels)
    p=len(labels)
    if not 0 <= k <= p:
        raise ValueError("required number of distinct labels outside ground size")
    if k < 2:
        yield dict.fromkeys(labels,0)
        return
    if k==p:
        yield dict(zip(labels,range(k)))
        return
    L=(k-1).bit_length()
    blocks=(k+L-1)//L
    M=min(p,2*k*k)
    family=small_family(M,L)
    if p<=M:
        compressions=(tuple(range(p)),)
    else:
        P=prime_at_least(p)
        compressions=((tuple(((a*x+c)%P)%M for x in range(p)))
                      for a in range(1,P) for c in range(P))
    for compressed in compressions:
        for cuts in combinations_with_replacement(range(M+1),blocks-1):
            group=[0]*M
            for j,(l,r) in enumerate(zip((0,*cuts),(*cuts,M))):
                for x in range(l,r):
                    group[x]=j
            for maps in product(family,repeat=blocks):
                yield {u:group[x]*L+maps[group[x]][x] for u,x in zip(labels,compressed)}


def test():
    total=0
    for p,k in [(3,2),(4,3),(5,2),(5,3),(6,4),(7,5),(8,6),(9,7),(10,8),(5,5)]:
        labels=tuple(5*x+9 for x in range(p))
        left=set(combinations(labels,k)) # verification only, never algorithm storage
        for h in perfect_colorings(labels,k):
            left={S for S in left if len({h[u] for u in S})<k}
            if not left: break
        assert not left,(p,k,left)
        total+=len(list(combinations(labels,k)))
    # Exercise affine compression separately without enumerating millions of maps.
    p,k=19,2
    labels=tuple(range(p))
    left=set(combinations(labels,k))
    for h in perfect_colorings(labels,k):
        left={S for S in left if len({h[u] for u in S})<k}
        if not left:break
    assert not left
    total+=p*(p-1)//2
    print(f"{total} target sets all hit by streamed hash family")


if __name__=='__main__':
    test()


def exact_k_role_colors(labels,k):
    """Allow non-role colors, represented by the sentinel k.

    For any special k-subset some generated map gives it roles 0,...,k−1
    bijectively. Labels mapped to k may still be ordinary middle labels.
    """
    for h in perfect_colorings(labels,k):
        for used in combinations(sorted(set(h.values())),k):
            idx={c:i for i,c in enumerate(used)}
            yield {u:idx.get(c,k) for u,c in h.items()}
