"""Exact integer replay, Python 3.8+, no optimizer."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product

W5 = [
    (2,0,0,0,4,0,0,6,0,3), (1,0,0,0,1,0,0,0,1,0),
    (2,0,0,0,0,1,0,0,0,0), (0,0,0,0,2,0,0,1,0,0),
    (0,0,0,0,0,0,0,1,0,2), (0,0,0,0,1,0,0,0,2,0),
    (0,0,0,0,0,1,0,0,0,2), (2,0,0,0,0,0,1,0,0,0),
    (0,0,0,0,2,0,0,0,1,0)]
W6 = [
    (1,0,0,0,0,2,0,0,0,3,0,0,2,0,1), (0,0,0,0,0,0,0,0,0,0,1,0,0,0,2),
    (2,0,0,0,0,0,1,0,0,0,0,0,0,0,0), (0,0,0,0,0,0,0,0,0,0,0,0,1,0,2)]

def matchings(labels):
    if not labels:
        yield ()
        return
    a, *tail = labels
    yield from matchings(tail)
    for i, b in enumerate(tail):
        for rest in matchings(tail[:i] + tail[i+1:]):
            yield ((a,b),) + rest

def modes(labels, matching):
    matched = set(x for pair in matching for x in pair)
    # Mode represents allowed ordered first/last sequences of the same length.
    return [((),)] + [((i,),) for i in labels if i not in matched] + [
        mode for a,b in matching for mode in (((a,), (b,)), ((a,b), (b,a)))]

def run(size, candidates):
    labels = tuple(range(size))
    pairs = list(combinations(labels, 2))
    orders = {w: tuple(1 if w.index(a) < w.index(b) else -1 for a,b in pairs)
              for w in permutations(labels)}
    assert all(len(c)==len(pairs) and min(c)>=0 and sum(c)>0 for c in candidates)
    @lru_cache(None)
    def score(left, right):
        r = [s for w,s in orders.items()
             if w[:len(left[0])] in left and w[::-1][:len(right[0])] in right]
        return (len(r), tuple(map(sum, zip(*r)))) if r else None
    M = list(matchings(labels)); out = Counter()
    for left, right in product(M, repeat=2):
        edges = set(left+right)
        if any(edges.isdisjoint(combinations(four,2)) for four in combinations(labels,4)):
            out['independent four'] += 1
            continue
        cases = {s for l,r in product(modes(labels,left), modes(labels,right))
                 if (s := score(l,r)) is not None}
        for c in candidates:
            if all(3*sum(a*b for a,b in zip(c,v)) <= u*sum(c) for u,v in cases):
                out['certified'] += 1
                break
        else:
            raise AssertionError((size,left,right))
    print(size, len(M), out)
    return out

def fixture():
    # Distinct profiles, omission graph is path 0--1--2--3--4 (alpha=3).
    # Neutral 11 has a lower/upper relation to only one distinguisher on each side;
    # neutral 12 attaches elsewhere. All omitting groups have size one in the
    # exterior, but their omitted sets have sizes one and two.
    D = ((0,1),(2,3),(4,)); U = ((1,2),(3,4),(0,)); t=5; n=13
    pre=[0]*n
    def add(i,j):pre[j]|=1<<i
    for index,O in enumerate(D):
        for i in set(range(t))-set(O):add(5+index,i)
    for index,O in enumerate(U):
        for i in set(range(t))-set(O):add(i,8+index)
        for d in range(5,8):add(d,8+index)
    add(5,11);add(11,8);add(7,12);add(12,9)
    F=(1<<n)-1
    @lru_cache(None)
    def suffix(I):
        if I==F:return 1
        return sum(suffix(I|(1<<i)) for i,p in enumerate(pre) if not I>>i&1 and p&I==p)
    fw=[0]*(F+1);fw[0]=1
    pairs=list(combinations(range(t),2)); count={e:0 for e in pairs}
    for I in range(F):
        if not fw[I]:continue
        for i,p in enumerate(pre):
            if I>>i&1 or p&I!=p:continue
            J=I|(1<<i);fw[J]+=fw[I]
            for a,b in pairs:
                if i==b and I>>a&1:count[a,b]+=fw[I]*suffix(J)
    assert fw[F]==suffix(0)
    print("fixture",fw[F],tuple(count.values()))
    assert any(fw[F]<3*v<2*fw[F] for v in count.values())

if __name__=='__main__':
    assert run(5,W5)=={'independent four':91,'certified':585}
    assert run(6,W6)=={'independent four':3181,'certified':2595}
    fixture()
