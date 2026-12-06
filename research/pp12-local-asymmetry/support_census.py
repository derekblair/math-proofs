"""Exact support parity for three swapped pairs on six block vertices."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache

V = tuple(range(6))
E = tuple(combinations(V, 2))
edge = {e: 1 << i for i, e in enumerate(E)}
STARMASK = sum(edge[0,j] for j in V[1:])
WORDS = [x for x in range(1 << len(E)) if not (x & STARMASK)]
assert len(WORDS) == 1024

def mask(es):
    return sum(edge[tuple(sorted(e))] for e in es)

def circle(vals):
    return list(zip(vals, vals[1:]+vals[:1]))

SUPPORTS = {mask(es) for es in combinations(E,6)
            if all(sum(v in e for e in es)==2 for v in V)}
PERMS = tuple(permutations(V))

def move(m,p):
    return mask((p[u],p[v]) for i,(u,v) in enumerate(E) if m>>i&1)

cycle = mask(circle(V))
split = mask(circle(V[:3])+circle(V[3:]))
assert len(SUPPORTS) == 70
assert SUPPORTS == {move(m,p) for p in PERMS for m in (cycle,split)}
MOVES = {m: tuple(move(m,p) for p in PERMS) for m in SUPPORTS}

@lru_cache(None)
def components(m):
    adj = {v: [] for v in V}
    for i,(a,b) in enumerate(E):
        if m>>i&1: adj[a].append(b); adj[b].append(a)
    seen = set()
    out = []
    for root in V:
        if root in seen: continue
        reached = {root}
        queue = [root]
        for a in queue:
            for b in adj[a]:
                if b not in reached: queue.append(b); reached.add(b)
        seen |= reached
        out.append(mask((a,b) for a,b in E if a in reached and m&edge[a,b]))
    assert sum(out)==m
    return tuple(out)

def check(triple):
    # Capacity first: a moved pair consumes one of just two alignments.
    m = list((i,x) for i,s in enumerate(triple) for x in components(s))
    if any(a&b&c for a,b,c in combinations(triple,3)):
        return ('capacity',len(m),0,0,0)

    # Proof method: connect component rows across repeated block edges.
    # A row with a singly used edge is anchored and cannot belong to
    # a dependence. Each unanchored connected component is one dependence.
    adj = [set() for item in m]
    anchor = set()
    for i in range(len(E)):
        ids = [j for j,(_,x) in enumerate(m) if x>>i&1]
        if len(ids)==1: anchor.add(ids[0])
        if len(ids)==2:
            p,q=ids; adj[p].add(q); adj[q].add(p)
    closed = []
    seen=set()
    for j in range(len(m)):
        if j in seen: continue
        reach={j}; q=[j]
        for w in q:
            for u in adj[w]-reach: reach.add(u); q.append(u)
        seen |= reach
        if not (reach & anchor):
            union=0
            for w in reach: union |= m[w][1]
            closed.append(union.bit_count())
    graph_rank = len(m)-len(closed)
    consistent = all(n%2==0 for n in closed)

    # Separate affine elimination and literal normalized-word census.
    rows=[]
    used=0
    for s in triple:
        rows.extend((x, (x.bit_count()+(x&used).bit_count())%2)
                    for x in components(s))
        used |= s
    basis={}
    conflict=False
    for x,r in rows:
        while x and x.bit_length() in basis:
            y,s=basis[x.bit_length()]; x^=y; r^=s
        if x: basis[x.bit_length()]=(x,r)
        elif r: conflict=True
    assert len(basis)==graph_rank and conflict== (not consistent)
    word_count=sum(all((word&x).bit_count()%2==r for x,r in rows) for word in WORDS)
    phase_count=1 << (len(m)-4)
    if not consistent:
        assert not word_count
        return ('parity',len(m),len(closed),len(basis),0)
    assert word_count * phase_count == 1 << (6+len(closed))
    return ('viable',len(m),len(closed),len(basis),word_count*phase_count)

remaining=set(combinations_with_replacement(sorted(SUPPORTS),4))
total=len(remaining)
assert total==1088430
classes=Counter()
labeled=Counter()
rows=[]
for t in combinations_with_replacement(sorted(SUPPORTS),4):
    if t not in remaining: continue
    orbit={tuple(sorted(ms)) for ms in zip(*(MOVES[x] for x in t))}
    assert orbit<=remaining and 720%len(orbit)==0
    remaining-=orbit
    rec=check(t)
    classes[rec]+=1
    labeled[rec]+=len(orbit)
    rows.append((t,len(orbit),rec))

def burnside_count():
    # An invariant multiset has constant multiplicity on each permutation
    # cycle of support masks; its generating function has one factor per cycle.
    count=0
    for i in range(len(PERMS)):
        unseen=set(SUPPORTS)
        coeff=[1,0,0,0,0]
        while unseen:
            x=next(iter(unseen)); nx=x; k=0
            while nx in unseen:
                unseen.remove(nx); k+=1
                nx=MOVES[nx][i]
            assert nx==x
            for j in range(k,5): coeff[j]+=coeff[j-k]
        count+=coeff[4]
    assert count%len(PERMS)==0
    return count//len(PERMS)

if __name__=='__main__':
    assert not remaining and sum(labeled.values())==total
    assert len(rows)==burnside_count()
    print('matching support quadruples: unordered labeled', total, 'orbits',len(rows))
    for k,n in sorted(classes.items()): print(*k,'orbit-count',n,'labeled-count',labeled[k])
    print('--- representatives ---')
    for t,orb,k in rows: print(*t,orb,*k)
