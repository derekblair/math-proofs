"""Independent scalar semantics. No FMM or high-degree key emitter in this control."""
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import combinations, product
from functools import lru_cache

def graph(n,edges):
    G=[set() for _ in range(n)]
    for a,b in edges:
        assert a!=b and b not in G[a]
        G[a].add(b);G[b].add(a)
    return tuple(tuple(sorted(s)) for s in G)
def ring(n):return graph(n,[(i,(i+1)%n) for i in range(n)])
def dihedral(n,S):return graph(2*n,[(i,n+(i+j)%n) for i in range(n) for j in S])

@lru_cache(None)
def paths(G,o,l,avoid):
    R=[]
    def go(p):
        if len(p)==l+1:
            R.append(p);return
        for v in G[p[-1]]:
            if (not avoid or v!=o) and (len(p)==1 or v!=p[-2]):
                go(p+(v,))
    go((o,));return R

@lru_cache(None)
def arcs(G,o,l):
    return [p for p in paths(G,o,l,False) if p[-1]==o and o not in p[1:-1]]

def pure_words(G,o,h):
    return [p[:-1] for p in paths(G,o,h,False) if p[-1]==o and p[1]!=p[-2]]

def only_seam(a,b):return a[-2]!=b[1]

def blocks(row,g):
    l=(g+1)//2
    return [row[j:j+l] for j in range(0,len(row),l)]

@lru_cache(None)
def feat(p,t):
    return {min(w,w[::-1]) for i in range(len(p)-t+1) for w in [p[i:i+t]]}

def partial_factor(B,u,z):
    """Independently evaluate one sparse common-subpath product slot."""
    ell=len(set.intersection(*(set(p) for p in B)))
    S=Fraction(1)
    for j in range(1,min(map(len,B))+1):
        matches=len(set.intersection(*(feat(p,j) for p in B)))
        assert matches==max(ell-j+1,0),(B,j,matches,ell)
        def F(l):return Fraction(0) if l<0 else Fraction(z)**(u*l)-1
        S+=matches*(F(j)-2*F(j-1)+F(j-2))
    assert S==Fraction(z)**(u*ell)
    return S

def contribution(rows,g,stats):
    Q=[(i,p) for i,r in enumerate(rows) for p in blocks(r,g)]
    P=[p for i,p in Q]
    assert sum(map(len,P))==sum(map(len,rows))
    assert all(len(set(p))==len(p) and 2*(len(p)-1)<g for p in P)
    hist=Counter(x for r in rows for x in r)
    q=sum(n>=2 for n in hist.values())
    assert max(hist.values())<=3
    m=0
    for k,u in [(2,1),(3,-2)]:
        for B in combinations(Q,k):
            i,S=zip(*B); ell=len(set.intersection(*(set(p) for p in S)))
            if ell and k==3:
                stats['three slot hits']+=1
                if len(set(i))==3:stats['three-role slot hits']+=1
            m+=u*ell
            token=(u,S)
            if token not in seen:
                assert partial_factor(S,u,2)==Fraction(2)**(u*ell)
                seen.add(token)
    assert m==q and q>0
    return q

def two(G,o,a,b):
    ds=defaultdict(list)
    for p in paths(G,o,b//2,True):ds[p[-1]].append(p)
    for C in paths(G,o,(b+1)//2,True):
        for B in ds[C[-1]]:
            if B[-2]==C[-2]:continue
            for A in arcs(G,o,a):
                # A -> B, and reverse-C -> A at start.
                if A[-2]==B[1] or C[1]==A[1]:continue
                yield A[:-1],B[:-1],C[:0:-1]

def three(G,o,a,b,c):
    for A,B,C in product(arcs(G,o,a),arcs(G,o,b),arcs(G,o,c)):
        if only_seam(A,B) and only_seam(B,C) and only_seam(C,A):
            yield A[:-1],B[:-1],C[:-1]

def solve(G,g,h,label):
    # A direct enumerator establishes the target repeated-root sets,
    # not just the final correction scalar.
    assert all(not pure_words(G,o,j) for o in range(len(G)) for j in range(3,g))
    stats=Counter(); M=Fraction(0);simple=0;trace=0
    for o in range(len(G)):
        O=pure_words(G,o,h);trace+=len(O)
        simple+=sum(len(set(w))==h for w in O)
        expect={w for w in O if w.count(o)>=2};actual=set()
        for a in range(g,h//2+1):
            b=h-a
            for R in two(G,o,a,b):
                W=sum(R,())
                q=contribution(R,g,stats)
                assert W.count(o)==2 and W not in actual
                actual.add(W)
                stats['two roots']+=1
                if len(R[1])!=len(set(R[1])) or len(R[2])!=len(set(R[2])):
                    stats['nonsimple half']+=1
                if a<b:
                    W2=W[a:]+W[:a]
                    assert W2 not in actual
                    actual.add(W2)
                M+=Fraction(1+(a<b),2*q)
        for a in range(g,h-2*g+1):
            for b in range(g,h-a-g+1):
                c=h-a-b
                for R in three(G,o,a,b,c):
                    W=sum(R,())
                    q=contribution(R,g,stats)
                    assert W.count(o)==3 and W not in actual
                    actual.add(W);stats['three roots']+=1
                    M+=Fraction(1,3*q)
        assert expect==actual,(label,o,len(expect),len(actual))
    assert trace-h*M==simple and simple%(2*h)==0
    print(label,'g/h',g,h,'trace',trace,'nonsimple',trace-simple,
          'unoriented',simple//(2*h),dict(sorted(stats.items())),flush=True)
    return stats

seen=set()
fixtures=[
 ('periodic triangle',ring(3),3,9),
 ('periodic square',ring(4),4,12),
 ('three-petal bouquet',graph(7,[(0,1),(1,2),(2,0),(0,3),(3,4),(4,0),(0,5),(5,6),(6,0)]),3,9),
 ('triple-cross-role diamond',graph(6,[(0,1),(0,2),(1,2),(0,3),(1,3),(0,4),(4,5),(5,0)]),3,9),
 ('nonsimple half',graph(8,[(0,1),(1,2),(2,0),(0,3),(3,4),(4,5),(5,0),(3,6),(6,7),(7,3)]),3,10),
 ('nonperiodic mixed cubic',graph(10,[(i,(i+1)%10) for i in range(10)]+[(0,5),(1,3),(2,6),(4,8),(7,9)]),3,10),
 ('dihedral-six',dihedral(6,(0,1,3)),4,12),
 ('dihedral-eight',dihedral(8,(0,1,4)),4,14),
]
S=Counter()
for label,G,g,h in fixtures:S.update(solve(G,g,h,label))
assert S['nonsimple half'] and S['three-role slot hits'] and S['three roots'] and S['two roots']
# A necessary endpoint restriction: at h=4g an m=4 vertex violates the cubic-visit formula.
q=4
assert q*(q-1)//2-2*q*(q-1)*(q-2)//6==-2
print('PASS',len(fixtures),'exact brute fixtures:',dict(sorted(S.items())),len(seen),'distinct rational moment checks')

# New sensitivity seam: enumerate all edited raw NB halves, including
# those that are not simple. The anchored generator is independent of
# the per-root reference recurrence above.
def edge_set(G):
    return {(u,v) for u,N in enumerate(G) for v in N if u<v}

def anchored(G,e,l):
    for u,v in (e,e[::-1]):
        for x in range(l):
            for a,b in product(paths(G,u,x,False), paths(G,v,l-1-x,False)):
                if (x and a[1]==v) or (l-1-x and b[1]==u):continue
                w=a[::-1]+b
                if w[0] not in w[1:]:yield w

half_deltas=repeating=0
for H,removed,added,g,h in [
    (dihedral(6,(0,1,3)), {(0,6)},set(),4,14),
    (dihedral(8,(0,1,4)), {(0,8),(1,9)}, {(0,1)},3,11),
    (dihedral(8,(0,1,4)), {(0,8)},set(),4,15),
]:
    E=edge_set(H); G=graph(len(H),sorted((E-removed)|added))
    assert not any(pure_words(X,o,l) for X in (H,G) for o in range(len(H)) for l in range(3,g))
    for a in range(g,h//2+1):
        b=h-a
        for l in (b//2,(b+1)//2):
            X={p for o in range(len(H)) for p in paths(H,o,l,True)}
            Y={p for o in range(len(G)) for p in paths(G,o,l,True)}
            D={p for e in removed for p in anchored(H,e,l)}
            A={p for e in added for p in anchored(G,e,l)}
            assert D==X-Y and A==Y-X
            half_deltas+=len(D)+len(A)
            repeating+=sum(len(set(p))<len(p) for p in A|D)
assert repeating
print('PASS raw-half edit ledger',half_deltas,'signed records including',repeating,'nonsimple initial-root-avoiding walks')
