"""Literal graph enumeration of the two-length parallel overlap obstruction."""
from collections import Counter
import sys

def make(L):
    assert L>=7 and L%2==1
    m=(L-1)//2
    G=[set() for _ in range(4)]
    def path(x,y,k):
        P=[x]+list(range(len(G),len(G)+k-1))+[y]
        G.extend(set() for _ in range(k-1))
        for a,b in zip(P,P[1:]):
            assert a!=b and b not in G[a]
            G[a].add(b);G[b].add(a)
        return tuple(P)
    # Core labels: a=0,b=1,c=2,d=3.
    ab=path(0,1,1); cd=path(2,3,2)
    ac=[path(0,2,m-1) for _ in range(2)]
    bd=[path(1,3,m-1) for _ in range(2)]
    return G,ab,cd,ac,bd

def cycles(G):
    """All simple cycles modulo reversal and rotation; DFS in literal graph."""
    for start in range(len(G)):
        seen={start}; route=[start]
        def search():
            v=route[-1]
            for w in G[v]:
                if w==start:
                    if len(route)>=3 and route[1]<route[-1]:
                        yield tuple(route)
                elif w>start and w not in seen:
                    route.append(w);seen.add(w)
                    yield from search()
                    seen.remove(w);route.pop()
        yield from search()

def path_edges(P):
    return {tuple(sorted(e)) for e in zip(P,P[1:])}

def cycle_edges(C):
    return path_edges(C+(C[0],))

for L in (tuple(map(int,sys.argv[1:])) if len(sys.argv)>1
          else (7,9,17,33,65,129,257)):
    A,ab,cd,ac,bd=make(L)
    assert len(A)==2*L-5 and sum(map(len,A))//2==2*L-3
    assert Counter(map(len,A))=={2:2*L-9,3:4}
    literal=list(cycles(A))
    h=Counter(map(len,literal))
    assert h=={L-3:2,L:4}
    all_c={frozenset(cycle_edges(C)) for C in literal}
    common=path_edges(ab)|path_edges(cd)
    def wt(i):
        return frozenset(common|path_edges(ac[i])|path_edges(bd[i]))
    C0,C1=wt(0),wt(1)
    assert C0 in all_c and C1 in all_c and C0&C1==common
    for v in ab:
        u0=[e for e in C0 if v in e and e not in common]
        u1=[e for e in C1 if v in e and e not in common]
        assert len(u0)==len(u1)==1 and u0!=u1
    assert set().union(*(cycle_edges(C) for C in literal if len(C)==L))=={
        (x,y) for x in range(len(A)) for y in A[x] if x<y}
    if L>=9 and (L-1)&(L-2)==0:
        assert all(k&(k-1) for k in h)
    print(f'L={L} n={len(A)} m={sum(map(len,A))//2} cycles={dict(sorted(h.items()))}; opposite witnesses legal')

# Check every six-branch L=9 equality core in the radius refinement.
def matchings(vertices):
    if not vertices:
        yield ()
        return
    a=vertices[0]
    for b in vertices[1:]:
        if a//2==b//2:continue
        for M in matchings(tuple(x for x in vertices if x not in (a,b))):
            yield ((a,b),)+M

G6=((0,1),(2,3),(4,5))
short_counts=Counter()
for red in matchings(tuple(range(6))):
    for blue in matchings(tuple(range(6))):
        H=[set() for _ in range(6)]
        for x,y in G6:H[x].add(y);H[y].add(x)
        for x,y in red+blue:
            a=len(H);H.append({x,y});H[x].add(a);H[y].add(a)
        C=list(cycles(H))
        g=min(map(len,C))
        short_counts[g]+=1
        if g>=6:
            for a,b in G6:
                assert any(len(P)==6 and (a in P or b in P) for P in C)
print('six-branch equality cores at L=9, by literal girth:',dict(sorted(short_counts.items())))
