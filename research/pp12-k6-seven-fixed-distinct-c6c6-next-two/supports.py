"""Exact unordered support-orbit count and affine parity rank for f=7."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations

V=range(6); E=list(combinations(V,2)); ix={e:i for i,e in enumerate(E)}
P=list(permutations(V))
def code(X):return sum(1<<ix[e] for e in X)
def move(m,p):
    return code(tuple(sorted((p[u],p[v]))) for i,(u,v) in enumerate(E) if m>>i&1)
def cycle_words(C):
    return [tuple(sorted((u,v))) for u,v in zip(C,C[1:]+C[:1])]
def comps(m):
    A={v:set() for v in V}
    for i,(u,v) in enumerate(E):
        if m>>i&1:A[u].add(v);A[v].add(u)
    L=[]
    while A:
        root=min(A); waiting=[root];done={root}
        for u in waiting:
            for v in A[u]:
                if v not in done:done.add(v);waiting.append(v)
        L.append(code({tuple(sorted((u,v))) for u in done for v in A[u]}))
        for u in done:del A[u]
    return tuple(sorted(L))

def data(A,B):
    L,R=comps(A),comps(B)
    eq=list(L+R)
    rhs=[x.bit_count()%2 for x in L]+[(x.bit_count()+(x&A).bit_count())%2 for x in R]
    basis={}; bad=False
    for a,b in zip(eq,rhs):
        while a and a.bit_length() in basis:
            z,y=basis[a.bit_length()];a^=z;b^=y
        if a:basis[a.bit_length()]=(a,b)
        elif b:bad=True
    # Independent literal star-normalized word census.
    star=sum(1<<ix[(0,v)] for v in range(1,6))
    count=sum(not z&star and all((z&m).bit_count()%2==r for m,r in zip(eq,rhs))
              for z in range(1<<15))
    phases=(1<<(len(L)+len(R)-2))
    if bad:
        assert count==0 and A==B and len(L)==2
        return (len(L),len(R),(A&B).bit_count(),None,0)
    assert count*phases==2**(10-len(basis)+len(L)+len(R)-2)
    assert count*phases==(512 if A==B else 256)
    return (len(L),len(R),(A&B).bit_count(),len(basis),count*phases)

F={code(C) for C in combinations(E,6) if [sum(v in e for e in C) for v in V]==[2]*6}
a=code(cycle_words(tuple(V)))
b=code(cycle_words((0,1,2))+cycle_words((3,4,5)))
assert F=={move(x,p) for p in P for x in (a,b)}
assert Counter(len(comps(x)) for x in F)=={1:60,2:10}
unvisited=set(combinations_with_replacement(sorted(F),2))
all_pairs=len(unvisited); rows=[]
while unvisited:
    a,b=min(unvisited)
    orb={tuple(sorted((move(a,p),move(b,p)))) for p in P}
    assert orb<=unvisited and 720%len(orb)==0
    unvisited-=orb
    if len(comps(a))>len(comps(b)):a,b=b,a
    rows.append((a,b,len(orb),data(a,b)))
assert sum(x[2] for x in rows)==all_pairs==2485
assert Counter((r[3][0],r[3][1],r[3][3] is None) for r in rows)=={
    (1,1,False):10,(1,2,False):3,(2,2,False):1,(2,2,True):1}
print('unordered support-pair classes',len(rows),'out of',all_pairs,'labeled pairs')
for i,(a,b,n,val) in enumerate(rows):
    print(i,a,b,n,720//n,*val)
