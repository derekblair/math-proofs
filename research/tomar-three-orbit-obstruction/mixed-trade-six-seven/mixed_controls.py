from itertools import combinations
from orbits import permutations
from mixed_plan import geometry
from mixed import mixed
from controls import independent_classes,independent_full,normalized,realaug
from six_controls import shift_fixture
from negative_fixture import negative_fixture
from residual import edge,color

def orbits(k):
    S=set(combinations(range(13),k))
    perms=permutations()
    while S:
        L=min(S); seen={L}; Q=[L]; S.remove(L)
        for M in Q:
            for g,_ in perms:
                K=tuple(sorted(g[i] for i in M))
                if K not in seen:
                    seen.add(K);Q.append(K);S.remove(K)
        yield L,len(seen)

dicts={6:{468:4096,78:884736,936:55296,234:4096},
       7:{78:226492416,936:226492416,468:660451885056,234:48922361856}}
def compare(L,E,T,planted=None):
    C=independent_classes(L,E)
    ref,n=independent_full(L,E,C,max_nodes=100000)
    ref={frozenset(q) for q in ref}
    for mode in ("matching","direct"):
        audit={}
        A=list(mixed(L,E,T,abstract_control=T is None,audit=audit,mode=mode))
        assert len(A)==len(ref) and {normalized(x) for x in A}==ref
        print("compare",len(L), "triple-backed negative" if T is not None else "abstract",L,mode,len(A),n, audit,flush=True)
    if planted is not None: assert normalized(planted) in ref
    if T is not None: assert not ref

_,_,T,W=realaug()
EE={edge(a,b) for a,b in combinations(range(117),2) if color(a)!=color(b) and not(set(T[a])&set(T[b]))}
for k in (6,7):
    counts={}
    for L,sz in orbits(k):
        cap,target,tail,l,a,steps,n,C=geometry(L)
        counts[sz]=cap
        print("orbit",k,L,sz,cap,l,steps,flush=True)
        F=shift_fixture(L,max_nodes=40000)
        if F is not None:
            E,Z,_=F; compare(L,E,None,Z)
        else:print("bounded abstract planting attempt exhausted; no inference",L,flush=True)
        E=negative_fixture(L,EE,W)
        compare(L,E,T)
    assert counts==dicts[k],counts
print("PASS all eight geometry orbits and independent solver comparisons",flush=True)
