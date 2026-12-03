# Heuristic variant of pathgen.build (same tree format; native, Neon review pending): split on the undecided pair that
# occurs in the most candidate walks among those with the fewest undecided pairs.
from collections import Counter
from pathgen import key, leaves, lean
def build2(n,k,cands,A=frozenset(),F=()):
    Fs=set(F); live=[]
    for w in cands:
        ks=[key(w[i],w[i+1]) for i in range(len(w)-1)]
        if any(p in Fs for p in ks): continue
        und=[p for p in ks if p not in A]
        if not und: return ('wit',w)
        live.append(und)
    if len(F)>k: return ('cnt',)
    if not live: raise Exception('counterexample A=%s F=%s'%(sorted(A),F))
    m=min(len(u) for u in live)
    cnt=Counter(p for u in live for p in u)
    best=max((p for u in live if len(u)==m for p in u), key=lambda p:cnt[p])
    a,b=best
    return ('split',a,b,build2(n,k,cands,A|{(a,b)},F),build2(n,k,cands,A,F+((a,b),)))
