# Certificate generator for K4D10S.PathCert (native, Neon review pending).
# build(n, k, cands): cands = list of acceptable vertex lists w (the Python mirror of the Lean `ok`). Returns a tree
# ('wit', w) | ('cnt',) | ('split', a, b, l, r) such that pchk accepts it, or raises if some graph with <= k non-edges
# has no acceptable walk (counterexample).
import itertools
def key(x,y): return (min(x,y),max(x,y))
def build(n,k,cands,A=frozenset(),F=()):
    Fs=set(F)
    best=None
    for w in cands:
        ks=[key(w[i],w[i+1]) for i in range(len(w)-1)]
        if any(p in Fs for p in ks): continue
        und=[p for p in ks if p not in A]
        if not und: return ('wit',w)
        if best is None or len(und)<len(best): best=und
    if len(F)>k: return ('cnt',)
    if best is None: raise Exception('counterexample A=%s F=%s'%(sorted(A),F))
    a,b=best[0]
    return ('split',a,b,build(n,k,cands,A|{(a,b)},F),build(n,k,cands,A,F+((a,b),)))
def leaves(t): return 1 if t[0]!='split' else leaves(t[3])+leaves(t[4])
def lean(t):
    if t[0]=='wit': return '(.wit [%s])'%', '.join(map(str,t[1]))
    if t[0]=='cnt': return '.cnt'
    return '(.split %d %d %s %s)'%(t[1],t[2],lean(t[3]),lean(t[4]))
