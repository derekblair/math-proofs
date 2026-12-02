from functools import lru_cache

def connected_label(adj):
    v=tuple(range(len(adj)))
    cells=tuple(tuple(x for x in v if adj[x].bit_count()==d) for d in sorted({x.bit_count() for x in adj}))
    def refine(cells):
        while True:
            masks=tuple(sum(1<<x for x in q) for q in cells)
            out=[]
            for group in cells:
                sig={}
                for x in group:
                    key=tuple((adj[x]&m).bit_count() for m in masks)
                    sig.setdefault(key,[]).append(x)
                out.extend(tuple(sig[s]) for s in sorted(sig))
            if len(out)==len(cells):return tuple(out)
            cells=tuple(out)
    def go(cells):
        cells=refine(cells)
        cand=[(len(c),i) for i,c in enumerate(cells) if len(c)>1]
        if not cand:
            p=[x for (x,) in cells]
            return tuple(sum(1<<j for j,y in enumerate(p) if adj[x]>>y&1) for x in p)
        i=min(cand)[1]
        q=cells[i]
        best=None;reps=[]
        for x in q:
            if any((adj[x]^adj[y])&~((1<<x)|(1<<y))==0 for y in reps):continue
            reps.append(x)
            g=go(cells[:i]+((x,),tuple(y for y in q if y!=x))+cells[i+1:])
            if best is None or g<best:best=g
        return best
    return go(cells)

def canonical(a):
    n=len(a)
    left=set(range(n)); parts=[]
    while left:
        u=min(left); left.remove(u); piece=[u]
        for v in piece:
            U={q for q in left if a[v]>>q&1}
            piece+=sorted(U);left-=U
        parts.append(connected_label(tuple(sum(1<<j for j,w in enumerate(piece) if a[v]>>w&1) for v in piece)))
    t=0; result=[]
    for b in sorted(parts,key=lambda x:(len(x),x)):
        result.extend(z<<t for z in b);t+=len(b)
    return tuple(result)
