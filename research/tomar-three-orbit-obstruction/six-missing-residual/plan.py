from itertools import combinations
from functools import lru_cache
from residual import OFF,comps,r
from pencil import is_pencil

CAP={1:1,2:16,3:216}

def geometry(L):
    """Exact DP over forced color components and at most degree-three matchings."""
    L=tuple(sorted(L))
    R=[[r(L,p,q) for q in range(13)] for p in range(13)]
    B={d:[sum(1<<p for p in range(13) if R[p][q]<=d) for q in range(13)] for d in range(1,4)}
    def target(l):
        tail=tuple(m for m in L if m!=l)
        tails=256 if any(is_pencil(x) for x in combinations(tail,4)) else 16
        C=comps(L,l); masks=[sum(1<<x for x in c) for c in C]; sky=sum(masks)
        own={q:i for i,c in enumerate(C) for q in c}
        Q=tuple(OFF[l])
        Ld=lambda j,A: 1 if A&B[1][j] else 2 if A&B[2][j] else 3 if A&B[3][j] else 4
        @lru_cache(None)
        def go(A):
            ds={j:Ld(j,A) for j in Q if not A>>j&1}
            if len(ds)<=3: return (1,(),len(ds))
            best=(16,(),len(ds)) if len(ds)<=7 and all(d<=2 for d in ds.values()) else None
            for j,d in ds.items():
                if d not in CAP:continue
                rest=go(A|masks[own[j]])
                if rest is None:continue
                k,s,n=rest
                prop=(k*CAP[d],((j,d,own[j]),*s),n)
                if best is None or prop<best:best=prop
            return best
        out=[]
        for i,c in enumerate(C):
            prop=go(masks[i])
            if prop is None:continue
            k,s,n=prop
            out.append((k*tails,k,tails,l,i,s,n,C))
        return out
    return min(o for l in L for o in target(l))

def census():
    from collections import Counter
    Ls={}
    for L in combinations(range(13),6):
        k,target,tail,l,i,s,n,cs=geometry(L)
        key=(k,target,tail,tuple(d for _,d,_ in s),n,len(cs[i]))
        Ls.setdefault(key,[]).append((L,l,i,s))
    return Ls
if __name__=="__main__":
    for k,v in sorted(census().items()): print(len(v),k,'example',v[0])
