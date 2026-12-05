#!/usr/bin/env python3
from itertools import product
from functools import lru_cache
L=(0,2,1,3);R=(0,3,1,2);T=(0,1,3,2)
def fk(X,Y):
    Z={tuple(L[a]^R[b] for a,b in zip(x,y)) for x,y in product(X,Y)}
    return frozenset(Z|{tuple(T[a] for a in x) for x in Z})
def leaf(i,k):return frozenset({tuple(int(j==i) for j in range(k))})
def supp(X):return {i for i in range(len(next(iter(X)))) if any(z[i] for z in X)}
def closed(X):return {i for i in supp(X) if all(z[i] for z in X)}
def pure(X):
    return any(all(tuple(a^(d if j in (u,v) else 0) for j,a in enumerate(z)) in X
                   for z in X for d in (1,2)) for u in supp(X) for v in supp(X) if u<v)
def count_small(k):
    v=[leaf(i,k)for i in range(k)]
    ret={w:i for i,w in enumerate(v)}
    for i,x in enumerate(v):
        for y in v[:i+1]:
            z=fk(x,y)
            if z not in ret and not pure(z):
                v.append(z);ret[z]=(ret[x],ret[y])
    return ret
if __name__=="__main__":
    ret=count_small(3);assert len(ret)==70
    D=[(x,t) for x,t in ret.items() if len(supp(x))==3]
    mins={i:min(len(x) for x,t in D if len(closed(x))==i) for i in range(4)}
    print("exact proper3 minimum width by clean singleton count",mins,flush=True)
    a=min(D,key=lambda q: (len(closed(q[0])),len(q[0])))
    b=min(D,key=lambda q: (-(len(closed(q[0]))),len(q[0])))
    add=lambda t: tuple(map(add,t)) if not isinstance(t,int) else t+3
    Q=fk({w+(0,0,0) for w in a[0]},{(0,0,0)+w for w in b[0]})
    print("literal dirty-3 witness", (a[1],add(b[1])), len(Q),len(closed(Q)),pure(Q),flush=True)
    @lru_cache(None)
    def extend(x):
        d=closed(x)
        if not d:return []
        for j in sorted(d):
            y=fk(x,leaf(j,6))
            if len(y)>256 or pure(y):continue
            z=extend(y)
            if z is not None:return [j]+z
        return None
    # Optional independent shape search; no theorem relies on its exhaustion.
    import sys
    if len(sys.argv)==2:
        for (x,t),(y,u) in product(D,repeat=2):
            if len(x)*len(y)>128 or len(closed(x))+len(closed(y))>3:continue
            h=fk({w+(0,0,0) for w in x},{(0,0,0)+w for w in y})
            if pure(h):continue
            v=extend(h)
            if v is not None:
                print("zero-clean suffix candidate", (t,add(u)),len(h),v);break
        else: print("zero-clean suffix candidate absent within reported disjoint 3+3 mono extension class")
