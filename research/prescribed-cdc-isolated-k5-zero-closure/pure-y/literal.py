"""Independently find one ordinary-Lean scope literal for composition (0,0,4)."""
from itertools import combinations
import json
G=tuple(e for e in combinations(range(5),2) if e not in ((0,1),(0,2)))
def span(H):
    V={0}
    for h,(a,b) in zip(H,G):
        z=((h<<(2*a))^(h<<(2*b)))&255
        V.update(z^s for s in tuple(V))
    return len(V)==256
def solve(b,c,l):
    # The first three trunk shafts are short pure rare, all others h0.
    r=(1^b)^(2^c)^(3^l)
    if not r:return
    def f(i,h,W):
        if i==4:
            for p in (1,2,3):
                if p==b:continue
                for q in (1,2,3):
                    if q==c:continue
                    H=[t for x,t,y in W]+[p,p^b,q,q^c]
                    if span(H):return W,(p,p^b,q,q^c)
            return
        for t in (1,2,3):
            if t!=h:
                z=f(i+1,t^h,(*W,(h,t,t^h)))
                if z:return z
    x=f(0,l,())
    return ((b,c,l),*x,r) if x else None
if __name__=='__main__':
    for b in (2,3):
        for c in (1,3):
            for l in (1,2):
                z=solve(b,c,l)
                if z:
                    print(json.dumps(z,separators=(',',':')))
                    raise SystemExit(0)
    raise AssertionError('no independent fixture')
