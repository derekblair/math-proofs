"""Check upper-bound projected witnesses over Z[z]/(z²+z+1)."""
from collections import defaultdict
from itertools import combinations
from math import gcd
from pathlib import Path
import sys

def base(n):
    edges = ([(u, v) for u in range(3) for v in range(3, 6)] if n==6 else
             sorted((u, u^b) for u in range(8) for b in (1, 2, 4) if u < (u^b)))
    classes = [{u} for u in range(n)]
    chord = {}
    for u,v in edges:
        a,b=next(c for c in classes if u in c),next(c for c in classes if v in c)
        if a is b:
            chord[u,v]=len(chord)
        else:
            classes.remove(a); classes.remove(b); classes.append(a | b)
    return set(edges),chord

def rot(f,q):
    # Independent representation: multiplication by z acts by (x,y)->(-y,x-y).
    for _ in range(q):
        f=[(-y,x-y) for x,y in f]
    return f

def check(n,id,walk):
    edges,chord=bases[n]
    r=len(chord)
    assert len(walk)-1 in (4,8,16,32) and walk[0]==walk[-1]
    q=[(id//3**j)%3 for j in range(r)]
    state=(0,tuple([(0,0)] * r))
    states=[(walk[0],*state)]
    for u,v in zip(walk,walk[1:]):
        d=(min(u,v),max(u,v)); assert d in edges
        a,t=state
        if d in chord:
            j=chord[d]
            unit=[(0,0)]*r
            unit[j]=(1,0)
            if u>v:
                unit=rot([(-x,-y) for x,y in unit],(-q[j])%3)
                e=-q[j]
            else:
                e=q[j]
            inc=rot(unit,a)
            state=((a+e)%3,tuple((x+z,y+w) for (x,y),(z,w) in zip(t,inc)))
        states.append((v,*state))
    assert states[0]==states[-1] and len(set(states[:-1]))==len(states)-1
    forms=set()
    for (u,a,f),(v,b,g) in combinations(states[:-1],2):
        if (u,a)!=(v,b): continue
        h=tuple(t for (x,y),(z,w) in zip(f,g) for t in (x-z,y-w))
        g0=gcd(*h)
        assert g0>0
        direction=next(t for t in h if t)
        # ± normalization only: valid even if prime divides integer coefficients.
        forms.add(h if direction>0 else tuple(-t for t in h))
    bound=0
    for h in forms:
        ns=[x*x-x*y+y*y for x,y in zip(h[::2],h[1::2]) if x or y]
        bound=max(bound,gcd(*ns))
    return len(forms),bound

bases={n:base(n) for n in (6,8)}
seen=set()
stats=defaultdict(lambda:[0,0,0])
for line in Path(sys.argv[1] if len(sys.argv)>1 else 'witnesses.txt').read_text().splitlines():
    n,i,*walk=map(int,line.split())
    assert (n,i) not in seen
    seen.add((n,i))
    h,b=check(n,i,walk)
    row=stats[n,len(walk)-1]
    row[0]+=1
    row[1]=max(row[1],h)
    row[2]=max(row[2],b)
assert seen=={(n,i) for n in (6,8) for i in range(3**len(bases[n][1]))}
for k,r in sorted(stats.items()):
    print(*k,*r)
