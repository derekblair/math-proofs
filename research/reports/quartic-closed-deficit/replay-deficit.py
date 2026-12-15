"""Construct a protected-window graph and optionally audit a closed witness."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from random import Random
from collections import Counter
import json
from sys import argv
spec=spec_from_file_location('sibling', Path(__file__).resolve().parent.parent/
    'quartic-total-domination'/'replay-total-domination.py')
switch=module_from_spec(spec)
spec.loader.exec_module(switch)
cycle_edges=switch.cycle_edges
cycles_of=switch.cycles_of
key=switch.key
adjacency=switch.adjacency

def build(g,w):
    g0=2*((g+2)//2)
    assert g0>=g+1 and w%2==0
    width=3*g0
    n=width*w
    paths=[tuple(width*j+(j%2)+g0*k for k in range(3)) for j in range(w)]
    fix={key(u,v) for a,b,c in paths for u,v in ((a,b),(b,c))}
    assert n>4*(1+4*sum(3**i for i in range(g-1)))+len(fix)
    red=cycle_edges(list(range(n)))
    ends=[v for p in paths for v in p]
    assert all((y-x)%n>=g for x,y in zip(ends,ends[1:]+ends[:1]))
    assert not any(any(cycles_of(adjacency(red,fix,n),k)) for k in range(2,g))
    occupied=set(ends)
    free=[v for v in range(n) if v not in occupied]
    rng=Random(8814)
    order=[list(p) for p in paths]+[[v] for v in free]
    rng.shuffle(order);blue=sum(order,[])
    asw=Counter()
    while True:
        old=cycle_edges(blue)
        a=adjacency(red,old,n)
        for k in range(2,g):
            C=next(cycles_of(a,k),None)
            if C is not None:break
        else:break
        _,u,v=next(e for e in C if e[0] and e[1:] not in fix)
        i=blue.index(u)
        if blue[(i+1)%n]!=v:u,v=v,u;i=blue.index(u)
        forbidden={u,v}; shell={u,v}
        for _ in range(k-1):
            shell={j for x in shell for j,e in a[x]}-forbidden
            forbidden|=shell
        p=blue[i:]+blue[:i]
        j=next(j for j in range(2,n-1) if p[j] not in forbidden and
            p[j+1] not in forbidden and key(p[j],p[j+1]) not in fix)
        blue=[p[0],*p[1:j+1][::-1],*p[j+1:]]
        new=cycle_edges(blue)
        assert fix<=new and len(new-old)==len(old-new)==2
        E={(1,*e) for e in new-old}
        cur=adjacency(red,new,n)
        assert all(not any(E.intersection(Q) for Q in cycles_of(cur,l)) for l in range(2,k+1))
        asw[k]+=1
    assert not red&old and all({v for v,e in a[y] if e[0]}=={x,z}
                                for x,y,z in paths)
    print('order',n,'girth at least',g,'windows',w,'switches',sorted(asw.items()),
          'max possible size after phase constraint',(n-w)//2)
    return n,blue,paths

def audit(n,blue,p,S):
    assert all((v+1)%n not in S for v in S)
    assert all({x,blue[(i-1)%n],blue[(i+1)%n]}&S for i,x in enumerate(blue))
    pick=[min(set(y)&S) for y in p]
    assert all(x%2!=y%2 for x,y in zip(pick,pick[1:]+pick[:1]))
    ss=sorted(S)
    gaps=[(v-u)%n for u,v in zip(ss,ss[1:]+ss[:1])]
    # Split the ring of selected vertices into disjoint arcs between picks.
    steps=0;distance=0
    for a,b in zip(pick,pick[1:]+pick[:1]):
        arc=(b-a)%n
        used=[g for u,g in zip(ss,gaps) if (u-a)%n<arc]
        assert sum(used)==arc and arc%2==1 and arc>=2*len(used)+1
        steps+=len(used);distance+=arc
    assert distance==n and steps==len(S) and 2*len(S)+len(p)<=n
    print('exact closed witness of size', len(S), 'phase budget verified')

if __name__=='__main__':
    n,b,p=build(5,42)
    if len(argv)>1:
        audit(n,b,p,set(json.loads(Path(argv[1]).read_text())))
