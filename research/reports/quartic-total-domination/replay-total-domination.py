"""Two exact replays: the explicit diagnostic, then the bounded switch construction."""
import json
from collections import Counter, deque
from pathlib import Path
from random import Random

def key(a,b):
    return tuple(sorted((a,b)))

def cycle_edges(p):
    return {key(a,b) for a,b in zip(p,p[1:]+p[:1])}

def adjacency(red,blue,n):
    a=[[] for _ in range(n)]
    for color,C in enumerate((red,blue)):
        for u,v in C:
            e=(color,u,v)
            a[u].append((v,e))
            a[v].append((u,e))
    return a

def cycles_of(a, k):
    """All edge-labeled k-cycles, including color-parallel cycles at k=2."""
    for v in range(len(a)):
        def dfs(path,E):
            u=path[-1]
            if len(path)==k:
                for j,e in a[u]:
                    if j==v and e not in E and (path[1]<u or k==2 and E[0]<e):
                        yield E+[e]
            else:
                for j,e in a[u]:
                    if j>v and j not in path:
                        yield from dfs(path+[j],E+[e])
        yield from dfs([v],[])

def explicit():
    f=Path(__file__).with_name("order171.json")
    x=json.loads(f.read_text());r,b,w=x["red"],x["blue"],set(x["closed_witness"])
    n=len(r)
    assert sorted(b)==r==list(range(171))
    red,blue=map(cycle_edges,(r,b))
    assert not red&blue
    a=adjacency(red,blue,n)
    assert all(len({p for p,e in adj})==4 for adj in a)
    c=[sum(1 for _ in cycles_of(a,k)) for k in range(2,7)]
    assert c==[0,0,0,0,72] and all(not ({u,v}<=w) for u,v in red)
    assert all(v in w or any(e[0] and j in w for j,e in a[v]) for v in r)
    assert not all(any(e[0] and j in w for j,e in a[v]) for v in r)
    print("explicit order",n,"cycles by length 2..6",c,"closed witness size",len(w))

def construct(n,g,protected=()):
    R=list(range(n));red=cycle_edges(R)
    blue=R[:]; rng=Random(8031)
    rng.shuffle(blue)
    if protected:
        blue=list(protected)+[x for x in blue if x not in protected]
    fix={key(u,v) for u,v in zip(protected,protected[1:])}
    assert n>4*(1+4*sum(3**i for i in range(g-1)))+len(fix)
    assert not any(any(cycles_of(adjacency(red,fix,n),k)) for k in range(2,g))
    counts=Counter()
    while True:
        pre=cycle_edges(blue)
        a=adjacency(red,pre,n)
        for k in range(2,g):
            C=next(cycles_of(a,k),None)
            if C is not None:break
        else:
            assert not red&pre and fix<=pre
            print("switch construction",n,"girth at least",g,"protected",tuple(protected),
                  "switches by destroyed length",sorted(counts.items()))
            return
        _,u,v=next(e for e in C if e[0] and e[1:] not in fix)
        i=blue.index(u)
        if blue[(i+1)%n]!=v:u,v=v,u;i=blue.index(u)
        assert blue[(i+1)%n]==v
        forbidden={u,v}; active={u,v}
        for _ in range(k-1):
            active={j for x in active for j,e in a[x]}-forbidden
            forbidden |= active
        B=blue[i:]+blue[:i]
        j=next(j for j in range(2,n-1)
               if B[j] not in forbidden and B[j+1] not in forbidden and key(B[j],B[j+1]) not in fix)
        blue=[B[0],*B[1:j+1][::-1],*B[j+1:]]
        aft=cycle_edges(blue)
        assert len(pre-aft)==len(aft-pre)==2 and fix<=aft
        edges_new={(1,*e) for e in aft-pre}
        A=adjacency(red,aft,n)
        assert all(not any(edges_new.intersection(Q) for Q in cycles_of(A,k0)) for k0 in range(2,k+1))
        counts[k]+=1

if __name__=="__main__":
    explicit()
    construct(645,5)
    construct(648,5,(0,6,12))
