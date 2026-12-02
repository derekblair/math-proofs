"""Build a high-girth pair of cycles without changing their type word."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from collections import Counter
from random import Random
spec=spec_from_file_location('cycles',Path(__file__).resolve().parent.parent/
    'quartic-total-domination'/'replay-total-domination.py')
cycles=module_from_spec(spec); spec.loader.exec_module(cycles)
edges=cycles.cycle_edges
adj=cycles.adjacency
cycles_of=cycles.cycles_of
key=cycles.key

def clean(blue,red,types,g,lock):
    n=len(blue)
    vertices=list(range(n))
    room=1+4*sum(3**i for i in range(g))
    free={t:{v for v in vertices if types[v]==t and v not in lock} for t in set(types)}
    assert min(map(len,free.values()))>room
    word=tuple(types[x] for x in blue)
    lockpos={i:v for i,v in enumerate(blue) if v in lock}
    changed=Counter()
    while True:
        old=edges(blue)
        A=adj(red,old,n)
        for k in range(2,g):
            small=list(cycles_of(A,k))
            if small:break
        else:break
        Q=small[0]
        inc=Counter((x,t) for t,a,b in Q for x in (a,b))
        b=next(x for x in vertices if x not in lock and inc[x,0]==inc[x,1]==1)
        ball={b}; front={b}
        for _ in range(k+1):
            front={v for u in front for v,e in A[u]}-ball
            ball|=front
        c=min(free[types[b]]-ball)
        bi,ci=blue.index(b),blue.index(c)
        blue[bi],blue[ci]=blue[ci],blue[bi]
        new=edges(blue)
        assert len(old-new)==len(new-old)==4
        assert tuple(types[x] for x in blue)==word
        assert all(blue[i]==x for i,x in lockpos.items())
        after=adj(red,new,n)
        assert not any(any(cycles_of(after,l)) for l in range(2,k))
        assert sum(1 for _ in cycles_of(after,k))<len(small)
        changed[k]+=1
    assert not red&old
    return blue,A,changed

def construct(g,w):
    G=2*((g+2)//2)
    n=3*G*w
    assert G>=6 and w%2==0
    vertices=list(range(n))
    trip=[tuple(3*G*j+(j%2)+G*k for k in range(3)) for j in range(w)]
    lock={x for p in trip for x in p}
    red=edges(vertices)
    assert min((b-a)%n for a,b in zip(sorted(lock),sorted(lock)[1:]+sorted(lock)[:1]))>=g
    S=set()
    for j,(a,b,c) in enumerate(trip):
        L=3*G*j; U=L+3*G
        other=[v for v in range(L+1,U-1) if v%2==j%2 and v not in lock]
        assert len(other)>=G-1
        S.add(b);S.update(other[:G-1])
    assert len(S)==n//3 and all((v+1)%n not in S for v in S)
    assert all(set(p)&S=={p[1]} for p in trip)
    free={t:{v for v in vertices if (v in S)==t and v not in lock} for t in (True,False)}
    rng=Random(94203)
    o=sorted(free[True]);z=sorted(free[False]);rng.shuffle(o);rng.shuffle(z)
    triplets=[list(p) for p in trip]+[[z[2*i],v,z[2*i+1]] for i,v in enumerate(o)]
    rng.shuffle(triplets);blue=sum(triplets,[])
    assert sorted(blue)==vertices
    blue,A,changed=clean(blue,red,[v in S for v in vertices],g,lock)
    assert all({v for v,e in A[y] if e[0]}=={x,z}
               for x,y,z in trip)
    assert all({v,blue[(i-1)%n],blue[(i+1)%n]}&S for i,v in enumerate(blue))
    print('order',n,'minimum possible closed witness',len(S),'girth at least',g,
          'protected windows',w,'typed swaps',sorted(changed.items()))

def cover(g,r):
    rd=[0,1,2,3,4]
    bl=[0,2,4,1,3]
    n=len(rd)*r
    v=list(range(n))
    types=[i%len(rd) for i in v]
    rng=Random(4235)
    by={t:[i for i in v if types[i]==t] for t in rd}
    for k in by:rng.shuffle(by[k])
    blue=[by[t][i] for i in range(r) for t in bl]
    B,A,swaps=clean(blue,edges(v),types,g,set())
    base=adj(edges(rd),edges(bl),len(rd))
    for i,neighbors in enumerate(A):
        assert {(types[j],e[0]) for j,e in neighbors}=={(j,e[0]) for j,e in base[types[i]]}
    print('order',n,'colors both Hamilton, cover of K5 lifts',r,'girth at least',g,
          'typed swaps',sorted(swaps.items()))

if __name__=='__main__':
    construct(5,100)
    cover(5,486)
