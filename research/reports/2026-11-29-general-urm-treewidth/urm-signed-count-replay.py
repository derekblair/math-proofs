#!/usr/bin/env python3
"""Exact signed-rank count of uniquely restricted matchings by cardinality."""
from collections import defaultdict
from importlib.machinery import SourceFileLoader
from itertools import combinations
from pathlib import Path
from random import Random

K=SourceFileLoader("urm_core",str(Path(__file__).with_name("urm-treewidth-replay.py"))).load_module()


def product(a,b):
    p=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            p[i+j]+=x*y
    return tuple(p)


def add(out,key,data,neg=False):
    w,pol=data
    if key in out and out[key][0]>w:
        return
    if key not in out or out[key][0]<w:
        out[key]=(w,[0]*len(pol))
    q=out[key][1]
    if len(q)<len(pol):
        q.extend([0]*(len(pol)-len(q)))
    for i,c in enumerate(pol):
        q[i]+= -c if neg else c


def emit(out,bag,v,e,prior,data,selected=False,edgeweight=0):
    key,seen=K.compress(bag,v,e,report_retained=True)
    assert seen<=prior
    w,pol=data
    add(out,key,(w+edgeweight,(0,*pol) if selected else pol), (len(prior-seen)+selected)%2==1)


def values(v,e):
    return {r for r,f in v if r>=0}|{r for u,w,r,f in e}


def align(src,dest,tab):
    bag=list(src)
    for u in sorted(set(src)-set(dest)):
        i=bag.index(u)
        del bag[i]
        out={}
        for (vv,ee),pol in tab.items():
            if vv[i][0]>=0 and vv[i][1]!=1:
                continue
            emit(out,bag,vv[:i]+vv[i+1:],ee,values(vv,ee),pol)
        tab=out
    for u in sorted(set(dest)-set(src)):
        i=sum(v<u for v in bag)
        bag.insert(i,u)
        out={}
        for (vv,ee),pol in tab.items():
            add(out,(vv[:i]+((-1,0),)+vv[i:],ee),pol)
            for j in range(2*K.ranks(vv,ee)+1):
                v=tuple((2*r+1,d) if r>=0 else (r,d) for r,d in vv)
                e=tuple((a,b,2*r+1,d) for a,b,r,d in ee)
                v=v[:i]+((j,0),)+v[i:]
                emit(out,bag,v,e,values(v,e),pol)
        tab=out
    assert tuple(bag)==dest
    return tab


def edge(bag,tab,u,v,required=False,forbidden=False,weight=0):
    i,j=bag.index(u),bag.index(v)
    out={}
    for (vv,ee),pol in tab.items():
        ru,du=vv[i]
        rv,dv=vv[j]
        if min(ru,rv)<0:
            if not required:
                add(out,(vv,ee),pol)
            continue
        ff=K.kruskal((*ee,(u,v,min(ru,rv),1)))
        if ff is not None and not required:
            emit(out,bag,vv,ff,values(vv,ee),pol)
        if ru==rv and du==dv==0 and not forbidden:
            ff=K.kruskal((*ee,(u,v,ru,0)))
            if ff is not None:
                nw=list(vv)
                nw[i],nw[j]=(ru,1),(rv,1)
                emit(out,bag,nw,ff,values(vv,ee),pol,selected=True,edgeweight=weight)
    return out


def bag_order(v):
    """Agreement on shared active ranks forces identical weak orders."""
    levels=sorted({r for r,_ in v if r>=0})
    index={r:i for i,r in enumerate(levels)}
    return tuple(index.get(r,-1) for r,_ in v),len(levels)


def join(bag,p,q):
    out={}
    by_order=defaultdict(list)
    for key,data in q.items():
        by_order[bag_order(key[0])].append((key,data))
    for (va,ea),oa in p.items():
        order=bag_order(va)
        for (vb,eb),ob in by_order.get(order,()):
            if any((a<0)!=(b<0) or da+db>1 for (a,da),(b,db) in zip(va,vb)):
                continue
            off=1+max((-v for e in ea for v in e[:2] if v<0),default=0)
            pc=oa[0]+ob[0],product(oa[1],ob[1])
            na,nb=K.ranks(va,ea),K.ranks(vb,eb)
            # With every level pinned on each side the only compatible
            # surjective interleaving identifies all corresponding levels.
            if na==nb==order[1]:
                ident=tuple(range(na))
                merges=((ident,ident),)
            else:
                merges=K.all_merges(na,nb)
            for a,b in merges:
                if any(x>=0 and a[x]!=b[y] for (x,_),(y,_) in zip(va,vb)):
                    continue
                ff=K.kruskal([*((u,v,a[r],f) for u,v,r,f in ea),
                              *((u-off if u<0 else u,v-off if v<0 else v,b[r],f)
                                for u,v,r,f in eb)])
                if ff is None:
                    continue
                vc=tuple((-1,0) if x<0 else (a[x],d+e)
                         for (x,d),(_,e) in zip(va,vb))
                emit(out,bag,vc,ff,set(a)|set(b),pc)
    return out


def optimum_count(n,es,order,required=(),forbidden=(),weights=None):
    required,forbidden=set(required),set(forbidden)
    weights={} if weights is None else weights
    if not required <= set(es) or (required&forbidden):
        return None,[0]*(n//2+1)
    bag,ch,own=K.elim_decomposition(n,es,order)
    tables={}
    leaf={((),()):(0,(1,))}
    for u in [*order,None]:
        dest=bag[u]
        if ch[u]:
            tab=None
            for v in ch[u]:
                side=align(bag[v],dest,tables.pop(v))
                tab=side if tab is None else join(dest,tab,side)
        else:
            tab=align((),dest,leaf)
        for a,b in own[u]:
            tab=edge(dest,tab,a,b,(a,b) in required,(a,b) in forbidden,weights.get((a,b),0))
        tables[u]=tab
    w,pol=tables[None].get(((),()),(None,()))
    assert all(a==0 for a in pol[n//2+1:])
    return w,(list(pol)+[0]*(n//2+1-len(pol)))[:n//2+1]


def count(n,es,order,required=(),forbidden=()):
    return optimum_count(n,es,order,required,forbidden)[1]


def unrank(n,es,order,size,k,weights=None):
    req,ban=set(),set()
    target,hist=optimum_count(n,es,order,weights=weights)
    if not 0<=k<hist[size]:
        raise IndexError
    for e in sorted(es):
        current,sub=optimum_count(n,es,order,required=req,forbidden=ban|{e},weights=weights)
        without=sub[size] if target==current else 0
        if k<without:
            ban.add(e)
        else:
            k-=without
            req.add(e)
    assert k==0 and len(req)==size
    return frozenset(req)


def check(n,es,rng):
    p=[0]*(n//2+1)
    for m in K.matchings(es):
        if K.unique_matching(es,m):
            p[len(m)]+=1
    order=list(range(n))
    rng.shuffle(order)
    assert count(n,es,order)==p, (n,es,order,p,count(n,es,order))
    return p


def main():
    rng=Random(114183)
    cases=0
    for n in range(5):
        all_e=list(combinations(range(n),2))
        for mask in range(1<<len(all_e)):
            check(n,[e for i,e in enumerate(all_e) if (mask>>i)&1],rng)
            cases+=1
    for n in [5,6,7]:
        for _ in range(20):
            check(n,[e for e in combinations(range(n),2) if rng.random()<0.23],rng)
            cases+=1
    assert check(6,[(0,1),(0,2),(1,2),(2,3),(3,4),(3,5),(4,5)],rng)[3]==1
    branches=0
    for _ in range(20):
        n=5; es=[e for e in combinations(range(n),2) if rng.random()<0.35]
        order=list(range(n)); rng.shuffle(order)
        good=[m for m in K.matchings(es) if K.unique_matching(es,m)]
        p=count(n,es,order)
        for j in range(n//2+1):
            q=sorted((m for m in good if len(m)==j),key=lambda m:tuple(e in m for e in sorted(es)))
            assert p[j]==len(q)
            for k,m in enumerate(q):
                assert unrank(n,es,order,j,k)==m
                branches+=1
    weighted=0
    for _ in range(32):
        n=rng.randrange(4,8)
        es=[e for e in combinations(range(n),2) if rng.random()<0.36]
        costs={e:rng.choice((-8,0,2,1<<100)) for e in es}
        order=list(range(n)); rng.shuffle(order)
        good=[m for m in K.matchings(es) if K.unique_matching(es,m)]
        score=lambda m:sum(costs[e] for e in m)
        best=max(map(score,good))
        target,h=optimum_count(n,es,order,weights=costs)
        assert target==best
        for j,c in enumerate(h):
            q=sorted((m for m in good if len(m)==j and score(m)==best),key=lambda m:tuple(e in m for e in sorted(es)))
            assert len(q)==c
            for k,m in enumerate(q):
                assert unrank(n,es,order,j,k,costs)==m
                weighted+=1
    print(f'{cases+1} entire signed-DP histograms and {branches} exact unrank queries matched literal matchings')
    print(f'32 signed binary-weight optimal histograms and {weighted} weighted optimum unrank queries passed')


if __name__=='__main__':
    main()
