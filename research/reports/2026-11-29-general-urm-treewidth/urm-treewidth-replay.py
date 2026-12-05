#!/usr/bin/env python3
"""Reference implementation of rank/forest DP for uniquely restricted matching."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from random import Random


def elim_decomposition(n, edges, order):
    pos = {u:i for i,u in enumerate(order)}
    bag, children, owned = {None: ()}, defaultdict(list), defaultdict(list)
    adj = [set() for _ in range(n)]
    for u,v in edges:
        adj[u].add(v)
        adj[v].add(u)
        owned[min((u,v),key=pos.get)].append((u,v))
    for u in order:
        later = {v for v in adj[u] if pos[v] > pos[u]}
        bag[u] = tuple(sorted(later|{u}))
        children[min(later,key=pos.get) if later else None].append(u)
        for a,b in combinations(later,2):
            adj[a].add(b)
            adj[b].add(a)
    return bag,children,owned


def keep(tab,key,w):
    if key not in tab or tab[key][0] < w[0]:
        tab[key]=w


def kruskal(edges):
    roots={}
    def find(x):
        while x in roots:
            x=roots[x]
        return x
    chosen=[]
    for u,v,r,flag in sorted(edges,key=lambda e:e[2:],reverse=True):
        a,b=find(u),find(v)
        if a!=b:
            roots[a]=b
            chosen.append((u,v,r,flag))
        elif flag==0:
            return None
    return chosen


def compress(bag,vertices,edges, report_retained=False):
    """Input a forest; pruned vertices and suppressed path interiors are invisible."""
    adj=defaultdict(dict)
    for u,v,r,f in edges:
        assert v not in adj[u]
        adj[u][v]=adj[v][u]=(r,f)
    while True:
        x=next((x for x in list(adj) if x not in bag and len(adj[x])<=2),None)
        if x is None:
            break
        ns=list(adj[x].items())
        for u,_ in ns:
            del adj[u][x]
        del adj[x]
        if len(ns)==2:
            (u,a),(v,b)=ns
            assert v not in adj[u]
            adj[u][v]=adj[v][u]=min(a,b)
    ghost=sorted(set(adj)-set(bag))
    seg=[(u,v,*s) for u in adj for v,s in adj[u].items() if u<v]
    vals={r for r,f in vertices if r>=0}|{r for u,v,r,f in seg}
    shift={r:i for i,r in enumerate(sorted(vals))}
    verts=tuple((-1,0) if r<0 else (shift[r],f) for r,f in vertices)
    def rewrite(names):
        m=dict(zip(ghost,names))
        return tuple(sorted((min(m.get(u,u),m.get(v,v)),max(m.get(u,u),m.get(v,v)),shift[r],f)
                            for u,v,r,f in seg))
    edge_tuple=min(rewrite(order) for order in permutations(range(-len(ghost),0)))
    state=verts,edge_tuple
    return (state, vals) if report_retained else state


def ranks(verts,forest):
    return max([r for r,_ in verts]+[r for _,_,r,_ in forest],default=-1)+1


def step_align(src,dest,tab):
    bag=list(src)
    for x in sorted(set(src)-set(dest)):
        i=bag.index(x)
        del bag[i]
        out={}
        for (vv,ee),obj in tab.items():
            if vv[i][0]>=0 and vv[i][1]!=1:
                continue
            keep(out,compress(bag,vv[:i]+vv[i+1:],ee),obj)
        tab=out
    for x in sorted(set(dest)-set(src)):
        i=sum(y<x for y in bag)
        bag.insert(i,x)
        out={}
        for (vv,ee),obj in tab.items():
            keep(out,(vv[:i]+((-1,0),)+vv[i:],ee),obj)
            for j in range(2*ranks(vv,ee)+1):
                v=tuple((2*r+1,d) if r>=0 else (r,d) for r,d in vv)
                e=tuple((u,w,2*r+1,f) for u,w,r,f in ee)
                keep(out,compress(bag,v[:i]+((j,0),)+v[i:],e),obj)
        tab=out
    assert tuple(bag)==dest
    return tab


def introduce_edge(bag,table,e,weights):
    u,v=e
    i,j=bag.index(u),bag.index(v)
    out={}
    for (vv,ee),obj in table.items():
        ru,du=vv[i]
        rv,dv=vv[j]
        if min(ru,rv)<0:
            keep(out,(vv,ee),obj)
            continue
        ff=kruskal((*ee,(u,v,min(ru,rv),1)))
        if ff is not None:
            keep(out,compress(bag,vv,ff),obj)
        if ru==rv and du==dv==0:
            ff=kruskal((*ee,(u,v,ru,0)))
            if ff is not None:
                verts=list(vv)
                verts[i],verts[j]=(ru,1),(rv,1)
                keep(out,compress(bag,verts,ff),(obj[0]+weights[e],obj[1]|{e}))
    return out


@lru_cache(None)
def all_merges(na,nb):
    if na==0:
        return (((),tuple(range(nb))),)
    if nb==0:
        return ((tuple(range(na)),()),)
    ret=[]
    for x,y in all_merges(na-1,nb):
        ret.append(((0,)+tuple(i+1 for i in x),tuple(i+1 for i in y)))
    for x,y in all_merges(na,nb-1):
        ret.append((tuple(i+1 for i in x),(0,)+tuple(i+1 for i in y)))
    for x,y in all_merges(na-1,nb-1):
        ret.append(((0,)+tuple(i+1 for i in x),(0,)+tuple(i+1 for i in y)))
    return tuple(ret)


def join(bag,p,q):
    out={}
    for (va,ea),oa in p.items():
        for (vb,eb),ob in q.items():
            if any((a<0)!=(b<0) or da+db>1 for (a,da),(b,db) in zip(va,vb)):
                continue
            off=1+max((-v for e in ea for v in e[:2] if v<0),default=0)
            for a,b in all_merges(ranks(va,ea),ranks(vb,eb)):
                if any(x>=0 and a[x]!=b[y] for (x,_),(y,_) in zip(va,vb)):
                    continue
                result=kruskal([*( (u,v,a[r],f) for u,v,r,f in ea),
                                *( (u-off if u<0 else u,v-off if v<0 else v,b[r],f) for u,v,r,f in eb)])
                if result is not None:
                    vc=tuple((-1,0) if x<0 else (a[x],d+e)
                             for (x,d),(_,e) in zip(va,vb))
                    keep(out,compress(bag,vc,result),(oa[0]+ob[0],oa[1]|ob[1]))
    return out


def solve(n,weights,order):
    bag,ch,own=elim_decomposition(n,weights,order)
    tables={}
    leaf={((),()):(0,frozenset())}
    for u in [*order,None]:
        dest=bag[u]
        if ch[u]:
            tab=None
            for v in ch[u]:
                side=step_align(bag[v],dest,tables.pop(v))
                tab=side if tab is None else join(dest,tab,side)
        else:
            tab=step_align((),dest,leaf)
        for e in own[u]:
            tab=introduce_edge(dest,tab,e,weights)
        tables[u]=tab
    return tables[None][(),()]


def matchings(edges):
    edges=list(edges)
    def gen(i,active):
        if i==len(edges):
            yield frozenset()
        else:
            yield from gen(i+1,active)
            u,v=edges[i]
            if not ({u,v}&active):
                for rest in gen(i+1,active|{u,v}):
                    yield rest|{(u,v)}
    yield from gen(0,set())


def unique_matching(ee,m):
    active={v for e in m for v in e}
    def count(rs):
        if not rs:
            return 1
        u=min(rs)
        vlist=[v for v in rs-{u} if (min(u,v),max(u,v)) in ee]
        return sum(count(rs-{u,v}) for v in vlist)
    return count(active)==1


def test_case(n,ee,order,rng):
    w={e:rng.choice((-9,-1,0,1,3,1<<90)) for e in ee}
    o,selected=solve(n,w,order)
    assert unique_matching(w,selected) and o==sum(w[e] for e in selected)
    assert o==max(sum(w[e] for e in m) for m in matchings(w) if unique_matching(w,m))


def main():
    rr=Random(125448)
    trials=0
    for n in range(5):
        all_e=list(combinations(range(n),2))
        for mask in range(1<<len(all_e)):
            ee=[e for i,e in enumerate(all_e) if mask>>i&1]
            order=list(range(n))
            rr.shuffle(order)
            test_case(n,ee,order,rr)
            trials+=1
    for n in [5,6,7]:
        for _ in range(20):
            ee=[e for e in combinations(range(n),2) if rr.random()<0.27]
            order=list(range(n))
            rr.shuffle(order)
            test_case(n,ee,order,rr)
            trials+=1
    # Two triangles connected by a bridge: the bridge is a matching edge
    # and a genuinely nonbipartite example of Kotzig's certificate.
    test_case(6,[(0,1),(0,2),(1,2),(2,3),(3,4),(3,5),(4,5)],list(range(6)),rr)
    print(f'{trials+1} full tree-decomposition URM optimum checks vs literal matchings')


if __name__=='__main__':
    main()
