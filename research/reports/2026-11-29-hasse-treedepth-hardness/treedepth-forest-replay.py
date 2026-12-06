#!/usr/bin/env python3
"""Build both DAGs and independently check the compressed depth certificate."""
from collections import defaultdict, deque
from random import Random
from math import isqrt


def first_prime(L):
    for a in range(L+1, L*L):
        if a > 1 and all(a % b for b in range(2,isqrt(a)+1)):
            return a
    raise ValueError(L)


def ancestors(parent, v):
    out = set()
    while v is not None:
        if v in out:
            raise ValueError("cycle in proposed elimination forest")
        out.add(v)
        v = parent[v]
    return out


def build(n, edges, r, p, shrink):
    anchors = [('anchor',a) for a in range(r+4)]
    root = anchors[-1]
    arcs = set(zip(anchors, anchors[1:]))
    blocks = {}
    chain_arcs = set()
    for band in range(r+2):
        blocks['stick',band] = [('stick',band,j) for j in range(p-1)]
    for i in range(r):
        blocks['color',i] = [('color',i,j) for j in range(p-n//r)]
    for tag, count in [('vertex',n),('edge',len(edges))]:
        for v in range(count):
            blocks[tag,v] = [(tag,v,j) for j in range(p-1)]
    for (tag,v), L in blocks.items():
        band = v if tag in ('color','stick') else r if tag=='vertex' else r+1
        if not shrink:
            inner = set(zip(L,L[1:]))
            ins, outs = L[:1],L[-1:]
        elif tag=='stick':
            inner = set()
            ins = outs = L
        elif len(L)>1:
            inner = {(u,L[-1]) for u in L[:-1]}
            ins, outs = L[:-1],L[-1:]
        else:
            inner = set()
            ins = outs = L
        chain_arcs |= inner
        arcs.update(inner)
        arcs.update((anchors[band],u) for u in ins)
        arcs.update((u,anchors[band+1]) for u in outs)
    for v in range(n):
        for i in range(r):
            low, up = ('low',v,i),('up',v,i)
            arcs.update({(blocks['color',i][-1],low),(low,up),
                         (blocks['vertex',v][-1],up),(low,root),(up,root)})
    for e,(u,v) in enumerate(edges):
        for i in range(r):
            for j in range(r):
                a = ('petal',e,i,j)
                arcs.update({(blocks['edge',e][-1],a),(('up',u,i),a),
                             (('up',v,j),a),(a,root)})
                if i==j:
                    arcs.add((anchors[r+2],a))
    return arcs,blocks,chain_arcs,anchors


def forest(source, edges, r, blocks, anchors):
    p = {}
    def chain(xs, par):
        for x in xs:
            p[x] = par
            par = x
        return par
    head = chain(anchors+[blocks['color',i][-1] for i in range(r)],None)

    def visit(v):
        par = head if source[v] is None else ('up',source[v],r-1)
        Up = [('up',v,i) for i in range(r)]
        chain(Up,par)
        for i,x in enumerate(Up):
            p['low',v,i] = x
        top = blocks['vertex',v][-1]
        p[top] = Up[-1]
        for u in blocks['vertex',v][:-1]:
            p[u] = top
    for v in source:
        visit(v)
    for e,(u,v) in enumerate(edges):
        if u in ancestors(source,v):
            z = v
        else:
            assert v in ancestors(source,u)
            z = u
        top = blocks['edge',e][-1]
        p[top] = ('up',z,r-1)
        for w in blocks['edge',e][:-1]:
            p[w] = top
        for i in range(r):
            for j in range(r):
                p['petal',e,i,j] = top
    for (tag,v),L in blocks.items():
        if tag=='stick':
            for w in L:
                p[w] = head
        if tag=='color':
            for w in L[:-1]:
                p[w] = head
    return p


def descendants_and_height(arcs):
    degree = defaultdict(int)
    adj = defaultdict(list)
    nodes = {x for edge in arcs for x in edge}
    for x,y in arcs:
        adj[x].append(y)
        degree[y]+=1
    leaf = deque(x for x in nodes if degree[x]==0)
    rank = {x:1 for x in leaf}
    order = []
    while leaf:
        v = leaf.popleft()
        order.append(v)
        for w in adj[v]:
            rank[w] = max(rank.get(w,0), rank[v]+1)
            degree[w]-=1
            if degree[w]==0:
                leaf.append(w)
    assert len(order)==len(nodes)
    return nodes, max(rank.values()), order, adj


def verify_structure(source, edges, r, p):
    n=len(source)
    old,old_groups,old_inside,anchors = build(n,edges,r,p,False)
    new,groups,new_inside,_ = build(n,edges,r,p,True)
    parent=forest(source,edges,r,groups,anchors)
    nodes,height,_,_=descendants_and_height(new)
    assert nodes==set(parent)
    # Every Hasse edge of the reachability poset was present in the DAG.
    # Check containment for *all* generators, without assuming old/new Hasse graphs match.
    anc={v:ancestors(parent,v) for v in parent}
    assert all(x in anc[y] or y in anc[x] for x,y in new)
    d=max(len(ancestors(source,v)) for v in source)
    assert max(map(len,anc.values()))<=2*r+6+r*d
    assert height<=3*r+11
    def quotient(arcs,inside,mods):
        which={v:key for key,L in mods.items() for v in L}
        return {(which.get(u,u),which.get(v,v)) for u,v in arcs-inside}
    # Contract equal-size modules. All external paths also preserve the
    # uniform relation, since entry is at any minimal and exit at any maximal.
    assert {k:len(v) for k,v in old_groups.items()}=={k:len(v) for k,v in groups.items()}
    assert quotient(old,old_inside,old_groups)==quotient(new,new_inside,groups)
    return len(nodes)


def run():
    rng=Random(64512)
    fixtures=0
    biggest=0
    for r in (2,3,4):
        for t in range(1,4):
            n=r*t
            for z in range(6):
                src={i:(rng.randrange(i) if i and rng.randrange(2) else None)
                     for i in range(n)}
                edges=[(i,j) for j in src for i in ancestors(src,j)
                       if i!=j and rng.randrange(3)!=0]
                p=first_prime(2*r*n+r*r*len(edges))
                biggest=max(biggest,verify_structure(src,edges,r,p))
                fixtures+=1
    print(f"{fixtures} prime-range structural fixtures; largest {biggest:,} labels")


if __name__=='__main__':
    run()
