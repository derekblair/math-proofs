#!/usr/bin/env python3
"""Deterministic small bipartite equality control avoiding lengths 4 and 8.

The unbounded theorem uses covers of the port quotient. This concrete
control instead switches unprotected half-edge pairings directly in the
expanded graph and audits the final graph literally.
"""
from collections import deque
from random import Random

def can_path(G, a, b, k, skipedge):
    seen = {a}
    def run(u, left):
        if left == 0:
            return u == b
        for v in G[u]:
            if (u == a and v == b and skipedge) or v in seen:
                continue
            seen.add(v)
            if run(v, left - 1):
                return True
            seen.remove(v)
        return False
    return run(a, k)

def all_cycles(G, k):
    for s in range(len(G)):
        P = [s]
        S = {s}
        def run(u):
            if len(P) == k:
                if s in G[u] and P[1] < P[-1]:
                    yield tuple(P)
                return
            for v in G[u]:
                if v > s and v not in S:
                    S.add(v)
                    P.append(v)
                    yield from run(v)
                    P.pop()
                    S.remove(v)
        yield from run(s)

def compose(q, rng):
    n = 27*q//4
    G = [set() for x in range(n)]
    Bgroup, Agroup = set(), set()
    def add(u, v):
        if v in G[u]:
            raise ValueError
        G[u].add(v)
        G[v].add(u)
    owner = 5*q
    b_hubs = q//4
    restB = []
    for i in range(q):
        for j in range(4):
            add(5*i+j, 5*i+j+1)
        add(owner+i, 5*i)
        add(owner+i, 5*i+4)
        sockets = [5*i+j for j in (0,2,4)]
        add(owner+(i-1)%q, sockets.pop(rng.randrange(3)))
        restB.extend(sockets)
    Bdst = list(range(owner, 6*q)) + [h for h in range(6*q, 6*q+b_hubs) for _ in range(4)]
    Adst = [h for h in range(6*q+b_hubs, n) for _ in range(4)]
    rng.shuffle(Bdst)
    rng.shuffle(Adst)
    for low, high in zip(restB, Bdst):
        add(low, high)
        Bgroup.add((high, low))
    for low, high in zip([5*i+j for i in range(q) for j in (1,3)], Adst):
        add(low, high)
        Agroup.add((high, low))
    return G, (Agroup, Bgroup)

def stable_switch(G, groups, r):
    bad = list(all_cycles(G, 4)) + list(all_cycles(G, 8))
    initial = len(bad)
    swaps = 0
    for P in bad:
        edges = list(zip(P, P[1:] + P[:1]))
        if any(v not in G[u] for u,v in edges):
            continue
        for u,v in edges:
            if v > u:
                u,v=v,u
            family = next((A for A in groups if (u,v) in A), None)
            if family is None:
                continue
            near = {u,v}
            layer = set(near)
            for _ in range(r):
                layer = set().union(*(G[z] for z in layer)) - near
                near |= layer
            for a,b in sorted(family):
                if a in near or b in near:
                    continue
                if any(can_path(G,a,b,k,True) for k in range(3,r,2)):
                    continue
                for x,y in ((u,v),(a,b)):
                    G[x].remove(y); G[y].remove(x)
                    family.remove((x,y))
                for x,y in ((u,b),(a,v)):
                    assert y not in G[x]
                    G[x].add(y); G[y].add(x)
                    family.add((x,y))
                swaps += 1
                break
            else:
                continue
            break
        else:
            return None
    return initial, swaps

def peel(G, start):
    d = list(map(len,G)); Q = deque([start]); d[start] = -1
    seen = 1
    while Q:
        u=Q.popleft()
        for v in G[u]:
            if d[v] >= 0:
                d[v] -= 1
                if d[v] < 3:
                    d[v] = -1
                    Q.append(v)
                    seen += 1
    return seen

def verify(G, q):
    n=len(G)
    assert n == 27*q//4
    assert all(len(G[i]) == 3 + (i>=5*q) for i in range(n))
    A = {5*i+j for i in range(q) for j in (0,2,4)} | set(range(6*q+q//4,n))
    assert all((i in A) != (j in A) for i,row in enumerate(G) for j in row)
    assert next(all_cycles(G,4),None) is None
    assert next(all_cycles(G,8),None) is None
    assert next(all_cycles(G,6),None) is not None
    assert all(peel(G,i)==n for i in range(n))
    assert 27*(5*q)==20*n

def main():
    rng=Random(239834)
    for q in (128,256,512,1024):
        for trial in range(64):
            try:
                G, groups=compose(q,rng)
            except ValueError:
                continue
            ans=stable_switch(G,groups,8)
            if ans is None:
                continue
            verify(G,q)
            print("order",len(G),"cubic",5*q,"initial short cycles",ans[0],"switches",ans[1],
                  "all vertex deletions cascade; C4=C8 absent")
            return
    raise AssertionError("no control found")

if __name__ == "__main__":
    main()
