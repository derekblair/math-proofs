#!/usr/bin/env python3
"""Independent literal proper colorings vs synthetic parity matching."""
from collections import defaultdict
from functools import lru_cache
from itertools import product
from random import Random


class Shape:
    def __init__(self, u, r, z):
        self.labels = {}
        self.by = defaultdict(list)
        self.edges = []
        self.n = 1
        self.u = self.add(u, 0, 0)
        self.r = self.add(r, 0, 1)
        self.s = self.add(z, 0, 2)

    def add(self, t, parent, side):
        a = self.n
        self.n += 1
        j = len(self.edges)
        self.edges.append((parent, a))
        self.by[parent].append((a, j))
        if isinstance(t, int):
            self.labels[a] = (t, side)
        else:
            x,y = t
            self.add(x, a, side)
            self.add(y, a, side)
        return a,j

    def physical(self, ptr, stem=1):
        x,p = ptr
        if x in self.labels:
            yield ([(self.labels[x][0],stem)],(1<<p if stem&2 else 0))
            return
        a,b = self.by[x]
        e,f = [q for q in [1,2,3] if q!=stem]
        for c,d in [(e,f),(f,e)]:
            for (u,s),(v,t) in product(self.physical(a,c),self.physical(b,d)):
                yield (u+v, s|t|(1<<p if stem&2 else 0))

    def rooted_masks(self):
        high=[]
        for payload,s in self.physical(self.u):
            p=0
            for m,c in payload:
                p^=(c>>1)<<m
            high.append((p,s))
        low=set()
        for payload,_ in self.physical(self.r):
            v=0
            for m,c in payload:
                v^=(c&1)<<m
            low.add(v)
        return high,low

    def path(self, u,v):
        E=defaultdict(list)
        for i,(a,b) in enumerate(self.edges):
            E[a].append((b,i))
            E[b].append((a,i))
        def dfs(x,p):
            if x==v:return 0
            for y,e in E[x]:
                if y!=p:
                    a=dfs(y,x)
                    if a is not None:return a|1<<e
            return None
        return dfs(u,-1)


def perfect(graph, banned_vertices):
    @lru_cache(None)
    def find(S):
        if not S:return True
        a=S
        best=-1
        score=10
        while a:
            v=(a&-a).bit_length()-1
            a&=a-1
            z=(graph[v]&S).bit_count()
            if z<score:
                best,score=v,z
                if z==0:return False
        more=graph[best]&S
        S^=1<<best
        while more:
            p=more&-more
            more^=p
            if find(S^p):return True
        return False
    allowed=((1<<len(graph))-1)^banned_vertices
    return not (allowed.bit_count()&1) and find(allowed)


def combined(T,k,b,z,split,path=0):
    # Separate x=0 across the two descriptions only for the first test.
    masks=defaultdict(list)
    for v,(m,side) in T.labels.items():
        masks[k if split and m==0 and side==1 else m].append(v)
    wanted=b^(1<<z)^((1<<0)|(1<<k) if split else 0)
    G=[0]*T.n
    def add(a,v):
        assert a!=v and not G[a]>>v&1
        G[a]|=1<<v
        G[v]|=1<<a
    def fresh():
        p=len(G);G.append(0);return p
    for i,(a,v) in enumerate(T.edges):
        if not path>>i&1:
            add(a,v)
    for g,ports in masks.items():
        last=None
        for j,p in enumerate(ports):
            a,v=fresh(),fresh()
            add(a,v);add(p,a);add(p,v)
            if last is not None:add(last,a)
            elif wanted>>g&1:add(fresh(),a)
            last=v
    assert all(x.bit_count()<=3 for x in G)
    # Matching includes junction → twig; consume those positions.
    return perfect(G,(1<<T.u[0])|1)


def random_tree(rng, labels):
    pending=list(labels)
    while len(pending)>1:
        a=pending.pop(rng.randrange(len(pending)))
        b=pending.pop(rng.randrange(len(pending)))
        pending.append((a,b))
    return pending[0]


def main():
    r=Random(963201)
    N=[0,0];Y=[0,0]
    for t in range(93):
        k=3+t%4
        n=k+1+t%4
        z=1+r.randrange(k-1)
        U=random_tree(r,list(range(k))+r.choices(range(k),k=n-k))
        R=random_tree(r,list(range(k))+r.choices(range(k),k=(t//4)%3))
        S=Shape(U,R,z)
        A,B=S.rooted_masks()
        pairs=[(u,v) for u,(a,h) in S.labels.items() for v,(c,g) in S.labels.items() if a==0 and c!=0 and h==g==0]
        assert pairs
        for b in range(0,1<<k,2):
            if b.bit_count()%2==0:continue
            expect=any((p&1) and (b^p) in B for p,_ in A)
            got=combined(S,k,b,z,True)
            assert got==expect
            N[0]+=1;Y[0]+=got
            u,v=r.choice(pairs)
            path=S.path(u,v)
            expect=any((f&path)==path and (b^p) in B for p,f in A)
            got=combined(S,k,b,z,False,path)
            assert got==expect
            N[1]+=1;Y[1]+=got
    # Fixed negative: tracked x is in the first twig's (0,1) cherry.
    # Its high stem is omitted A, so this cherry cannot have both A-free
    # leaf edges; the alternative route from x to label 2 remains feasible.
    toy=Shape((2,(0,1)),(0,(1,2)),1)
    A,B=toy.rooted_masks()
    leaf={m:v for v,(m,side) in toy.labels.items() if side==0}
    assert any((p&1) and (2^p) in B for p,_ in A)
    assert not any((p&1) and (4^p) in B for p,_ in A)
    assert combined(toy,3,2,1,True) and not combined(toy,3,4,1,True)
    for m,y in [(1,False),(2,True)]:
        path=toy.path(leaf[0],leaf[m])
        assert any((f&path)==path and (2^p) in B for p,f in A) == y
        assert combined(toy,3,2,1,False,path) == y
    print('fixed feasible and infeasible anchor/path controls passed')
    print('literal split-x anchor iff' ,N[0], 'yes',Y[0], 'no',N[0]-Y[0])
    print('literal path-promoted anchor iff',N[1], 'yes',Y[1], 'no',N[1]-Y[1])

if __name__=='__main__':main()
