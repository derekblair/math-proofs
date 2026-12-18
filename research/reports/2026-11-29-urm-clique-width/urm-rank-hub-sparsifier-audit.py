"""Exact independent threshold audit for the rank-capped clique parse hubs."""
from collections import Counter
from dataclasses import dataclass
from itertools import product
from random import Random

@dataclass
class Node:
    id: int
    base: dict
    edges: frozenset
    left: object = None
    right: object = None
    cross: frozenset = frozenset()
    relL: tuple = ()
    relR: tuple = ()

def mk_parse(rng, n, k):
    cid = 0
    def build(V):
        nonlocal cid
        cid += 1
        root = cid
        if len(V)==1:
            return Node(root,{V[0]:rng.randrange(k)},frozenset())
        j = rng.randrange(1,len(V))
        a,b = build(V[:j]),build(V[j:])
        La,Lb = (tuple(rng.randrange(k) for _ in range(k)) for __ in range(2))
        R = frozenset((i,j) for i,j in product(range(k),repeat=2) if rng.randrange(3))
        F = frozenset((x,y) for x in a.base for y in b.base if (a.base[x],b.base[y]) in R)
        labels = {**{v:La[c] for v,c in a.base.items()},**{v:Lb[c] for v,c in b.base.items()}}
        return Node(root, labels,a.edges|b.edges|F,a,b,R,La,Lb)
    return build(list(range(n)))

def matchings(E,n):
    neigh = [[] for _ in range(n)]
    for u,v in E:
        neigh[u].append(v)
    def walk(used,i,M):
        if i==n:
            yield M
        else:
            yield from walk(used,i+1,M)
            if not used>>i&1:
                for j in neigh[i]:
                    if not used>>j&1:
                        yield from walk(used | (1<<j),i+1,M+((i,j),))
    return walk(0,0,())

def tables(root,M,rank):
    mates = {x:y for u,v in M for x,y in [(u,v),(v,u)]}
    adj = {u:set() for u in mates}
    for u,v in root.edges:
        if u in mates and v in mates:
            adj[u].add(v)
            adj[v].add(u)
    tables = {}
    def visit(t):
        V=set(t.base)
        groups={}
        ports={}
        for v,c in t.base.items():
            if v in mates:
                if mates[v] in V:
                    groups.setdefault(c,[]).append(v)
                elif c in ports:
                    return False
                else:
                    ports[c]=v
        bins=set(groups)|set(ports)
        exemplar={c: next(v for v in V if v in mates and t.base[v]==c) for c in bins}
        p={c:max((rank[v] for v in adj[exemplar[c]]-V),default=-1) for c in bins}
        q={c:max(rank[v] for v in G) for c,G in groups.items()}
        rep={c:max(G,key=rank.__getitem__) for c,G in groups.items()}
        tables[t.id]=(ports,q,p,rep)
        if t.left is None: return True
        return visit(t.left) and visit(t.right)
    return tables if visit(root) else None

def sparsify(root,rank,M,T):
    def go(t):
        if t.left is None: return []
        lab=[t.relL,t.relR]
        ch=[t.left,t.right]
        P,Q,X,_=T[t.id]
        seen = [set(T[u.id][0])|set(T[u.id][1]) for u in ch]
        cp=[T[u.id] for u in ch]
        def hub(i,c):return (ch[i].id,c)
        def cap(i,c):return min(cp[i][1][c],cp[i][2][c])
        def alive(i,c):return c in cp[i][1] and cap(i,c)>=0
        R=[]
        largest = lambda i,c: max(cp[i][1].get(c,-1),rank.get(cp[i][0].get(c),-1))
        def add(u,v,r,flag=1):
            if r>=0:
                R.append((u,v,(r,flag)))
        qprime={}
        closed=set()
        for i in range(2):
            ports,q,p,reps=cp[i]
            outsiders=seen[1-i]
            for c in seen[i]:
                d=lab[i][c]
                calc=max([X[d]]+[largest(1-i,j) for j in outsiders
                                  if ((c,j) if i==0 else (j,c)) in t.cross])
                assert p[c]==calc
                if c in q: qprime[d]=max(q[c],qprime.get(d,-1))
        for a,b in t.cross:
            left=cp[0][0].get(a)
            right=cp[1][0].get(b)
            if left is not None and right is not None:
                flag=int((left,right) not in M)
                add(left,right,min(rank[left],rank[right]),flag)
                if flag==0:
                    closed.update([left,right])
                    for v,d in [(left,lab[0][a]),(right,lab[1][b])]:
                        qprime[d]=max(rank[v],qprime.get(d,-1))
            if alive(0,a) and alive(1,b):
                add(hub(0,a),hub(1,b),min(cap(0,a),cap(1,b)))
            if alive(0,a) and right is not None:
                add(hub(0,a),right,min(cap(0,a),rank[right]))
            if alive(1,b) and left is not None:
                add(left,hub(1,b),min(rank[left],cap(1,b)))
        assert Q==qprime
        for i,(ports,q,p,reps) in enumerate(cp):
            for c in q:
                d=lab[i][c]
                add(hub(i,c),(t.id,d),min(cap(i,c),Q[d],X[d]))
            for c,v in ports.items():
                d=lab[i][c]
                if v in closed:
                    add(v,(t.id,d),min(rank[v],Q[d],X[d]))
                else:
                    assert P[d]==v
        return go(ch[0])+go(ch[1])+R
    return go(root)

class UF:
    def __init__(self):self.p={}
    def root(self,a):
        if a not in self.p: self.p[a]=a
        if self.p[a]!=a:self.p[a]=self.root(self.p[a])
        return self.p[a]
    def link(self,a,b):
        a,b=self.root(a),self.root(b)
        self.p[a]=b
        return a!=b

def verdict(E):
    uf=UF()
    # A selected tie order is the same original endpoint order in both graphs.
    order = sorted(E,key=lambda e:(e[2],e[:2] if e[2][1]==0 else ()),reverse=True)
    return {(x,y) for x,y,s in order if uf.link(x,y) and s[1]==0}

def run():
    rng=Random(603460)
    log=Counter()
    for n in range(1,10):
        for _ in range(60):
            k=rng.randrange(1,6)
            T=mk_parse(rng,n,k)
            M=list(matchings(T.edges,n))
            rng.shuffle(M)
            for m in M[:45]:
                ranks = [rng.randrange(4) for _ in m]
                rank={v:k for e,k in zip(m,ranks) for v in e}
                t=tables(T,m,rank)
                if t is None:
                    log["non-port-bounded"]+=1
                    continue
                old=[(x,y,(min(rank[x],rank[y]), int((x,y) not in m)))
                     for x,y in T.edges if x in rank and y in rank]
                new=sparsify(T,rank,m,t)
                assert Counter((x,y,s) for x,y,s in old if s[1]==0)==Counter(
                    (x,y,s) for x,y,s in new if s[1]==0)
                assert verdict(old)==verdict(new)
                for s in product(range(4),range(2)):
                    a,b=UF(),UF()
                    removed={e for e in m if rng.randrange(2)}
                    for u,v,d in old:
                        if d>=s and (d[1] or (u,v) not in removed): a.link(u,v)
                    for u,v,d in new:
                        if d>=s and (d[1] or (u,v) not in removed): b.link(u,v)
                    assert all((a.root(u)==a.root(v))==(b.root(u)==b.root(v))
                               for u in rank for v in rank)
                    log["thresholds"]+=1
                log["port-bounded"]+=1
            log["parses"]+=1
    print(dict(log))

if __name__=="__main__":
    run()
