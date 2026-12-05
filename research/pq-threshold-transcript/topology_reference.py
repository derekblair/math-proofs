"""Exact synthetic affine audit; rebuilds affected top trees on link/cut.

This is not a logarithmic AHdLT top-tree backend. It implements singleton
and join summaries, leaf-path label repair, and the root infeasibility count.
"""
from collections import Counter
from itertools import islice

def project(rows,n,f,p):
    a=[[x%p for x in r]for r in rows]
    t=0
    for j in range(n):
        i=next((i for i in range(t,len(a)) if a[i][j]),None)
        if i is None:continue
        a[i],a[t]=a[t],a[i]
        inv=pow(a[t][j],-1,p);a[t]=[x*inv%p for x in a[t]]
        for i in range(t+1,len(a)):
            q=a[i][j]
            if q:a[i]=[(u-q*v)%p for u,v in zip(a[i],a[t])]
        t+=1
    if any(r[-1] for r in a[t:]):return None
    return [r[f:] for r in a[:t] if not any(r[:f])]

class Cluster:
    def __init__(self,B,edge=None,children=()):
        assert len(B)<=2 and B==tuple(sorted(set(B)))
        self.B=B;self.edge=edge;self.children=children;self.parent=None
        for c in children:
            assert c.parent is None
            c.parent=self

class Audit:
    def __init__(self,n,d,p,sites):
        assert n>=1 and d>=1 and len(set(sites))==len(sites)
        assert all(0<x<p for x in sites)
        self.n=n;self.d=d;self.p=p
        self.eval=[]
        for x in sites:
            b=[];z=1
            for _ in range(d):z=z*x%p;b.append(z)
            self.eval.append(b)
        self.graph=[set() for _ in range(n)]
        self.banks={(u,n+u):Counter() for u in range(n)}
        self.leaf={}
        self.bad=0
        for u in range(n):self.rebuild(u)

    @staticmethod
    def key(u,v):
        assert u!=v
        return min(u,v),max(u,v)

    def summ(self,C):
        d=self.d;p=self.p
        if C.edge is not None:
            u,v=C.edge
            metadata=self.banks[C.edge]
            if v>=self.n:
                rows=[b+([0]*d)+[-1] for x in islice(metadata,d+1)for b in [self.eval[x]]]
            else:
                rows=[[-c for c in b]+b+[0]for x in islice(metadata,d)for b in [self.eval[x]]]
            U=(u,v)
        else:
            A,B=C.children
            if A.rows is None or B.rows is None:C.rows=None;return
            common=set(A.B)&set(B.B)
            assert len(common)==1 and set(C.B)<=(set(A.B)|set(B.B))
            U=tuple(sorted(set(A.B)|set(B.B)))
            def embed(A):
                I={u:i for i,u in enumerate(A.B)}
                return [[z for u in U for z in (r[d*I[u]:d*(I[u]+1)]if u in I else [0]*d)]+[r[-1]]for r in A.rows]
            rows=embed(A)+embed(B)
        I={u:i for i,u in enumerate(U)}
        D=tuple(u for u in U if u not in C.B)+C.B
        rr=[[z for u in D for z in r[d*I[u]:d*(I[u]+1)]]+[r[-1]] for r in rows]
        C.rows=project(rr,d*len(U),d*(len(U)-len(C.B)),p)

    def make(self,edge,B):
        C=Cluster(B,edge)
        self.summ(C);self.leaf[edge]=C
        return C

    def join(self,A,B,C):
        P=Cluster(C,children=(A,B));self.summ(P)
        return P

    @staticmethod
    def top(C):
        while C.parent is not None:C=C.parent
        return C

    def root(self,u):
        return self.top(self.leaf[u,self.n+u])

    def rebuild(self,u):
        # Rooted rake/compress layout, not necessarily balanced.
        par={u:None}; order=[u]
        for v in order:
            for w in self.graph[v]:
                if w!=par[v]:
                    assert w not in par
                    par[w]=v;order.append(w)
        C={}
        for v in reversed(order):
            child=sorted(w for w in self.graph[v]if w!=par[v])
            c=self.make((v,self.n+v),(v,)if self.graph[v]else ())
            for i,w in enumerate(child):
                e=self.key(v,w)
                a=self.make(e,e)
                b=self.join(a,C[w],(v,))
                c=self.join(c,b,(v,)if par[v] is not None or i+1<len(child) else ())
            C[v]=c
        root=C[u]
        assert root.B==()
        self.bad+=int(root.rows is None)

    def link(self,u,v,sites=()):
        assert 0<=u<self.n and 0<=v<self.n
        a=self.root(u);b=self.root(v)
        assert a is not b,"refuse cycle"
        sites=list(sites)
        assert all(0<=x<len(self.eval)for x in sites)
        self.bad-=int(a.rows is None)+int(b.rows is None)
        self.graph[u].add(v);self.graph[v].add(u)
        self.banks[self.key(u,v)]=Counter(sites)
        self.rebuild(u)
        return self.private

    def cut(self,u,v):
        e=self.key(u,v)
        assert e in self.banks and v in self.graph[u]
        self.bad-=int(self.root(u).rows is None)
        del self.banks[e];del self.leaf[e]
        self.graph[u].remove(v);self.graph[v].remove(u)
        self.rebuild(u);self.rebuild(v)
        return self.private

    def edit(self,u,v,site,change):
        # v=None represents a direct observation at u.
        e=(u,self.n+u) if v is None else self.key(u,v)
        assert 0<=u<self.n and (v is None or 0<=v<self.n)
        assert e in self.banks and 0<=site<len(self.eval) and change in (-1,1)
        bank=self.banks[e]
        assert bank[site]+change>=0
        bank[site]+=change
        if not bank[site]:del bank[site]
        C=self.leaf[e];R=self.top(C)
        self.bad-=int(R.rows is None)
        while C is not None:
            self.summ(C);C=C.parent
        self.bad+=int(R.rows is None)
        return self.private

    @property
    def private(self):
        return self.bad==0

    def verify_layout(self):
        # Literal edge sets/boundaries; diagnostic only, not part of data structure.
        roots={self.root(u)for u in range(self.n)}
        inc={u:set() for u in range(self.n*2)}
        for e in self.banks:
            for u in e:inc[u].add(e)
        def recur(C):
            if C.edge is not None:
                assert C is self.leaf[C.edge]
                E={C.edge}
            else:
                A,B=C.children
                x,y=recur(A),recur(B)
                assert not x&y and len(set(v for e in x for v in e)&set(v for e in y for v in e))==1
                E=x|y
            vertices=set(v for e in E for v in e)
            assert C.B==tuple(sorted(v for v in vertices if inc[v]-E)),(C.B,E)
            return E
        seen=set()
        for R in roots:
            E=recur(R);assert not seen&E
            seen.update(E)
        assert seen==set(self.banks)
        assert self.bad==sum(R.rows is None for R in roots)
