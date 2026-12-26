#!/usr/bin/env python3
"""Synthetic-only joint metadata contingencies on a static refresh forest."""
from verify import linear, canonical, equation
from collections import defaultdict

class Audit:
    def __init__(self,k,p,sites,direct,edges):
        self.p=p; self.d=d=k-1
        self.n=n=len(direct)
        assert n and 2<=k<=len(sites) and len(set(sites))==len(sites)
        assert all(0<x<p for x in sites)
        self.eval=[equation(x,d,p) for x in sites]
        def local(points,cap,rhs):
            A=set(points)
            assert all(0<=j<len(sites) for j in A)
            return [self.eval[j]+[rhs] for j in list(A)[:cap]]
        self.local=[local(A,k,-1) for A in direct]
        self.par=[-2]*n; self.depth=[0]*n; self.comp=[-1]*n
        adj=[[] for _ in range(n)]
        edge_rows={}
        self.E=frozenset(frozenset((u,v)) for u,v,A in edges)
        assert len(self.E)==len(edges)
        for u,v,A in edges:
            assert 0<=u<n and 0<=v<n and u!=v
            x=local(A,d,0)
            adj[u].append(v); adj[v].append(u)
            edge_rows[u,v]=edge_rows[v,u]=x
        children=[[] for _ in range(n)]
        roots=[]; order=[]; stack=[]
        for u in range(n):
            if self.par[u]!=-2:continue
            roots.append(u);self.par[u]=-1;self.comp[u]=u;stack.append(u)
            while stack:
                v=stack.pop();order.append(v)
                for w in adj[v]:
                    if w==self.par[v]:continue
                    assert self.par[w]==-2,"nonforest"
                    self.par[w]=v;self.depth[w]=self.depth[v]+1;self.comp[w]=u
                    children[v].append(w);stack.append(w)
        self.order=order
        self.private=False
        # Direction kernels depend only on the edge.
        ker={(u,v):linear(A,d,p)[1] for (u,v),A in edge_rows.items()}
        msg={}
        def both(a,b):return linear(canonical(a,d,p)+canonical(b,d,p),d,p)
        def incoming(u,v):
            a,b=msg[u,v]; return a,b+ker[u,v]
        free=([0]*d,[[int(i==j) for j in range(d)] for i in range(d)])
        loc=[linear(v,d,p) for v in self.local]
        if any(v is None for v in loc):return
        for v in reversed(order):
            a=loc[v]
            for u in children[v]:
                a=both(a,incoming(u,v))
                if a is None:return
            if self.par[v]!=-1:msg[v,self.par[v]]=a
        self.marginal=[None]*n
        for v in order:
            ns=adj[v]; pref=[loc[v]]
            for u in ns: pref.append(both(pref[-1],incoming(u,v)))
            self.marginal[v]=canonical(pref[-1],d,p)
            suff=free
            for i in reversed(range(len(ns))):
                u=ns[i]
                if u!=self.par[v]:msg[v,u]=both(pref[i],suff)
                suff=both(suff,incoming(u,v))
        Z=[0]*d
        self.rel=[None]*n
        for v in order:
            u=self.par[v]
            if u!=-1:
                self.rel[v]=([a[:-1]+Z+a[-1:] for a in self.marginal[u]]+
                    [Z+a for a in self.marginal[v]]+
                    [[-x for x in a[:-1]]+a for a in edge_rows[u,v]])
        # Heavy-light chains; each chain stores all prefixes and one segment tree.
        size=[1]*n; big=[-1]*n
        for v in reversed(order):
            for w in children[v]:
                size[v]+=size[w]
                if big[v]==-1 or size[w]>size[big[v]]:big[v]=w
        self.tin=[-1]*n;self.tout=[-1]*n;self.head=[-1]*n;self.pos=[-1]*n
        self.pref=[None]*n;self.segments={};tim=0
        stacks=roots[:]
        while stacks:
            h=stacks.pop()
            chain=[];v=h
            while v!=-1:
                self.head[v]=h;self.pos[v]=len(chain)
                self.tin[v]=tim;self.tout[v]=tim+size[v];tim+=1
                if chain:self.pref[v]=self.join(self.pref[chain[-1]],self.rel[v])
                chain.append(v)
                stacks.extend(w for w in children[v] if w!=big[v])
                v=big[v]
            self.segments[h]=self.build([self.rel[w] for w in chain[1:]])
        self.private=True

    def proj(self,M,N,keep):
        S=linear(M,N,self.p)
        if S is None:return None
        a,ds=S
        return canonical(([a[i] for i in keep],[[x[i] for i in keep] for x in ds]),len(keep),self.p)

    def join(self,A,B):
        # None denotes an absent factor of the path (identity in this use).
        if A is None:return B
        if B is None:return A
        d=self.d; Z=[0]*d
        C=self.proj([a[:-1]+Z+a[-1:] for a in A]+[Z+b for b in B],
                    3*d,list(range(d))+list(range(2*d,3*d)))
        assert C is not None,"the original forest passed"
        return C

    def build(self,rs):
        s=1
        while s<len(rs):s*=2
        a=[None]*(2*s);a[s:s+len(rs)]=rs
        for i in range(s-1,0,-1):a[i]=self.join(a[i*2],a[i*2+1])
        return s,a

    def interval(self,head,l,r):
        s,a=self.segments[head];l+=s;r+=s
        A=B=None
        while l<r:
            if l&1:A=self.join(A,a[l]);l+=1
            if r&1:r-=1;B=self.join(a[r],B)
            l//=2;r//=2
        return self.join(A,B)

    def lca(self,u,v):
        assert self.comp[u]==self.comp[v]
        while self.head[u]!=self.head[v]:
            a,b=self.head[u],self.head[v]
            if self.depth[a]>=self.depth[b]:u=self.par[a]
            else:v=self.par[b]
        return u if self.depth[u]<=self.depth[v] else v

    def above(self,u,v):return self.tin[u]<=self.tin[v]<self.tout[u]

    def path(self,u,v):
        assert self.above(u,v) and u!=v
        tail=None
        while self.head[u]!=self.head[v]:
            h=self.head[v]
            tail=self.join(self.rel[h],self.join(self.pref[v],tail))
            v=self.par[h]
        return self.join(self.interval(self.head[v],self.pos[u],self.pos[v]),tail)

    def query(self,marks):
        """Marks (u,None,j) or (u,v,j), with j a public indexed point."""
        if not self.private:return False
        d=self.d; p=self.p
        direct=defaultdict(set);links=defaultdict(set);sites=defaultdict(set)
        for u,v,j in marks:
            assert 0<=u<self.n and 0<=j<len(self.eval)
            sites[self.comp[u]].add(u)
            if v is None:direct[u].add(j);continue
            assert frozenset((u,v)) in self.E,"unlisted difference edge"
            if self.par[u]==v:u,v=v,u
            links[u,v].add(j)
            sites[self.comp[u]].update((u,v))
        for V in sites.values():
            order=sorted(V,key=self.tin.__getitem__)
            V.update(self.lca(a,b) for a,b in zip(order,order[1:]))
            order=sorted(V,key=self.tin.__getitem__)
            tree={};stack=[]
            for v in order:
                while stack and not self.above(stack[-1],v):stack.pop()
                if stack:tree[v]=stack[-1]
                stack.append(v)
            assert len(tree)+1==len(order)
            req={v:self.marginal[v]+[self.eval[j]+[-1] for j in list(direct[v])[:d+1]] for v in order}
            for v in reversed(order):
                S=linear(req[v],d,p)
                if S is None:return False
                if v in tree:
                    u=tree[v]
                    R=self.path(u,v)
                    R=R+[[-x for x in self.eval[j]]+self.eval[j]+[0] for j in list(links[u,v])[:d]]
                    P=self.proj(R+[[0]*d+a for a in canonical(S,d,p)],2*d,list(range(d)))
                    if P is None:return False
                    # Keep only canonical local rows, even for high-degree stars.
                    Q=linear(req[u]+P,d,p)
                    if Q is None:return False
                    req[u]=canonical(Q,d,p)
        return True


def literal(k,p,points,direct,edges,marks):
    # Original epoch-coefficient rows; no compressed tree or pair projections.
    n=len(direct);d=k-1;a=[]
    for u,v,j in ([(u,None,j) for u,S in enumerate(direct) for j in S]+
            [(u,v,j) for u,v,S in edges for j in S]+list(marks)):
        r=[0]*(n*d+1)
        for i in range(d):
            x=pow(points[j],i+1,p)
            r[d*u+i]=x if v is None else -x
            if v is not None:r[d*v+i]=x
        if v is None:r[-1]=-1
        a.append(r)
    # Separate echelon implementations compare the coefficient and augmented ranks.
    def rank(width):
        piv={}
        for row in a:
            r=[x%p for x in row[:width]]
            for i in range(width):
                if not r[i]:continue
                if i not in piv:
                    q=pow(r[i],-1,p)
                    piv[i]=[x*q%p for x in r]
                    break
                q=r[i]
                for j in range(i,width):r[j]=(r[j]-q*piv[i][j])%p
        return len(piv)
    return rank(n*d)==rank(n*d+1)
