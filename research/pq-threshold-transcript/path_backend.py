"""Exact synthetic dynamic path-forest backend; implicit randomized treaps."""
from random import Random
from topology_reference import project

def size(x):return 0 if x is None else x.n
def order(a,b):return (a,)if a==b else (a,b)

class Node:
    def __init__(self,a,b,key):
        self.a=a;self.b=b;self.key=key
        self.left=self.right=self.parent=None
        self.n=1;self.rev=False
        self.bank={};self.active=[]

class Audit:
    def __init__(self,T,d,p,sites,seed=835):
        assert T>=1 and d>=1 and len(set(sites))==len(sites) and all(0<x<p for x in sites)
        self.d=d;self.p=p;self.T=T
        self.rng=Random(seed);self.priority_bits=(4*T).bit_length();self.used=set()
        self.eval=[];self.edges={};self.bad=0
        for x in sites:
            b=[];z=1
            for _ in range(d):z=z*x%p;b.append(z)
            self.eval.append(b)
        self.nodes=[self.make(i,i,())for i in range(T)]

    @staticmethod
    def key(u,v):return min(u,v),max(u,v)

    def make(self,a,b,sites):
        key=self.rng.getrandbits(self.priority_bits)
        while key in self.used:key=self.rng.getrandbits(self.priority_bits)
        self.used.add(key);n=Node(a,b,key)
        for x in sites:self.change(n,x,1)
        self.label(n);self.pull(n)
        return n

    def change(self,n,x,dt):
        assert 0<=x<len(self.eval) and dt in (-1,1)
        L,D=n.active,n.bank
        a,i=D.get(x,(0,len(L)));b=a+dt
        assert b>=0
        if not a:D[x]=(b,i);L.append(x)
        elif not b:
            y=L.pop();del D[x]
            if y!=x:L[i]=y;D[y]=(D[y][0],i)
        else:D[x]=(b,i)

    def label(self,n):
        d=self.d
        if n.a==n.b:
            L=[self.eval[x]+[-1] for x in n.active[:d+1]]
        else:
            L=[[-z for z in self.eval[x]]+self.eval[x]+[0]for x in n.active[:d]]
        n.label=project(L,len(order(n.a,n.b))*d,0,self.p)

    def joined(self,S,T):
        a,v,F=S;t,b,G=T
        assert v==t
        if F is None or G is None:return (a,b,None)
        B=order(a,b)
        U=(v,)+B if v not in B else B
        d=self.d
        def lift(X,C):
            I={u:i for i,u in enumerate(X)}
            return [[z for u in U for z in (r[d*I[u]:d*(I[u]+1)]if u in I else [0]*d)]+[r[-1]]for r in C]
        C=lift(order(a,v),F)+lift(order(v,b),G)
        return (a,b,project(C,d*len(U),d*(len(U)-len(B)),self.p))

    def flip(self,n):
        if n is None:return
        d=self.d
        def translate(a,b,L):
            if a==b or L is None:return L
            return [r[d:2*d]+r[:d]+r[-1:]for r in L]
        n.left,n.right=n.right,n.left
        n.label=translate(n.a,n.b,n.label)
        n.a,n.b=n.b,n.a
        a,b,L=n.summary;n.summary=b,a,translate(a,b,L)
        n.rev=not n.rev

    def push(self,n):
        if n.rev:
            self.flip(n.left);self.flip(n.right);n.rev=False

    def pull(self,n):
        n.n=1+size(n.left)+size(n.right)
        A=(n.a,n.b,n.label)
        if n.left:
            n.left.parent=n;A=self.joined(n.left.summary,A)
        if n.right:
            n.right.parent=n;A=self.joined(A,n.right.summary)
        n.summary=A

    def merge(self,a,b):
        if a is None or b is None:
            t=a or b
            if t:t.parent=None
            return t
        if a.key<b.key:
            self.push(a)
            a.right=self.merge(a.right,b);self.pull(a);a.parent=None
            return a
        self.push(b)
        b.left=self.merge(a,b.left);self.pull(b);b.parent=None
        return b

    def split(self,a,n):
        if a is None:return None,None
        self.push(a)
        if n<=size(a.left):
            l,a.left=self.split(a.left,n)
            self.pull(a);a.parent=None
            return l,a
        a.right,r=self.split(a.right,n-1-size(a.left))
        self.pull(a);a.parent=None
        return a,r

    def chain(self,x):
        P=[x]
        while P[-1].parent:
            P.append(P[-1].parent)
        return P

    @staticmethod
    def fails(t):return int(t.summary[2] is None)

    def link(self,u,v,sites=()):
        assert u!=v
        a,b=self.chain(self.nodes[u])[-1],self.chain(self.nodes[v])[-1]
        assert a is not b and u in a.summary[:2] and v in b.summary[:2]
        self.bad-=self.fails(a)+self.fails(b)
        if a.summary[1]!=u:self.flip(a)
        if b.summary[0]!=v:self.flip(b)
        x=self.make(u,v,sites);self.edges[self.key(u,v)]=x
        self.bad+=self.fails(self.merge(self.merge(a,x),b))
        return self.private

    def cut(self,u,v):
        x=self.edges.pop(self.key(u,v))
        P=self.chain(x);r=P[-1]
        self.bad-=self.fails(r)
        for t in reversed(P):self.push(t)
        i=size(x.left)
        for a,b in zip(P,P[1:]):
            if b.right is a:i+=1+size(b.left)
        l,r=self.split(r,i)
        dead,t=self.split(r,1)
        assert dead is x and l is not None and t is not None
        self.used.remove(dead.key)
        self.bad+=self.fails(l)+self.fails(t)
        return self.private

    def edit(self,u,v,x,dt):
        t=self.nodes[u] if v is None else self.edges[self.key(u,v)]
        A=self.chain(t);r=A[-1]
        self.bad-=self.fails(r)
        for a in reversed(A):self.push(a)
        self.change(t,x,dt);self.label(t)
        for a in A:self.pull(a)
        self.bad+=self.fails(r)
        return self.private

    @property
    def private(self):return self.bad==0
