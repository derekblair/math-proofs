"""Exact online deltas: constructors see topology and starting weights, never events."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from heapq import heapify,heappop,heappush
from itertools import combinations
from random import Random

def ekey(u,v):
    assert u!=v
    return (u,v) if u<v else (v,u)

class Tables:
    def __init__(self,initial,Q):
        self.Q={ekey(*e) for e in Q}
        self.W={ekey(*e):x for e,x in initial.items() if x}
        self.fixed={e:x for e,x in self.W.items() if e not in self.Q}
        V={v for e in self.Q|self.fixed.keys() for v in e}
        out={v:set() for v in V};ins={v:[] for v in V}
        for u,v in self.Q:out[u].add(v);out[v].add(u)
        h=[(len(s),u) for u,s in out.items()];heapify(h)
        removed=set();self.d=0
        while h:
            k,u=heappop(h)
            if u in removed or len(out[u])!=k:continue
            removed.add(u);self.d=max(self.d,k)
            for v in out[u]:
                out[v].remove(u);ins[v].append(u);heappush(h,(len(out[v]),v))
        A={v:{} for v in V}
        for (u,v),x in self.fixed.items():A[u][v]=A[v][u]=x
        self.base={ekey(u,v):sum(x*A[v].get(w,0) for w,x in A[u].items())
                   for u in V for v in out[u]}
        self.terms={e:[] for e in self.Q}
        def emit(w,u,v):
            tri=[ekey(u,v),ekey(w,u),ekey(w,v)]
            for i,e in enumerate(tri):
                if e in self.Q:self.terms[e].append(tuple(tri[:i]+tri[i+1:]))
        for w in V:
            for u,v in combinations(out[w],2):
                e=ekey(u,v)
                if e in self.fixed or e in self.Q:emit(w,u,v)
            for u in ins[w]:
                for v in out[w]:
                    if ekey(u,v) in self.fixed:emit(w,u,v)
        for u,v in self.fixed:
            for w in out[u]&out[v]:emit(w,u,v)
        self.count=Counter()
    def scan(self,e):
        self.count['term_products']+=len(self.terms[e])
        return self.base[e]+sum(self.W.get(a,0)*self.W.get(b,0) for a,b in self.terms[e])

class Scan(Tables):
    def step(self,u,v,d):
        e=ekey(u,v)
        if e not in self.Q:raise ValueError('edge outside declared topology')
        if not d:return 0
        val=self.scan(e);self.W[e]=self.W.get(e,0)+d
        return d*val

class Adaptive(Tables):
    def __init__(self,initial,Q):
        super().__init__(initial,Q)
        self.H=defaultdict(lambda:1);self.slot={};self.f=Counter();self.cache={}
        self.byedge=Counter()
    def adjust(self,u,e):
        h=self.H[u];old=self.slot.get(u)
        if self.f[e]!=h+1:return
        if old is None:self.slot[u]=e;return
        if old==e:raise AssertionError('unique threshold crossing')
        self.H[u]=h*2;self.count['doublings']+=1
        if self.f[old]<=2*h:
            del self.slot[u];self.cache.pop(old,None)
    def step(self,u,v,d):
        e=ekey(u,v)
        if e not in self.Q:raise ValueError('edge outside declared topology')
        if not d:return 0
        self.f[e]+=1
        self.adjust(u,e);self.adjust(v,e)
        if self.slot.get(u)==e==self.slot.get(v):
            if e not in self.cache:
                self.cache[e]=self.scan(e)
                self.count['warm']+=1;self.byedge[e]+=1
            val=self.cache[e]
        else:
            self.count['cold']+=1;self.byedge[e]+=1;val=self.scan(e)
        # An adjacent cached edge's derivative changes by delta × the closing
        # value; a weight-zero or unsupported closure produces zero.
        for a,b in ((u,v),(v,u)):
            hot=self.slot.get(a)
            if hot is not None and hot!=e and hot in self.cache:
                w=hot[0] if hot[1]==a else hot[1]
                assert w!=b
                self.cache[hot]+=d*self.W.get(ekey(w,b),0)
                self.count['cache_refresh']+=1
        self.W[e]=self.W.get(e,0)+d
        return d*val
    def validate(self):
        slots={}
        for e in self.Q:
            for u in e:
                if self.f[e]>self.H[u]:
                    assert u not in slots
                    slots[u]=e
        assert slots==self.slot
        for e,c in self.cache.items():
            assert all(self.slot.get(u)==e for u in e)
            want=self.base[e]+sum(self.W.get(a,0)*self.W.get(b,0) for a,b in self.terms[e])
            assert c==want

def literal(W,n):
    return sum(W.get((u,v),0)*W.get((u,w),0)*W.get((v,w),0)
               for u,v,w in combinations(range(n),3))

def random_cases():
    rng=Random(138734)
    doublings=refresh=0
    for _ in range(200):
        n=rng.randrange(3,11);pairs=list(combinations(range(n),2))
        old={e:F(rng.randrange(-4,5),rng.randrange(1,7)) for e in pairs if rng.random()<.74}
        Q=[e for e in pairs if rng.random()<.67] or pairs[:1]
        b=Scan(old,Q);a=Adaptive(old,Q);G=dict(old);s=literal(G,n)
        for i in range(70):
            e=rng.choice(Q);d=F(rng.randrange(-3,4),rng.randrange(1,5))
            if i%11==0:d=-G.get(e,0)
            c=a.step(*e,d);z=b.step(*e,d);G[e]=G.get(e,0)+d
            s1=literal(G,n);assert c==z==s1-s;s=s1
            a.validate()
        for e in set(pairs)-set(Q):
            try:a.step(*e,1)
            except ValueError:break
            else:raise AssertionError('undeclared topology accepted')
        doublings+=a.count['doublings'];refresh+=a.count['cache_refresh']
    assert doublings>0 and refresh>0

def local_conflict(k):
    # Known graph: a high-interaction star and an isolated two-edge conflict.
    # Streaming events reveal the disjoint conflict burst only after init.
    a,b=0,1
    leaves=list(range(2,k+2))
    x,y,z=k+2,k+3,k+4
    Q=[(a,b)]+[(a,w) for w in leaves]+[(x,y),(x,z)]
    old={(b,w):F(1+(w%3),5) for w in leaves}
    old[y,z]=F(-2,7);old[a,b]=F(0)
    online=Adaptive(old,Q);scan=Scan(old,Q)
    def step(u,v,d):
        assert online.step(u,v,d)==scan.step(u,v,d)
    for i in range(k):
        step(x,y,(-1)**i);step(x,z,(-1)**i)
    assert online.H[x]>=k and online.H[a]==1
    for i,w in enumerate(leaves):
        step(a,b,F((-1)**i,3));step(a,w,F(-2,11))
    online.validate()
    assert online.byedge[a,b]==2
    assert scan.count['term_products']>=k*k
    assert online.count['term_products']<=10*k
    assert online.count['cache_refresh']>=k-1
    return scan.count['term_products'],online.count['term_products']

if __name__=='__main__':
    random_cases()
    for k in (16,64,256):
        print('conflict',k,*local_conflict(k))
    print('PASS 14,000 exact causal signed edits, forced conflicts, cache refresh and unknown-edge rejection')
