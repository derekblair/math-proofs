"""Ordinary binary NFAs realizing (every) rational minimum log-ambiguity exponent."""
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations,product
from math import comb
from random import Random
def code(c):return (1,)*(c-1)+(0,)
def encode(W):return tuple(t for c in W for t in code(c))

def count(core,word):
    s,F,E=core;A={s:1}
    for c in word:
        B=Counter()
        for u,n in A.items():
            for v,w in E.get((u,c),()):B[v]+=w*n
        A=B
    return sum(n for u,n in A.items() if u in F)

def make_balanced(n,r,k):
    """Produce a word of exact binary length n if there is room."""
    leaves=k**(r-1)
    overhead=sum(j*k**(r-j+1) for j in range(2,r+1))
    if n-overhead<leaves:return None
    q,y=divmod(n-overhead,leaves)
    sizes=iter(q+(i<y) for i in range(leaves))
    def go(j):
        if j==1:return [1]*next(sizes)
        return [c for _ in range(k) for c in go(j-1)+[j]]
    return go(r)



def parse(w,h):                # token heights, from leaves toward root
    if not w:return None
    if h==1:return ((),)*len(w) if set(w)=={1} else None
    if w[-1]!=h:return None
    T=[];s=0
    for i,c in enumerate(w):
        if c==h:
            U=parse(w[s:i],h-1)
            if U is None:return None
            T.append(U);s=i+1
    return tuple(T)

def score(T,S,h):
    if not S:return 2
    values=[score(U,S-{h},h-1) for U in T]
    if h not in S:return sum(values)
    prod=1
    for x in values:prod*=x
    return prod

def projection(T,S,h):
    if not S:return 1
    values=[projection(U,S-{h},h-1) for U in T]
    return sum(values) if h in S else max(values)

def tree_leaves(T,h):
    return sum(tree_leaves(U,h-1) for U in T) if h else 1

def erase_below(T,h,q):
    return tuple(erase_below(U,h-1,q-1) for U in T) if q else ()

def bound_check(T,r,p):
    for d in range(1,r+1):
        U=erase_below(T,r,d); k=min(p,d)
        masks=[set(S) for S in combinations(range(1,d+1),k)]
        prod=1
        for S in masks:prod*=projection(U,S,d)
        assert prod>=tree_leaves(U,d)**comb(d-1,k-1)

class Build:
    def __init__(self):
        self.n=0;self.e=defaultdict(Counter);self.t=defaultdict(Counter)
    def fresh(self):
        s=self.n;self.n+=1;return s
    def atom(self,t):
        a,b=self.fresh(),self.fresh();self.t[a,t][b]+=1;return a,b
    def scale(self,x,m):
        a=self.fresh();self.e[a][x[0]]+=m;return a,x[1]
    def cat(self,*xs):
        for X,Y in zip(xs,xs[1:]):self.e[X[1]][Y[0]]+=1
        return xs[0][0],xs[-1][1]
    def star(self,x,plus=False):
        a,b=self.fresh(),self.fresh()
        self.e[a][x[0]]+=1
        if not plus:self.e[a][b]+=1
        self.e[x[1]][x[0]]+=1;self.e[x[1]][b]+=1
        return a,b
    def union(self,xs):
        a,b=self.fresh(),self.fresh()
        for x,y in xs:self.e[a][x]+=1;self.e[y][b]+=1
        return a,b
    def plain(self,h):
        if h==0:
            a,b=self.fresh(),self.fresh();self.e[a][b]+=1;return a,b
        if h==1:return self.star(self.atom(1),plus=True)
        return self.star(self.cat(self.plain(h-1),self.atom(h)),plus=True)
    def marked(self,h,S):
        if not S:return self.scale(self.plain(h),2)
        if h==1:return self.star(self.scale(self.atom(1),2),plus=True)
        def plainblock():return self.cat(self.plain(h-1),self.atom(h))
        block=self.cat(self.marked(h-1,S-{h}),self.atom(h))
        if h in S:return self.star(block,plus=True)
        return self.cat(self.star(plainblock()),block,self.star(plainblock()))
    def finish(self,fragment,r):
        start,end=fragment;done=self.fresh()
        @cache
        def ec(u):
            ans=Counter({u:1})
            for v,k in self.e[u].items():
                for z,m in ec(v).items():ans[z]+=k*m
            return ans
        assert not ec(start)[end]
        edges={}
        for u in range(done):
            for c in range(1,r+1):
                out=Counter()
                for v,m in ec(u).items():
                    for w,k in self.t[v,c].items():out[w]+=m*k
                f=sum(k*ec(w)[end] for w,k in out.items())
                if f:out[done]=f
                if out:edges[u,c]=out
        return start,done,edges

def binary(r,p):
    b=Build()
    s,f,E=b.finish(b.union(b.marked(r,set(S))
                      for S in combinations(range(1,r+1),p)),r)
    copies=defaultdict(lambda:1)
    for out in E.values():
        for v,w in out.items():copies[v]=max(copies[v],w)
    X=defaultdict(set)
    for (u,c),out in E.items():
        bits=code(c)
        for i in range(copies[u]):
            cur=(u,i)
            for j,d in enumerate(bits):
                if j+1==len(bits):
                    X[cur,d].update((v,k) for v,w in out.items() for k in range(w))
                else:
                    nxt=(u,i,bits[:j+1]);X[cur,d].add(nxt);cur=nxt
    return (s,0),{(f,i) for i in range(copies[f])},{
        key:tuple((v,1) for v in out) for key,out in X.items()}

def build_tree(r,top,bottom):
    def go(h):
        if h==1:return [1]*bottom()
        return [c for _ in range(top()) for c in go(h-1)+[h]]
    return go(r)

def main():
    rng=Random(206); literal=balanced=tree=0
    for r in range(2,6):
      for p in range(1,r):
        A=binary(r,p); masks=[set(S) for S in combinations(range(1,r+1),p)]
        for m in range(8):
          for W in product(range(1,min(r,3)+1),repeat=m):
            T=parse(W,r)
            expected=sum(score(T,S,r) for S in masks) if T else 0
            assert count(A,encode(W))==expected
            if T:bound_check(T,r,p)
            literal+=1
        for _ in range(85):
            W=build_tree(r,lambda:rng.randint(1,3),lambda:rng.randint(1,6))
            T=parse(W,r)
            bound_check(T,r,p)
            assert count(A,encode(W))==sum(score(T,S,r) for S in masks)
            tree+=1
            k=rng.randint(1,4);n=rng.randrange(1,1400)
            W=make_balanced(n,r,k)
            if W:
                T=parse(W,r);ww=encode(W)
                assert len(ww)==n
                assert count(A,ww)==sum(score(T,S,r) for S in masks)
                balanced+=1
    print(literal,"literal token sequences;",tree,"random unbalanced trees;",balanced,"replays at exact binary lengths")
if __name__=="__main__":main()
