"""Independent arithmetic-tree proof replay and literal binary counting."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations,product
from math import comb,prod
from random import Random

def tree(w,d):
    if not w:return None
    if d==1:return (None,)*len(w) if set(w)=={1} else None
    if w[-1]!=d:return None
    out=[];j=0
    for i,c in enumerate(w):
        if c==d:
            v=tree(w[j:i],d-1)
            if v is None:return None
            out.append(v);j=i+1
    return tuple(out)

def count_tree(T,S):
    if not S:return 2
    R={a-1 for a in S if a>0}
    values=[count_tree(U,R) for U in T]
    return prod(values) if 0 in S else sum(values)

def max_leaves(T,S):
    if not S:return 1
    R={a-1 for a in S if a>0}
    values=[max_leaves(U,R) for U in T]
    return sum(values) if 0 in S else max(values)

def validate_product(T,d):
    if d==0:return 1
    N=sum(validate_product(U,d-1) for U in T)
    for p in range(1,d+1):
        assert prod(max_leaves(T,set(S)) for S in combinations(range(d),p))>=N**comb(d-1,p-1)
    return N

def encode(w):
    return tuple(b for c in w for b in (1,)*(c-1)+(0,))

def decode(b,r):
    v=[];i=1
    for x in b:
        if x:
            i+=1
            if i>r:return None
        else:v.append(i);i=1
    return tuple(v) if i==1 else None

def compile_count(r,p):
    E=defaultdict(list);N=0
    def node():
        nonlocal N
        N+=1;return N
    def edge(u,v,a=0,w=1):E[u].append((v,a,w))
    def letter(a,w=1):
        i,j=node(),node();edge(i,j,a,w);return i,j
    def concat(*D):
        for (_,x),(y,_) in zip(D,D[1:]):edge(x,y)
        return D[0][0],D[-1][1]
    def star(U,empty):
        i,j=node(),node();s,t=U
        edge(i,s);edge(t,j);edge(t,s)
        if empty:edge(i,j)
        return i,j
    def plain(d):
        if d==1:return star(letter(1),False)
        return star(concat(plain(d-1),letter(d)),False)
    def scoring(d,S):
        if not S:
            s,t=plain(d);i=node();edge(i,s,w=2);return i,t
        if d==1:return star(letter(1,2),False)
        sub={a-1 for a in S if a>0}
        unit=concat(scoring(d-1,sub),letter(d))
        if 0 in S:return star(unit,False)
        return concat(star(concat(plain(d-1),letter(d)),True),unit,
                      star(concat(plain(d-1),letter(d)),True))
    start,exit_=node(),node()
    for S in combinations(range(r),p):
        s,t=scoring(r,set(S));edge(start,s);edge(t,exit_)
    @cache
    def closure(x):
        A=Counter({x:1})
        for v,c,w in E[x]:
            if c==0:
                for y,m in closure(v).items():A[y]+=w*m
        return A
    for x in range(1,N+1):closure(x) # also ensures epsilon subgraph is acyclic.
    @cache
    def labeled(x,c):
        A=Counter()
        for z,m in (closure(start) if x==0 else {x:1}).items():
            for v,a,w in E[z]:
                if a==c:
                    for y,h in closure(v).items():A[y]+=m*w*h
        return A
    @cache
    def step(x,b):
        s,k,h=x
        if b:
            return ((s,k,h+1),) if h+1<r else ()
        return tuple((v,j,0) for v,m in labeled(s,h+1).items() for j in range(m))
    def count(w):
        C={ (0,0,0):1}
        for b in w:
            D=Counter()
            for u,m in C.items():
                for v in step(u,b):D[v]+=m
            C=D
        return sum(m for (u,_,h),m in C.items() if u==exit_ and h==0)
    return count

def random_word(d,rng):
    if d==1:return (1,)*rng.randrange(1,4)
    return tuple(x for _ in range(rng.randrange(1,4)) for x in random_word(d-1,rng)+(d,))

if __name__=='__main__':
    rng=Random(6304);tests=0
    for r in range(1,5):
        F=[compile_count(r,p) for p in range(1,r+1)]
        A=[tuple(map(set,combinations(range(r),p))) for p in range(1,r+1)]
        raw=[z for n in range(10) for z in product((0,1),repeat=n)]
        raw.extend(encode(random_word(r,rng)) for _ in range(100))
        for w in raw:
            u=decode(w,r);T=tree(u,r) if u else None
            if T is not None:validate_product(T,r)
            for f,Ss in zip(F,A):
                assert f(w)==(0 if T is None else sum(count_tree(T,S) for S in Ss))
                tests+=1
        print('depth',r,'verified all',r,'subset sizes')
    print(tests,'exact comparisons; literal clone+prefix binary NFA and tree inequalities')
