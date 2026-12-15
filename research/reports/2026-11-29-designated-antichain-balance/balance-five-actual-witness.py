"""Two actual five-antichain obstructions, exact labelled-ideal replay."""
from functools import lru_cache
from itertools import combinations
from fractions import Fraction
T=tuple(range(5))
pairs=list(combinations(T,2))

def setup(d_specs,u_specs,d_links=(),u_links=()):
    L=[];R=[];omits={};k=len(T)
    for specs,A in [(d_specs,L),(u_specs,R)]:
        for n,omit in specs:
            A.append(list(range(k,k+n)));k+=n
            for x in A[-1]:omits[x]=frozenset(omit)
    p=[0]*k
    def add(a,b):p[b]|=1<<a
    for g in L:
        for x in g:
            for y in T:
                if y not in omits[x]:add(x,y)
            for h in R:
                for y in h:add(x,y)
    for g in R:
        for y in g:
            for x in T:
                if x not in omits[y]:add(x,y)
    for arcs,groups in [(d_links,L),(u_links,R)]:
        for i,j in arcs:
            for x in groups[i]:
                for y in groups[j]:add(x,y)
    return p,omits,L,R

def exact(P):
    p,omits,L,R=P
    n=len(p);full=(1<<n)-1
    @lru_cache(None)
    def suffix(mask):
        if mask==full:return 1
        return sum(suffix(mask|1<<v) for v in range(n)
                   if not(mask>>v&1) and not(p[v]&~mask))
    total=suffix(0)
    f={0:1};counts=[0]*len(pairs)
    for _ in range(n):
        g={}
        for mask,a in f.items():
            for v in range(n):
                if not(mask>>v&1) and not(p[v]&~mask):
                    m=mask|1<<v
                    g[m]=g.get(m,0)+a
                    for j,(x,y) in enumerate(pairs):
                        if v==y and mask>>x&1:counts[j]+=a*suffix(m)
        f=g
    assert f.get(full)==total
    assert all(3*c<total or 3*c>2*total for c in counts)
    # Validate the cap from actual transitive closure, independently of inputs.
    q=p.copy()
    for w in range(n):
        for v in range(n):
            if q[v]>>w&1:q[v]|=q[w]
    assert all(not(q[i]>>j&1) and not(q[j]>>i&1) for i,j in pairs)
    for x in range(5,n):
        missed={t for t in T if not(q[x]>>t&1) and not(q[t]>>x&1)}
        assert missed==omits[x] and len(missed)<=2
    return n,p,total,counts,min(Fraction(abs(2*c-total),total) for c in counts)

p19=setup([(2,[3]),(5,[2,3])],[(5,[0,1]),(2,[0,3])])
p16=setup([(4,[3]),(2,[2,3])],[(3,[0,1]),(1,[0,3]),(1,[0])],[(0,1)],[(0,2),(1,2)])
for P in [p16,p19]:
    print(exact(P))
