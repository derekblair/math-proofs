#!/usr/bin/env python3
"""Independent literal packed Klein-four, exact cap-4 profile/cut frontier."""
from collections import defaultdict, Counter
from functools import cache
from itertools import product, combinations_with_replacement, permutations
M=3; FULL=7; GS=6
P=((0,1,2,3),(0,2,1,3),(0,3,1,2),(0,1,3,2))

def relabel(x, dest, axes):
    return sum(axes[(x>>(2*i))&3]<<(2*j) for i,j in enumerate(dest))
@cache
def forkprofile(x,y):
    return frozenset(a^b for i,j in ((1,2),(2,1)) for a in
        (relabel(a,range(3),P[i]) for a in x)
        for b in (relabel(b,range(3),P[j]) for b in y))

def fork(A,B):
    u,f,a=A;v,g,b=B
    cut=tuple(min(4,a[i]+b[i],1+a[i^1]+b[i^1]) for i in range(len(a)))
    return u|v,forkprofile(f,g),cut

def leaf(i):
    return (1<<i, frozenset([1<<(2*i)]),
        tuple(int(((mask>>i)&1)!=p) for mask in range(1,4) for p in range(2)))

def dom(A,B):
    # A physically usable in place of B in a candidate no-flow context.
    return A[0]==B[0] and A[1]<=B[1] and all(a>=b for a,b in zip(A[2],B[2]))

def frontier():
    S=defaultdict(list)
    def add(A):
        c=S[A[0]]
        if any(dom(B,A) for B in c):return False
        S[A[0]]=[B for B in c if not dom(A,B)]+[A]
        return True
    for i in range(3):add(leaf(i))
    changes=True
    while changes:
        changes=False
        whole=[a for q in S.values() for a in q]
        for a,b in combinations_with_replacement(whole,2):
            changes|=add(fork(a,b))
    whole=[a for q in S.values() for a in q]
    assert all(any(dom(c,res) for c in S[res[0]]) for a,b in combinations_with_replacement(whole,2)
        for res in [fork(a,b)])
    return S

def cutLookup(r, mask, labels):
    local=sum(1<<j for j,k in enumerate(labels) if mask>>k&1)
    if local==0:return 0,1
    if local==(1<<len(labels))-1:return 1,0
    if local<4:return r[2][2*(local-1):2*local]
    loc=7^local
    return r[2][2*(loc-1):2*loc][::-1]

def terminal(S):
    inc={}
    allm=(1<<GS)-1
    supp=[i for i in range(1,allm+1) if i.bit_count()<=3]
    for ss in combinations_with_replacement(supp,3):
        if ss[0]|ss[1]|ss[2]!=allm:continue
        w=[sum(((m>>j)&1)<<i for i,m in enumerate(ss)) for j in range(GS)]
        signature=min(tuple(sorted(sum((x>>i&1)<<p[i] for i in range(3)) for x in w))
            for p in permutations(range(3)))
        if signature not in inc:inc[signature]=ss
    good=Counter(); groups=Counter()
    for sig,ml in inc.items():
        sizes=tuple(m.bit_count() for m in ml)
        groups[sizes]+=1
        rows=[]
        for j,m in enumerate(ml):
            lab=tuple(i for i in range(GS)if m>>i&1)
            rows.append([(frozenset(relabel(x,lab,P[j]) for x in r[1]),
                tuple(y for c in range(1,32) for y in cutLookup(r,c,lab)),r) for r in S[(1<<len(lab))-1]])
        A,B,C=rows
        # independent simple exact terminal predicate; no bitset inverse query.
        for f,cu,_ in A:
            for g,cv,_ in B:
                need=tuple(4-a-b for a,b in zip(cu,cv))
                possible=[(h,cw)for h,cw,_ in C if all(x>=y for x,y in zip(cw,need))]
                if not possible:continue
                fg=frozenset(x^y for x,y in product(f,g))
                for h,_ in possible:
                    assert fg&h, ('counterexample',sig,ml)
                    good[tuple(sorted(sizes))]+=1
    assert len(inc)==15 and sum(good.values())==164
    print('independent',len(inc),sum(good.values()),sorted(good.items()))

if __name__=='__main__':
    S=frontier()
    assert [(i,len(S[i])) for i in range(1,8)]==[(1,1),(2,1),(3,4),(4,1),(5,4),(6,4),(7,70)]
    terminal(S)
