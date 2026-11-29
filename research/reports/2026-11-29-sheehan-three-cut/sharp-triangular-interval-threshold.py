"""Exact replay of the sharp five-triangle obstruction threshold."""
from collections import Counter
from itertools import product, combinations

GADGETS={5: ((0, 1, 0, 2, 1, 3, 1, 2, 4, 3, 2, 0, 4, 3, 4), (0, 1, 2, 3, 10, 11, 12, 8, 7, 6, 4, 5, 9, 13, 14)), 6: ((0, 1, 0, 2, 0, 1, 3, 1, 2, 4, 3, 5, 4, 2, 4, 5, 3, 5), (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 11, 10, 16, 17)), 7: ((0, 1, 0, 2, 0, 1, 3, 1, 2, 4, 2, 3, 5, 4, 6, 5, 3, 5, 6, 4, 6), (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 14, 15, 12, 13, 19, 20)), 8: ((0, 1, 0, 2, 0, 1, 3, 1, 2, 4, 2, 3, 5, 3, 4, 6, 5, 7, 6, 4, 6, 7, 5, 7), (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 18, 17, 16, 15, 20, 21, 22, 23)), 9: ((0, 1, 0, 2, 0, 1, 3, 1, 2, 4, 2, 3, 5, 3, 4, 6, 4, 5, 7, 6, 8, 7, 5, 7, 8, 6, 8), (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 24, 20, 19, 15, 25, 26))}

def pref(word):
    v=0;out=[v]
    for x in word:v^=1<<x;out.append(v)
    return out

def E(u,v):return tuple(sorted((u,v)))
def cutpair(a,b,w):
    t=[c for c in w if c in (a,b)]
    return sum(x!=y for x,y in zip(t,t[1:]+t[:1]))>=4

def allconnected(k,w):
    h={0}; todo=[0]
    while todo:
        a=todo.pop()
        for b in range(k):
            if b not in h and cutpair(a,b,w):h.add(b);todo.append(b)
    return len(h)==k

def build(k):
    q,r=divmod(k,5)
    ids=[5]*(q-1)+[5+r]
    colors=[];paths=[];prefix=0
    for d in ids:
        w,a=GADGETS[d]
        colors.extend(c+prefix for c in w)
        paths.append(tuple(j+3*prefix for j in a))
        prefix+=d
    bound=[];b=0
    for d in ids[:-1]:
        b+=3*d
        colors[b-1],colors[b]=colors[b],colors[b-1]
        bound.append(b)
    return colors,paths

def check(k):
    W,A=GADGETS[k]
    F=(1<<k)-1
    pp=pref(W)
    assert len(W)==3*k and Counter(W)=={i:3 for i in range(k)}
    assert len({min(x,F^x) for x in pp[:-1]})==len(W) and pp[-1]==F
    assert allconnected(k,W)
    assert W[0]!=W[-1] and all(a!=b for a,b in zip(W,W[1:]))
    assert sorted(A)==list(range(3*k)) and A!=tuple(range(3*k))
    assert A[:2]==(0,1) and A[-2:]==(3*k-2,3*k-1)
    assert all(abs(a-b)==1 or (0<a and 0<b and a<3*k-1 and b<3*k-1 and W[a]==W[b])
               for a,b in zip(A,A[1:]))

def check_lift(k):
    W,A=build(k);n=3*k;F=(1<<k)-1
    assert Counter(W)=={i:3 for i in range(k)}
    assert all(a!=b for a,b in zip(W,W[1:]+W[:1]))
    pp=pref(W)
    assert len({min(x,F^x) for x in pp[:-1]})==n
    assert allconnected(k,W)
    R={E(a,(a+1)%n) for a in range(n)}
    B={E(a,b) for a,b in combinations(range(n),2) if W[a]==W[b]}
    assert not R&B
    S=set()
    for bits in product((0,1),repeat=len(A)):
        p=[x for z,b in zip(A,bits) for x in (z if b else range(z[0],z[-1]+1))]
        assert len(p)==n and len(set(p))==n
        C={E(a,b) for a,b in zip(p,p[1:]+p[:1])}
        assert C<=R|B and len(C)==n
        S.add(frozenset(C))
    assert len(S)==1<<(k//5)
    return len(S)

if __name__=='__main__':
    for k in GADGETS:check(k)
    print('five exact sharp-threshold gadgets; mixed palettes',sum(check_lift(k) for k in range(5,31)),'explicit Hamilton cycles')
