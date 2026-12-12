#!/usr/bin/env python3
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

# Compute actual projections for every labelled state, no quotient by S5.
@lru_cache(None)
def plus(A,B):
    return frozenset(a^b for a in A for b in B)
def projection(t):
    q=frozenset({0})
    states=[(q,frozenset({1<<i})) for i in range(t)]
    seen=set(states)
    sizes=Counter({1:t})
    checked=0
    i=0
    while i<len(states):
        p,v=states[i]
        for i2 in range(i+1):
            a,b=states[i2]
            checked+=1
            V=plus(p,b)|plus(v,a)
            if len(V)>6: continue
            h=0
            for x in p|v|a|b:
                h|=x
            assert h!=(1<<t)-1
            P=plus(v,b)
            if len(P)>6: continue
            n=(P,V)
            if n not in seen:
                seen.add(n)
                states.append(n)
                sizes[h.bit_count()]+=1
        i+=1
    assert sizes=={1:5,2:20,3:170,4:675}
    print("independent exact labelled projection closure",checked,"joins,",len(states),"states; five-support low<7 absent")

def span(A):
    z={0}
    for a in A:
        z|={x^a for x in z}
    return z

def high_hit():
    E=set(range(16))
    B0={0,1,2,4,8}
    bases=[b for b in combinations(range(1,16),4) if len(span(b))==16]
    assert len(bases)==840
    n=0
    maxbad=0
    for extras in combinations(E-B0,2):
        D=B0|set(extras)
        # Select complementary two-spaces rather than using four output-coset
        # indices: all 16 points must lie in some translate of the plane.
        good={x:set() for x in E-{0}}
        for x,y in combinations(E-{0},2):
            if len({d^t for d in D for t in (0,x,y,x^y)})==16:
                good[x].add(y)
                good[y].add(x)
        for X in bases:
            bad=E-{0}
            for x in X:
                bad=bad-good[x]
            size=len(span(bad))
            assert size<16
            maxbad=max(maxbad,size)
            n+=1
    assert n==46200
    print("E4 basis+extras / two high factors",n,"positive cases; maximal bad span",maxbad)

def palette():
    for m in range(32):
        # Independently try literal palette permutations by composing child recodings.
        # Composition tracks transported local A, B, C in the global output frame.
        def walk(j, rec, a, b):
            if j==6: return (a,b,rec[0])==(4,2,2)
            layer= [(rec,a,b)]
            if j and m>>(j-1)&1:
                layer=[((rec[1],rec[0],rec[2]),a,b),((rec[2],rec[0],rec[1]),a,b)]
            for rr,aa,bb in layer:
                for mode in (0,1):
                    chosen=rr[2] if not mode else rr[1]
                    if chosen==2: continue
                    new=(rr[1],rr[0],rr[2]) if not mode else (rr[2],rr[0],rr[1])
                    if walk(j+1,new,aa+(chosen==0),bb+(chosen==1)):return True
            return False
        assert any(walk(0,rec,0,0) for rec in __import__('itertools').permutations(range(3)))
    print("independent literal palette success 32/32, target 4+2 with final transported A third")

if __name__=='__main__':
    projection(5)
    high_hit()
    palette()
