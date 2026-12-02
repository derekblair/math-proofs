#!/usr/bin/env python3
from itertools import combinations, product, permutations
from random import Random

def paley(p):
    Q={j*j%p for j in range(1,p)}
    return lambda u,v:(v-u)%p in Q

pair_checks=0
for p in (23,31,43,47,59,67,71,79,83,103,107,127):
    m=(p-3)//4
    A=paley(p)
    full=set(range(p))
    W=full-{0}
    Q=2*m-2
    for x,y in combinations(W,2):
        if not A(x,y): x,y=y,x
        e=sum(A(z,x) and A(z,y) for z in full-{x,y})
        f=sum(A(x,z) and A(y,z) for z in full-{x,y})
        u=sum(A(x,z) and A(z,y) for z in full-{x,y})
        w=sum(A(y,z) and A(z,x) for z in full-{x,y})
        assert (e,f,u,w)==(m,m,m,m+1)
        rest=W-{x,y}
        e=sum(A(z,x) and A(z,y) for z in rest)
        f=sum(A(x,z) and A(y,z) for z in rest)
        u=sum(A(x,z) and A(z,y) for z in rest)
        w=sum(A(y,z) and A(z,x) for z in rest)
        assert Q-e>0 and Q-f>0 and Q-e+Q-f>min(u,w)
        assert sum(A(x,z) for z in W)>=Q+1 and sum(A(z,x) for z in W)>=Q+1
        assert sum(A(y,z) for z in W)>=Q+1 and sum(A(z,y) for z in W)>=Q+1
        pair_checks+=1

def actual_witness(p):
    A=paley(p); W=set(range(1,p)); need=(p-3)//4-1
    for c,d,s,t in permutations(sorted(W),4):
        if not(A(c,d) and A(s,c) and A(d,t)):continue
        free=W-{c,d,s,t}
        one={u for u in free if A(s,u)}
        two={u for u in free if A(u,t)}
        if min(len(one),len(two))<need or len(one|two)<2*need:continue
        left=(sorted(one-two)+sorted(one&two))[:need]
        right=sorted(two-set(left))[:need]
        assert len(left)==len(right)==need
        assert len(set([c,d,s,t]+left+right))==4+2*need
        assert all(A(s,u) for u in left) and all(A(u,t) for u in right)
        return c,d,s,t,left,right
    raise AssertionError('no witness')

def P(a):
    Q=M=0
    for v in sorted(a,reverse=True):
        Q=max(Q,M+2*v)
        M+=v+1
    return Q

rng=Random(271)
lists=[z for n in range(1,5) for z in product(range(1,9),repeat=n)
       if all(x>=y for x,y in zip(z,z[1:])) and P(z)<=2*z[0]+1]
short=[(L,R) for L in lists for R in lists]
long=[(tuple(sorted([rng.randrange(1,250)] + [rng.randrange(1,9) for _ in range(rng.randrange(20))],reverse=True)),
       tuple(sorted([rng.randrange(1,250)] + [rng.randrange(1,9) for _ in range(rng.randrange(20))],reverse=True)))
      for _ in range(60000)]
counts=[0,0,0,0]
outsideOld=None
for L,R in short+long:
    x=L[0]; y=R[0]; V=sum(L)+sum(R); q=len(L)+len(R); N=V+q+1
    if N<5:continue
    f,g=P(L),P(R)
    if f>2*x+1 or g>2*y+1:continue
    if 2*max(x,y)>N-2:
        counts[0]+=1
        continue
    if min(x,y)>=2 and V-x-y<=2*min(x,y)-q+1:
        counts[1]+=1
        continue
    K=2*N-2-f-g
    assert (3*N-2)*K>2*N*N-5*N+1,(L,R)
    counts[2+(min(x,y)==1)]+=1
print('Paley criterion failures, no false Sumner claim:',pair_checks)
print('Actual p=23 labeled embedding (c,d,s,t,source leaves,sink leaves):',actual_witness(23))
print('Near-first scalar floor/dominant/compatibility/one-unit controls:',counts)
