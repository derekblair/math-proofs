from itertools import product
from collections import Counter
from fractions import Fraction
from random import Random
from math import prod
from sparse_sieve import (D_BOUNDS,PRIME_CAPS,rational_base,check_base,cert_crt_plan,integer,integer_half_small,padic,crt_count,
                           choose,suffix_table,coefficient_mod)
from core import assignments,prepare,constants

def circular(q,root):
    a=list(range(q));R=[]
    mp={v:k for k,v in enumerate(x for x in range(q) if x!=root)}
    for _ in range(q-1):
        R.append([(mp[a[i]],mp[a[-1-i]]) for i in range(q//2) if root not in (a[i],a[-1-i])])
        a=[a[0],a[-1]]+a[1:-1]
    return R

def literal(R):
    return sum(Counter(z for e in W for z in e)=={u:2 for u in range(len(R))}
               for W in product(*R))

def dp(R):
    n=len(R);M={(0,)*n:1}
    for c in R:
        T=Counter()
        for s,k in M.items():
            for x,y in c:
                if s[x]==2 or s[y]==2:continue
                q=list(s);q[x]+=1;q[y]+=1;T[tuple(q)]+=k
        M=T
    return M.get((2,)*n,0)

def mitm(R):
    if any(not r for r in R):return 0
    n=len(R);B=[[],[]];length=[1,1]
    for C in R:
        j=0 if length[0]<=length[1] else 1
        B[j].append(C);length[j]*=len(C)
    assert max(length)**2 <= prod(length)*max(map(len,R))
    def one(C):
        T=Counter()
        for z in product(*C):
            a=Counter(u for e in z for u in e)
            if max(a.values(),default=0)<=2:T[tuple(a[v] for v in range(n))]+=1
        return T
    A,B=map(one,B)
    return sum(x*B[tuple(2-w for w in s)] for s,x in A.items())

def restricted(R,k):
    n=0;out=[]
    for C in R:
        a=[]
        for e in C:
            if k>>n&1:a.append(e)
            n+=1
        out.append(a)
    return out

print('exact rational base checks', [ (D,rational_base(D)) for D in D_BOUNDS])
assert check_base(14,149,2952)==2952
for D,cap in PRIME_CAPS.items():
    P=cert_crt_plan(D)
    assert max(P)==cap
for D, cap, L in [(3,17,29970),(4,29,29982),(5,37,29986),(8,73,29993),(10,103,29995)]:
    # 3 exp(-9/(512p)) < 3/(1+9/(512p)).
    assert 3*512*cap*10000 < L*(512*cap+9)
print('exact logarithmic CRT plans and rational reciprocal base checks',PRIME_CAPS)

rng=Random(619401)
# Unequal ranges and exact conditional numerators checked by literal enumeration.
R=circular(8,0);b=2;n=len(R);P=prepare(R,b)
s=[len(A) for A,_,_ in P];Q=[range(-x,x+1) for x in s]
assert len(set(s))>1
hs=[constants(P,h) for h,w in assignments(n-b)]
u,c,v,t=choose(P,n-b,Q,lambda C:[x+y for x,y in zip(C,s)],2*b)
def live_count(a):
    return sum(sum(x==y for x,y in zip(a,C))<=2*b for C in hs)
for j in range(n-3,n):
    Ss=list(product(*Q[j+1:]))
    opts=[sum(live_count(tuple(u[:j])+(a,)+w) for w in Ss) for a in Q[j]]
    assert min(opts)==opts[u[j]+s[j]]==t[j][0] and len(Ss)==t[j][1]
assert c* v[1]<=v[0] and c==live_count(u)
for q in [(1,3,1,5),(3,3,7,5),(1,1,1),(7,)]:
    T=suffix_table(q)
    for j in range(len(q)+1):
        hits=Counter(sum(x==0 for x in C) for C in product(*(range(Q0) for Q0 in q[j:])))
        for k,x in enumerate(T[j]):assert x==sum(y for z,y in hits.items() if z<=k)
print('unequal-domain exact conditional completions and suffix tables')

cases=checks=cond=0
for q in (4,6):
    R=circular(q,0);n=len(R)
    for mask in range(1<<sum(map(len,R))):
        C=restricted(R,mask);wanted=literal(C)
        assert dp(C)==wanted==mitm(C)
        b=min(mask%3,n);P=prepare(C,b)
        s=[len(A) for A,_,_ in P];a=[rng.randrange(-v,v+1) for v in s]
        assert integer(C,b,shift=a,audit=True)[0]==wanted
        if mask%17==0 or q==4:
            assert integer(C,b,audit=True)[0]==wanted
            cond+=1
        # Independent random shifts even on restrictions with empty colors.
        for p,k in [(3,1),(3,2),(5,2)]:
            a=[rng.randrange(p) for _ in C]
            assert padic(C,p,k,b,shift=a,audit=True)[0]==wanted%(p**k)
            checks+=1
        cases+=1
print('exhaustive K4/K6 integer restrictions',cases,'p-adic residues',checks,'exact conditional cases',cond)

extra=[]
for q,root,sizes in [(8,0,[3,3,2,1,3,2,1]),(8,7,[3,1,3,2,1,2,3]),
                    (10,0,[4,4,3,2,1,3,4,2,1]),(10,9,[1,4,4,2,4,3,4,3,1]),
                    (10,0,[4]*9)]:
    C=[R[:s] for R,s in zip(circular(q,root),sizes)];wanted=dp(C)
    assert mitm(C)==wanted
    b=2
    assert integer(C,b,audit=True)[0]==wanted
    if 2*sum(x<=3 for x in sizes)>=len(sizes):
        assert integer_half_small(C,audit=True)[0]==wanted
    plans=[(3,3,b),(5,3,b),(7,3,b)]
    assert crt_count(C,plans,audit=True)==wanted
    extra.append((q,root,tuple(sizes),wanted))
print('mixed and dense actual CRT batches',extra)

# A real positive count can be 0 modulo a prime power.
for q in (8,10):
    R=circular(q,0);done=False
    for _ in range(350):
        C=[[e for e in K if rng.randrange(6)] for K in R]
        z=dp(C)
        if z and z%9==0:
            assert integer(C,2,audit=True)[0]==z
            assert padic(C,3,2,2,audit=True)[0]==0
            assert crt_count(C,[(3,2,2),(5,3,2),(7,3,2)],audit=True)==z
            done=True;break
    if done:break
assert done
print('positive but zero mod 9',z)

# Explicit actual counterexample to treating a p-vanishing factor as p^k-vanishing.
R=circular(4,0);P=prepare(R,0)
for sh in product(range(3),repeat=3):
    n=3;n0=n1=0
    for h,w in assignments(n):
        C=[c-a for c,a in zip(constants(P,h),sh)]
        cnt=sum(x%3==0 for x in C)
        if cnt<=1:n0+=w*coefficient_mod(C,P,h,0,9)
        if cnt==0:n1+=w*coefficient_mod(C,P,h,0,9)
    if (n0-n1)%9:
        mul=pow(2**n,-1,9)
        assert padic(R,3,2,0,sh,audit=True)[0]==n0*mul%9==1
        assert n1*mul%9!=1
        print('counterexample to naive prime-power cutoff',sh,n1*mul%9);break
else:raise AssertionError
