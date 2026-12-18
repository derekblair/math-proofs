from itertools import product
from collections import Counter
from random import Random
from math import comb
from shift_sieve import Field,BETAS,count,prepare,constants,assignments,choose,tail_table,exact_bases

def circular(q,root):
    a=list(range(q));R=[]
    mp={v:k for k,v in enumerate(x for x in range(q) if x!=root)}
    for _ in range(q-1):
        R.append([(mp[a[i]],mp[a[-1-i]]) for i in range(q//2) if root not in (a[i],a[-1-i])])
        a=[a[0],a[-1]]+a[1:-1]
    return R

def xor(q,root):
    mp={v:k for k,v in enumerate(x for x in range(q) if x!=root)}
    return [[(mp[u],mp[u^j]) for u in range(q) if u<u^j and root not in (u,u^j)] for j in range(1,q)]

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

def restricted(R,k):
    n=0;out=[]
    for C in R:
        a=[]
        for e in C:
            if k>>n&1:a.append(e)
            n+=1
        out.append(a)
    return out

def powf(F,x,n):
    p=1
    for _ in range(n):p=F.mul[p][x]
    return p

for q in BETAS:
    F=Field(q)
    for grid in product(range(q),repeat=3):
        if len(set(grid))<3:continue
        W=F.weight(grid)
        for e,expect in enumerate([0,0,1]):
            v=0
            for a,b in zip(grid,W):v=F.add[v][F.mul[b][powf(F,a,e)]]
            assert v==expect
    T=tail_table(12,q)
    for m in range(13):
        for k in range(13): assert T[m][k]==sum(comb(m,i)*(q-1)**(m-i) for i in range(min(k,m)+1))
print('all three-point field moments and 507 independent binomial tails',exact_bases())

# Verify every branch of the shift-tree count for a small explicit restriction.
R=circular(4,0)
for q in BETAS:
    F=Field(q);G=(0,1,2);W=F.weight(G);b=1
    P=prepare(R,b)
    xs=[constants(P,h,F) for h,_ in assignments(F,G,W,2)]
    a,live,trace=choose(P,b,F,G,W)
    ex=lambda v:sum(sum(x==y for x,y in zip(p,v))<=2*b for p in xs)
    for i,(num,den) in enumerate(trace):
        remaining=list(product(range(q),repeat=len(R)-i-1))
        sums=[sum(ex(tuple(a[:i])+(v,)+w) for w in remaining) for v in range(q)]
        assert min(sums)==sums[a[i]]==num and den==len(remaining)
    assert live==ex(a)
print('conditional scores exhaustively checked over all shift completions')

small=0;shifts=0
rng=Random(442167)
for q in BETAS:
    F=Field(q)
    for order in (4,6):
        R=circular(order,0);n=len(R)
        for k in range(1<<sum(map(len,R))):
            C=restricted(R,k)
            # The multivariate capped evaluator is only an independent test oracle.
            b=1+(k&1) if order==4 else 1
            d=literal(C)
            assert d==dp(C)
            char=2 if q==4 else q
            # Exhaust all 1,032 graph restrictions for field arithmetic and pruning,
            # with independently sampled shifts; exercise conditional choice too.
            shift=tuple(rng.randrange(q) for _ in R)
            val,_=count(C,q,b,shift=shift,audit=True);assert val==d%char
            small+=1
            if k%41==0 or order==4:
                got,_=count(C,q,b,audit=True);assert got==d%char
                shifts+=1
print('exhaustive graph restrictions across 3 fields',small,'deterministic conditional runs',shifts)

full=[]
for q in BETAS:
    for order,func in [(6,circular),(8,circular),(8,xor),(10,circular)]:
        for root in (0,order-1):
            R=func(order,root);n=len(R);C=literal(R)
            assert C==dp(R)
            char=2 if q==4 else q
            G=(1,2,3) if q==4 else (1,2,4) if q==7 else (0,1,2)
            # Constant b=0 is allowed and stress-tests the inhomogeneous high filter.
            vals=[count(R,q,b,grid=G,audit=True)[0] for b in (0,2,n//2)]
            assert vals==[C%char]*3
            full.append((q,order,root,C//char if C%char==0 else -1))
print('full/different-root/split tests',len(full)*3,'even/divisible cases',sum(v>=0 for *_,v in full))

R=circular(8,0)
pzero=0
for q in BETAS:
    char=2 if q==4 else q
    found=None
    for _ in range(150):
        C=[[e for e in K if rng.randrange(5)] for K in R]
        Z=literal(C)
        if Z>0 and Z%char==0:
            found=(C,Z);break
    assert found is not None
    C,Z=found
    val,_=count(C,q,2,audit=True); assert val==0
    pzero+=1
print('positive underlying counts giving modular zero',pzero)
