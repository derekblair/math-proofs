from itertools import product, permutations, combinations
from collections import Counter
from random import Random
from math import prod
from density import solve,plans,ceil_root,supports
from core import count,prepare,constants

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

def tensor_test(R,b,selected):
    n=len(R);h=n-b;P=prepare(R,b);only=[P[i][0] for i in selected]
    col={tuple(sorted(e)):i for i,C in enumerate(only) for e in C}
    ell=len(only);d,Delta=supports(only,h)
    A=[v for v in permutations(range(h),4)
       if tuple(sorted(v[:2])) in col
       and col[tuple(sorted(v[:2]))]==col.get(tuple(sorted(v[2:])))]
    assert len(A)<=4*ell*d*d
    for I in [(0,),(1,),(2,),(3,),(0,1),(0,2),(0,3)]:
        J=tuple(j for j in range(4) if j not in I)
        X=Counter(tuple(v[i] for i in I) for v in A)
        Y=Counter(tuple(v[j] for j in J) for v in A)
        rx=max(X.values(),default=0);ry=max(Y.values(),default=0)
        if len(I)==1:assert rx<=2*Delta*d and ry<=1
        elif I==(0,1):assert rx<=2*d and ry<=2*d
        else:assert rx<=Delta and ry<=Delta
    # Read-k is evaluated over its actual scopes and a direct rational Finner inequality.
    reads=[0]*h
    for C in only:
        for u in {v for e in C for v in e}:reads[u]+=1
    assert max(reads,default=0)<=Delta<=ell
    if Delta==0:return 0
    S=[tuple(sum(x[u]*x[v] for u,v in C) for C in only) for x in product((-1,0,1),repeat=h)]
    for M in (0,1,2):
        grid=len(S)
        seen=Counter(sum(abs(v)>M for v in C) for C in S)
        left=sum(num*2**hits for hits,num in seen.items())
        right=prod(sum(2**(Delta*(abs(C[c])>M)) for C in S) for c in range(ell))
        assert left**Delta*grid**(ell-Delta)<=right
    return len(S)

for k in (2,3,4):
    for n in range(1000):
        t=ceil_root(n,k)
        assert t**k>=n and (n==0 or (t-1)**k<n)
print('integer radius scale certificates',3000)
rng=Random(12487)
tested=points=counts=0
for order,build in [(4,circular),(6,circular),(8,circular),(8,xor)]:
    for root in (0,order-1):
        R=build(order,root);n=len(R)
        for J in [R]+[[[e for e in C if rng.randrange(3)] for C in R] for _ in range(4)]:
            for b in (0,1):
                for L in (list(range(n)), [i for i in range(n) if i%2==0], [i for i,C in enumerate(J) if len(C)<=2]):
                    points+=tensor_test(J,b,L);tested+=1
            v=literal(J)
            assert solve(J,audit=True)==v
            # Nontrivial artificial radii exercise the common range pruning on these small n.
            assert count(J,1,1,audit=True)[0]==v
            for save,kind,b,M,detail in plans(J):
                if kind!='unequal':assert count(J,b,M,audit=True)[0]==v
            counts+=1
print('cohort tensor/read-k tests',tested,'grid tuples',points)
print('exact count and portfolio tests',counts)
from math import isqrt,gcd
def field_example(t,p):
    q=1<<t;n=q-1
    def mul(x,y):
        z=0
        while y:
            if y&1:z^=x
            y>>=1;x<<=1
            if x&q:x^=p
        return z
    powers=[1]
    for _ in range(n):powers.append(mul(2,powers[-1]))
    assert len(set(powers[:-1]))==n and powers[-1]==1
    ratios=[j for j in range(1,n//2+1) if gcd(j,n)==1]
    d=isqrt(n)//2
    assert len(ratios)>=d>=1
    R=[[] for _ in range(n)];all_edges=set()
    for j in ratios[:d]:
        cycle=[powers[(j*i)%n] for i in range(n)]
        assert len(set(cycle))==n
        colors=[]
        for x,y in zip(cycle,cycle[1:]+cycle[:1]):
            e=tuple(sorted((x-1,y-1)));assert e not in all_edges
            all_edges.add(e);colors.append(x^y);R[(x^y)-1].append(e)
        assert sorted(colors)==list(range(1,n+1))
    assert all(len(C)==d and len({x for e in C for x in e})==2*d for C in R)
    assert supports(R,n)==(d,2*d)
    print('actual intermediate family',n,d,2*d,len(all_edges))
for t,p in [(4,0b10011),(5,0b100101),(6,0b1000011)]:field_example(t,p)
