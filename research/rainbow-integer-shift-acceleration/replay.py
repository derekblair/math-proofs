from itertools import product, permutations, combinations
from collections import Counter
from random import Random
from math import comb
from integer_sieve import count,tail_table,prepare,constants,choose,assignments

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

def tensor_test(R,b):
    n=len(R);h=n-b;P=prepare(R,b);only=[A for A,_,_ in P]
    col={tuple(sorted(e)):i for i,C in enumerate(only) for e in C}
    # Independent nested 4-vertex enumerate, not the edge-pair construction.
    A=[v for v in permutations(range(h),4)
       if tuple(sorted(v[:2])) in col
       and col[tuple(sorted(v[:2]))]==col.get(tuple(sorted(v[2:])))]
    for r in range(4):
        assert len({v[:r]+v[r+1:] for v in A})==len(A)
    for k in (1,2):
        for I in combinations(range(4),k):
            J=tuple(j for j in range(4) if j not in I)
            X=Counter(tuple(v[i] for i in I) for v in A)
            Y=Counter(tuple(v[j] for j in J) for v in A)
            rx=max(X.values(),default=0);ry=max(Y.values(),default=0)
            assert rx<=h**(3-k) and ry<=h**(3-len(J)) and rx*ry<=h*h
    pairings=Counter()
    for E in only:
        for e,f in combinations(E,2):
            v=tuple(sorted(e+f));assert len(set(v))==4;pairings[v]+=1
    assert max(pairings.values(),default=0)<=3
    assert sum(pairings.values())*8==len(A) <= h**3
    sq=4*sum(m*m for m in pairings.values())
    assert sq<=12*n*comb(n//2,2)
    def zs(H):
        from math import prod
        C=constants(P,H)
        diag=sum((H[u]*H[v])**2 for E in only for u,v in E)
        z=sum(c*c for c in C)-diag
        assert z*4==sum(prod(H[i] for i in v) for v in A)
        assert z==sum(2*m*prod(H[i] for i in v) for v,m in pairings.items())
        return z
    X=[zs(H) for H in product((-1,0,1),repeat=h)]
    Y=[zs(H) for H in product((-1,1),repeat=h)]
    for k in range(1,4):
        assert sum(x**(2*k) for x in X)*len(Y)<=sum(y**(2*k) for y in Y)*len(X)
    assert sum(y*y for y in Y)==sq*len(Y)
    assert sum(x*x for x in X)*81==16*sq*len(X)
    return len(X),len(Y)

G=[]
for n,make in [(4,circular),(6,circular),(8,circular),(8,xor),(10,circular)]:
 for root in (0,n-1):
    R=make(n,root)
    for b in (0,1):G.append(tensor_test(R,b))
print('tensor tiny controls',len(G),'ternary/Rademacher tuples',sum(x for x,y in G),sum(y for x,y in G))

# Evaluate all shift completions to check conditional expectation with ineligible colors.
R=circular(8,0);b=2;M=1;P=prepare(R,b);n=len(P)
V=[constants(P,H) for H,_ in assignments(n-b)]
assert any(any(abs(c)>M for c in C) for C in V)
s,live,start,tr=choose(P,b,M)
def live_count(a):
    return sum(sum(c==x for c,x in zip(C,a))<=2*b for C in V)
for j in range(n-3,n):
    other=list(product(range(-M,M+1),repeat=n-j-1))
    scores=[sum(live_count(s[:j]+(a,)+o) for o in other) for a in range(-M,M+1)]
    assert min(scores)==scores[s[j]+M]==tr[j][0]
    assert len(other)==tr[j][1]
assert live==live_count(s)
assert live*start[1]<=start[0]
for Q in (1,3,5,11):
    T=tail_table(10,Q)
    for m in range(11):
      for k in range(11):assert T[m][k]==sum(comb(m,j)*(Q-1)**(m-j) for j in range(min(k,m)+1))
print('conditional scores with ineligible colors, 484 tail numerators')

rng=Random(443867);all_cases=cond=0
for q in (4,6):
    R=circular(q,0);n=len(R)
    for k in range(1<<sum(map(len,R))):
        C=restricted(R,k);wanted=literal(C)
        assert wanted==dp(C)
        b=k%min(3,n);M=k%3
        a=[rng.randrange(-M,M+1) for _ in R]
        assert count(C,b,M,shift=a,audit=True)[0]==wanted
        all_cases+=1
        if q==4 or k%37==0:
            assert count(C,b,M,audit=True)[0]==wanted
            cond+=1
print('all exact integer restrictions',all_cases,'deterministic extra',cond)

extra=0
for q,make in [(8,circular),(8,xor),(10,circular)]:
    for z in (0,q-1):
        R=make(q,z);wanted=literal(R)
        assert wanted==dp(R)
        for b,M in [(0,0),(1,1),(2,2),(3,3)]:
            assert count(R,b,M,audit=True)[0]==wanted
            extra+=1
print('full root/factorization/split integer tests',extra)

# Concrete adversary to fixing a variable to one AFTER shifting: a 4-cycle
# on nonfixed vertices using four distinct colors, plus constant of color five.
R=circular(6,0);adj={frozenset(e):c for c,J in enumerate(R) for e in J}
for cycle in permutations((1,2,3,4)):
    es=list(zip(cycle,cycle[1:]+cycle[:1])); colors=[adj[frozenset(e)] for e in es]
    if len(set(colors))==4:break
else:raise AssertionError
missing,=set(range(5))-set(colors)
S=[[] for _ in R]
for c,e in zip(colors,es):S[c]=[e]
a=[0]*5;a[missing]=-1
# The shifted polynomial is exactly the four-cycle's product; fixing vertex 0
# to 1 would report 1, while its true all-five target is 0.
assert dp(S)==0 and count(S,1,1,shift=a,audit=True)[0]==0
print('inhomogeneous root-normalization counterexample',missing,cycle)
