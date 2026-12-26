from collections import Counter
from itertools import combinations, product
from random import Random

def subs(N): return [i for i in range(N+1) if i&N==i]
def ids(N): return [i for i in range(N.bit_length()) if N>>i&1]
def wt(N): return N.bit_count()

# Independent set enumeration: exact robust residual and post-erasure
# maxima for every symmetric n<=7 parameter tuple.
cases=0
for n in range(1,8):
    N=(1<<n)-1; sub=subs(N)
    for s,e in product(range(n+1),repeat=2):
        sym_c=max(0,n-s-2*e)
        # Availability representative; all others are permutations.
        A=(1<<(n-s))-1
        B=[x for x in subs(A) if wt(x)<=e]
        rem=min(wt(A&~(x|y)) for x,y in product(B,repeat=2))
        assert rem==sym_c
        C=(1<<rem)-1
        for d in range(n+1):
          for f,g in product(range(n+1),repeat=2):
            sym_w=max(f,n-d+min(d,g))
            candidate=n+1
            # Given C, let receipt signers D range over their relevant
            # overlap classes with C. Enumerate cached/dishonest union
            # weight separately on the two sides, not the closed formula.
            for a in range(min(rem,d)+1):
                if d-a>n-rem: continue
                for b in range(a+1):
                  if b>g: continue
                  candidate=min(candidate,a-b)
            # Live captures can consume any subset of C as well.
            live=min(wt(C&~W) for W in sub if wt(W)<=f)
            actual=min(live,candidate)
            assert actual==max(0,sym_c-sym_w)
            assert (actual>=1)==(n>=1+s+2*e+f and d>=1+s+2*e+g)
            cases+=1
print('uniform canonical effective-recovery and receipt profiles',cases)

# Literal perfect-secrecy and distinguishability controls for direct
# independent masks on disjoint recovery domains and exhaustive reply cuts.
# Two small groups use different reply/privilege thresholds.
def poly_code(q,n,s,e,w,key):
    b=len(key); assert b+w<=n-s-2*e
    for r in product(range(q),repeat=w):
        p=r+key
        yield tuple(sum(c*pow(x,i,q) for i,c in enumerate(p))%q for x in range(n))
K=[(x,) for x in range(5)]
G=[(4,0,1,1),(3,1,0,1)]
bookings=[]; local=0
for n,s,e,w in G:
    code={key:list(poly_code(5,n,s,e,w,key)) for key in K}
    curr=[]
    for C in combinations(range(n),n-s-2*e):
        seen={}
        for key,yz in code.items():
            for y in yz:
                z=tuple(y[i] for i in C)
                assert z not in seen or seen[z]==key
                seen[z]=key
                local+=1
    bookings.append(code)
prof=0
eligible=[[(i,) for i in range(n)]+[()] for n,*_ in G]
for W in product(*eligible):
    baseline=None
    for key in K:
        table=Counter(tuple(tuple(y[i] for i in w) for y,w in zip(ys,W))
                       for ys in product(*(C[key] for C in bookings)))
        if baseline is None: baseline=table
        assert table==baseline
        prof+=1
print('literal disjoint-domain residual codewords',local,'joint privacy tables',prof)

# Independently test monotone DNF access realization on arbitrary finite
# antichains. No crypto stack, no target connectivity.
rng=Random(151)
schemes=views=0
for it in range(110):
    n=4; N=(1<<n)-1; ss=subs(N)
    Cs=sorted(set(rng.randint(1,N) for _ in range(rng.randint(1,6))),key=wt)
    Cs=[C for C in Cs if all(C==D or C&D!=D for D in Cs)]
    if sum(wt(C)-1 for C in Cs)>7: continue
    tables={}
    for bit in range(2):
        words=[]
        for coins in product((0,1),repeat=sum(wt(C)-1 for C in Cs)):
            at=0; stores=[[] for j in range(n)]
            for C in Cs:
                J=ids(C); row=list(coins[at:at+len(J)-1]); at+=len(J)-1
                row.append(bit^(sum(row)%2))
                for i,value in zip(J,row): stores[i].append(value)
            words.append(tuple(map(tuple,stores)))
        tables[bit]=words
    for W in ss:
        dist=[Counter(tuple(s[i] for i in ids(W)) for s in tables[b]) for b in range(2)]
        if any(C&W==C for C in Cs):
            assert not set(dist[0])&set(dist[1])
        else:
            assert dist[0]==dist[1]
        views+=1
    schemes+=1
print('arbitrary-access DNF exact schemes',schemes,'projected views',views)
