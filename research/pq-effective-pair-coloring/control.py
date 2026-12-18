from itertools import combinations, permutations, product
from collections import Counter

def pairs(n): return list(combinations(range(n),2))
def edges(n,M): return [p for j,p in enumerate(pairs(n)) if (M>>j)&1]
def connected(n,M):
    R={0}; E=edges(n,M)
    for _ in range(n):
        R |= {x for x,y in E if y in R}|{y for x,y in E if x in R}
    return len(R)==n
def feasible(n,q,E,F):
    return any(all(c[x]!=c[y] for x,y in E)
               and all(c[x]==c[y] for x,y in F)
               for tail in product(range(q),repeat=n-1) for c in [(0,)+tail])

# Exhaust all normalized nonce permutations for connected instances.
# Extract qualification/privacy directly from literal conditional
# pair histograms; do not use the proof's equality criterion here.
literal=checked=0
for q,n in [(2,5),(3,4)]:
    idp=tuple(range(q))
    rows=[(idp,)+p for p in product(list(permutations(range(q))),repeat=q-1)]
    signatures=set()
    for fs in product(rows,repeat=n-1):
        allfs=((idp,)*q,)+fs
        E=F=0
        for j,(u,v) in enumerate(pairs(n)):
            table=[Counter((allfs[u][key][t],allfs[v][key][t])
                         for t in range(q)) for key in range(q)]
            if len(set().union(*table))==q*q: E|=1<<j
            if all(t==table[0] for t in table): F|=1<<j
        signatures.add((E,F)); literal+=1
    P=len(pairs(n))
    for M in range(1<<P):
        if not connected(n,M): continue
        e=edges(n,M)
        # F containing a direct edge is a trivial conflict: include it.
        possible_priv=set()
        for E,F in signatures:
            if (E&M)==M:
                possible_priv |= {v for v in range(1<<P) if v&F==v}
        for f in range(1<<P):
            assert (f in possible_priv)==feasible(n,q,e,edges(n,f))
            checked+=1
print('literal connected normalized codebooks',literal)
print('exact pair-recovery and pair-privacy policies',checked)

# 4-worker and 5-worker edge patches. One faulty identity with every
# reply present removes two possible identities in effective families.
for n,c in [(4,2),(5,3)]:
    U=set(range(n))
    B=[set()] + [{i} for i in U]
    clos={tuple(sorted(U-(x|y))) for x,y in product(B,repeat=2)}
    mins={x for x in clos if not any(set(y)<set(x) for y in clos)}
    assert mins==set(combinations(range(n),c))
print('symbolic bounded-fault effective family checks',2)

# Independent GF(4) controls for the 5-share, 3-threshold hyperoval.
def mul(x,y):
    r=0
    while y:
        if y&1: r^=x
        y>>=1; x=(x<<1)^((x>>1)*7)
    return r
def eval4(row,u):
    return mul(row[0],u[0])^mul(row[1],u[1])^mul(row[2],u[2])
S=(0,0,1)
H=[(1,t,mul(t,t)) for t in range(4)] + [(0,1,0), S]
worlds=list(product(range(4),repeat=3))
for C in combinations(H,3):
    assert len({tuple(eval4(row,w) for row in C) for w in worlds})==64
for F in combinations(H[:-1],2):
    hist=[Counter(tuple(eval4(row,w) for row in F)
                  for w in worlds if eval4(S,w)==k) for k in range(4)]
    assert all(h==hist[0] for h in hist)
r=range(5)
assert not feasible(5,4,pairs(5),[])
core=0; next_id=6; groups=[]
for u,v in pairs(5):
    groups.append((core,1+u,1+v,next_id,next_id+1)); next_id+=2
link={e for G in groups for e in combinations(G[1:],2)}
assert len(groups)==10 and next_id==26
assert {(u+1,v+1) for u,v in pairs(5)}<=link
print('GF4 hyperoval triple ranks',20,'local private pairs',10,
      'global impossible patch domains',len(groups))

# Literal cross-component observations with independent pads.
private=supported=0
for O in range(16):
    U=[i for i in range(4) if O>>i&1]
    Ts=[]
    for K in (0,1):
        table=Counter()
        for a,b in product(range(2),repeat=2):
            word=(a,a^K,b,b^K)
            table[tuple(word[i] for i in U)]+=1
        Ts.append(table)
    ok=not ({0,1}<=set(U) or {2,3}<=set(U))
    assert (Ts[0]==Ts[1])==ok
    private+=ok; supported+=len(Ts[0])+len(Ts[1])
print('two-component private views',private,'literal supports',supported)
