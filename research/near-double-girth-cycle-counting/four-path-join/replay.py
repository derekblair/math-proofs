from itertools import combinations, product
from collections import defaultdict, Counter
from random import Random
from math import comb, factorial
from pasch import count as contract, brute as brute_contract, PAIRS, PORTS

def graph(n,edges):
    g=[set() for _ in range(n)]
    for a,b in edges:g[a].add(b);g[b].add(a)
    return g
def paths(G,k):
    def extend(p):
        if len(p)==k+1:yield p;return
        for v in G[p[-1]]-set(p):yield from extend(p+(v,))
    for v in range(len(G)):yield from extend((v,))
def adjacent(i,j):return (i-j)%4 in (1,3)
def glue(p,i,j):
    if (i+1)%4==j:return p[-1]
    if (i-1)%4==j:return p[0]
    return None
def feats(p,skip):
    return tuple(sorted([(0,x) for x in p if x!=skip]+
        [(1,min(x,y),max(x,y)) for x,y in zip(p,p[1:]) if x!=skip and y!=skip]))
def coeff(R,u,w):
    def kill(x):
        z=1
        for j in range(1,R+1):z*=j-x
        return z
    return sum((-1)**(u+w-i-j)*comb(u,i)*comb(w,j)*kill(i-j)
            for i in range(u+1) for j in range(w+1))
def overlap(p,q,skip):
    vertices=(set(p)&set(q))-{skip}
    adj={v:set() for v in vertices}
    e=lambda p: {frozenset((x,y)) for x,y in zip(p,p[1:]) if x!=skip and y!=skip}
    for x,y in e(p)&e(q):adj[x].add(y);adj[y].add(x)
    k=0;s=set(vertices)
    while s:
        k+=1;Q=[s.pop()]
        while Q:
            for v in adj[Q.pop()]&s:s.remove(v);Q.append(v)
    assert k==sum(1 if f[0]==0 else -1 for f in set(feats(p,skip))&set(feats(q,skip)))
    return k
def audited_caps(T):
    R={};diag=opp=0
    for i,j in PAIRS:
        mx=0
        groups=defaultdict(list)
        for q in T[j]:groups[glue(q,j,i)].append(q)
        for p in T[i]:
            for q in groups[glue(p,i,j)]:
                t=overlap(p,q,glue(p,i,j))
                mx=max(t,mx)
                if adjacent(i,j):diag+=int(t>0)
                else:opp+=int(t>0)
        R[i,j]=mx
    return R,diag,opp
def cycles_four(G,h):
    T=[list(paths(G,(h+i)//4)) for i in range(4)]
    R,diag,opp=audited_caps(T)  # Test-only pair audit; proof gives analytic cap.
    S=[]
    for i in range(4):
        S.append(Counter())
        for p in T[i]:
            arrays=[]
            for j in PORTS[i]:
                r=R[min(i,j),max(i,j)]
                anchor=glue(p,i,j); F=feats(p,anchor)
                a=[]
                for k in range(r+1):
                    for sub in combinations(F,k):
                        n=sum(f[0] for f in sub)
                        w=coeff(r,k-n,n) if i<j else 1
                        if w:a.append(((anchor,sub),w))
                arrays.append(a)
            for ((a,x),(b,y),(c,z)) in product(*arrays):S[i][a,b,c]+=x*y*z
    N=contract(S)
    Q=2*h
    for r in R.values():Q*=factorial(r)
    assert N%Q==0
    return N//Q,diag,opp
def brute(G,h):
    return sum(p[0] in G[p[-1]] for p in paths(G,h-1))//(2*h)
def ring(n):return [(i,(i+1)%n) for i in range(n)]
fixtures=[('C5',graph(5,ring(5)),5),('C7',graph(7,ring(7)),7),
 ('C8',graph(8,ring(8)),8),('cube',graph(8,[(i,i^b) for i in range(8) for b in (1,2,4) if i<(i^b)]),8),
 ('split figure-eight',graph(7,[(0,1),(1,2),(2,3),(3,0),(0,4),(4,5),(5,6),(6,0)]),8)]
F=fixtures[-1][1]
walk=(3,0,4,5,6,0,1,2,3)
A=[walk[2*i:2*i+3] for i in range(4)]
assert all(y in F[x] for x,y in zip(walk,walk[1:]))
assert all(not overlap(A[i],A[j],glue(A[i],i,j)) for i,j in PAIRS if adjacent(i,j))
assert overlap(A[0],A[2],None)==1 and overlap(A[1],A[3],None)==0
rng=Random(164109)
for i in range(12):
    n=6+i%3;G=graph(n,[(u,v) for u in range(n) for v in range(u) if rng.randrange(3)==0])
    fixtures.append(('seeded '+str(i),G,4+i%5))
d=o=positive=0
for name,G,h in fixtures:
    ans,da,oa=cycles_four(G,h)
    assert ans==brute(G,h),(name,ans)
    d+=da;o+=oa;positive+=int(ans>0)
    if not name.startswith('seeded'):print(name,h,ans,da,oa,flush=True)
print(f'PASS {len(fixtures)} independent simple-cycle totals, {positive} positive; {d} illegal adjacent and {o} illegal opposite pair checks')
tested=Counter()
for i in range(40):
    T=[{v:rng.randint(-3,3) for v in product(range(3),repeat=3) if rng.randrange(3)==0} for j in range(4)]
    b=brute_contract(T)
    for thresholds in [(1,1,2),(2,3,1),(50,50,50)]:
        assert contract(T,thresholds,tested)==b
assert tested['all-heavy'] and tested['light']
print('Signed contraction controls: 120 exact comparisons,',dict(tested))
