from itertools import combinations, permutations, product
from math import factorial
from random import Random
from collections import Counter

def parts(n=4):
    out=[((),1)]
    for _ in range(n):
        out=[(p+(i,),0) for p,_ in out for i in range(2+max(p,default=-1))]
    return [(p,prod((-1)**(t-1)*factorial(t-1) for t in Counter(p).values())) for p,_ in out]

def prod(x):
    y=1
    for a in x: y*=a
    return y

def query(L,R):
    return tuple(tuple(sorted({R[j] for i in range(4) if L[i]==l for j in (i,(i+1)%4)})) for l in range(max(L)+1))

def masks(Q):
    for m in product(*[range(1<<len(scope)) for scope in Q]):
        yield tuple(tuple(x for j,x in enumerate(scope) if s>>j&1) for scope,s in zip(Q,m))

def classifier(S,b):
    high=[t for t in S if len(t)>2]
    if high:
        assert len(S)<=3
        if len(high)>1:
            assert len(S)==2
            return "two-factors"
        if len(high[0])==4:
            assert all(set(t)<=set(high[0]) for t in S)
            return "full"
        assert len(high[0])==3 and b<=4
        edgeoutside=[t for t in S if len(t)==2 and not set(t)<=set(high[0])]
        return "requested-triangle" if len(set(edgeoutside))==2 else "outside-star"
    edges={t for t in S if len(t)==2}
    degree=Counter(x for t in edges for x in t)
    if len(edges)==4 and sorted(degree.values())==[2]*4:
        assert b==4 and len(S)==4 and all(len(t)==2 for t in S)
        return "four-cycle"
    triangle=any({(i,j),(i,k),(j,k)}<=edges for i,j,k in combinations(range(b),3))
    return "triangle" if triangle else "forest"

def factors(Q,S,B,C,a):
    F=[]
    for scope,selected,typ in zip(Q,S,a):
        W=Counter()
        for i,row in enumerate(B):
            if row[-1]!=typ: continue
            E={j:x-C[typ][j] for j,x in enumerate(row[:-1]) if x!=C[typ][j]}
            for tup in product(E,repeat=len(selected)):
                W[tup]+=prod(E[j] for j in tup)
        F.append((selected,W,tuple(x for x in scope if x not in selected),C[typ]))
    return F

def eval_F(F,x):
    return prod(W[tuple(x[i] for i in S)]*prod(c[x[i]] for i in U) for S,W,U,c in F)

def mycount(B,C,tag,pairs):
    n=len(C[0]); tagged=[tuple(row)+(t,) for row,t in zip(B,tag)]
    total=0
    from functools import lru_cache
    @lru_cache(None)
    def local(width,vals):
        scope=tuple(range(width))
        return sum(eval_F(factors((scope,),(tuple(i for i in scope if m>>i&1),),tagged,C,(j,)),vals)
                   for j in range(len(C)) for m in range(1<<width))
    for L,s,R,t,Q in pairs:
        h=0
        # Factored implementation: sum masks separately on each left block.
        K=len(C)
        for scope in Q:
            assert tuple(sorted(set(scope)))==scope
        for x in product(range(n),repeat=max(R)+1):
            h+=prod(local(len(scope),tuple(x[i] for i in scope)) for scope in Q)
        total+=s*t*h
    assert total%8==0 and total>=0
    return total//8

def literal(B):
    # Orient from the smallest selected column and keep one of the two
    # directions. The row injection is independent of the column injection.
    n=len(B[0]); N=[{i for i,row in enumerate(B) if row[j]} for j in range(n)]
    val=0
    for first,*tail in combinations(range(n),4):
        for a,b,c in permutations(tail):
            if a>c: continue
            x=(first,a,b,c)
            val+=sum(len(set(t))==4 for t in product(*(N[x[j]]&N[x[(j+1)%4]] for j in range(4))))
    return val


def sweep_cycle(G):
    score=0
    order={u:(len(adj),u) for u,adj in enumerate(G)}
    for v,adj in enumerate(G):
        H=Counter()
        for x,w in adj.items():
            if order[x]>=order[v]: continue
            for u,z in G[x].items():
                if order[u]>=order[v]: continue
                q=w*z
                score+=H[u]*q
                H[u]+=q
    return score

def brute_weighted(G):
    n=len(G); total=0
    for a,*tail in combinations(range(n),4):
        for b,c,d in permutations(tail):
            if b<d:
                total+=prod(G[u].get(v,0) for u,v in [(a,b),(b,c),(c,d),(d,a)])
    return total

def typed_control(rng):
    for _ in range(160):
        q=rng.randrange(1,6); G=[{} for _ in range(4*q)]
        A=[{} for _ in range(4)]
        for i in range(4):
            for u,v in product(range(q),repeat=2):
                if rng.randrange(3): continue
                w=rng.choice([-3,-2,-1,1,2,3]); x=i*q+u; y=((i+1)%4)*q+v
                A[i][u,v]=w
                G[x][y]=G[y][x]=w
        assert sweep_cycle(G)==brute_weighted(G)
        trace=sum(prod(A[i].get((t[i],t[(i+1)%4]),0) for i in range(4))
                  for t in product(range(q),repeat=4))
        val=0
        for mask in range(16):
            X=[{u:w for u,w in row.items() if mask>>(u//q)&1} if mask>>(v//q)&1 else {}
               for v,row in enumerate(G)]
            val+=(-1)**mask.bit_count()*sweep_cycle(X)
        assert val==trace
    print('PASS signed typed C4 wedge and inclusion-exclusion versus literal and direct product: 160')

if __name__=='__main__':
    rng=Random(145237); pairs=[(L,s,R,t,query(L,R)) for L,s in parts() for R,t in parts()]
    modes=Counter()
    for L,s,R,t,Q in pairs:
        for S in masks(Q):
            mode=classifier(S,max(R)+1)
            if mode=="four-cycle": assert S==Q and len(set(L))==len(set(R))==4
            modes[mode]+=1
    print('PASS exhaustive quotient/mask classification:',dict(sorted(modes.items())))
    tests=[]
    tests.append(([[1]*4 for _ in range(4)],[[1]*4],[0]*4))
    tests.append(([[int(j in (i,(i+1)%4)) for j in range(4)] for i in range(4)],[[0]*4],[0]*4))
    for _ in range(14):
        p,n,k=rng.randrange(4,7),rng.randrange(4,6),rng.randrange(1,4)
        C=[[rng.randrange(2) for j in range(n)] for i in range(k)]
        tag=[rng.randrange(k) for _ in range(p)]
        B=[C[t][:] for t in tag]
        for row in B:
            for j in rng.sample(range(n),rng.randrange(n+1)): row[j]^=1
        tests.append((B,C,tag))
    for B,C,tag in tests:
        assert mycount(B,C,tag,pairs)==literal(B)
    print('PASS full partition/Mobius C8 versus literal distinct counts:',len(tests))
    for _ in range(200):
        p=rng.randrange(3,14)
        A=[(i,j) for i in range(p) for j in range(p,2*p) if rng.randrange(4)==0]
        if not A: continue
        B=[[1]+[int(i in edge) for i in range(2*p)] for edge in A]
        N=[set() for i in range(2*p)]
        for x,y in A: N[x].add(y); N[y].add(x)
        exc=sum(sum((len(N[a])-1)*(len(N[c])-1) for a,c in combinations(k,2)) for k in N)
        ans=sum(len(N[x]&N[y])*(len(N[x]&N[y])-1)//2 for x,y in combinations(range(p),2))
        assert literal(B)-exc==ans
    print('PASS bipartite sparse converse, seed 145237')
    typed_control(rng)

def dgen(N,E):
    adj=[set() for _ in range(N)]
    for x,y in E:
        adj[x].add(y); adj[y].add(x)
    alive=set(range(N)); d=0
    while alive:
        u=min(alive,key=lambda i:len(adj[i]))
        d=max(d,len(adj[u]))
        for v in adj[u]: adj[v].remove(u)
        alive.remove(u)
    return d

def support(E):
    return {xy for row in E for xy in combinations(sorted(row),2)}

if __name__=='__main__':
    for n in range(8,115):
        groups=n//4
        # One omission and one private insertion at the true center.
        rows=[{i%groups,groups+i} for i in range(n)]
        R=support(rows)
        root=rows[rng.randrange(n)]
        R2=support([row^root for row in rows])
        assert dgen(n+groups,R)==1
        assert all(x in root or y in root or (x,y) in R for x,y in R2)
        assert dgen(n+groups,R2)<=3
    print('PASS first-row prototype and residual degeneracy bound on growing-rank fixtures: 107')
