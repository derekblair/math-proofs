from itertools import product
from random import Random

V = list(product(range(3), repeat=3))
P = [v for v in V if next((c for c in v if c), 0) == 1]
def dot(x,y): return sum(a*b for a,b in zip(x,y)) % 3
def mul(k,v): return tuple(k*c%3 for c in v)
def add(x,y): return tuple((a+b)%3 for a,b in zip(x,y))
I = [[j for j,b in enumerate(P) if not dot(s,b)] for s in P]
R = []
for s in P:
    first = next(i for i,c in enumerate(s) if c)
    R.append([v for v in V if v[first]==0])
flags = [(s,b) for s in range(13) for b in I[s]]
common = {(s,t): next(iter(set(I[s])&set(I[t]))) for s in range(13) for t in range(13) if s!=t}
assert len(flags)==52 and all(len(x)==4 for x in I)

def fixture(sign=(),shift=()):
    return {f: ((2 if f in sign else 1),int(f in shift)) for f in flags}

def lookup(e):
    return [{b:[(dot(v,P[b])*e[s,b][0]+e[s,b][1])%3 for v in R[s]] for b in I[s]} for s in range(13)]

def exact(A):
    # Independent graph-based search, no Gaussian elimination.
    anchors = (0,1,next(s for s in range(2,13) if common[0,1] not in I[s]))
    rest = [s for s in range(13) if s not in anchors]
    def adj(s,u,t,v):
        b = common[s,t]
        return A[s][b][u] == A[t][b][v]
    found=set()
    for vs in product(range(9),repeat=3):
        a=dict(zip(anchors,vs))
        if any(not adj(s,a[s],t,a[t]) for s,t in zip(anchors,anchors[1:]+anchors[:1])): continue
        for s in rest:
            c=[u for u in range(9) if all(adj(s,u,t,v) for t,v in zip(anchors,vs))]
            assert len(c)<=1
            if not c or any(not adj(s,c[0],t,v) for t,v in a.items()): break
            a[s]=c[0]
        else: found.add(tuple(a[s] for s in range(13)))
    return found

def gauss(e):
    # Unknowns: two local point coordinates per shore and thirteen global colors.
    # Four matching equations per shore; eliminating 26 local coordinates gives 26×13.
    rows=[]
    for s,b in flags:
        row=[0]*40
        first=next(i for i,c in enumerate(P[s]) if c)
        for t,j in enumerate(k for k in range(3) if k!=first): row[2*s+t]=e[s,b][0]*P[b][j]%3
        row[26+b]=2
        row[-1]=-e[s,b][1]%3
        rows.append(row)
    rank=0
    for col in range(39):
        i=next((i for i in range(rank,52) if rows[i][col]),None)
        if i is None: continue
        rows[rank], rows[i] = rows[i], rows[rank]
        r=[x*rows[rank][col]%3 for x in rows[rank]]
        rows[rank]=r
        for j in range(rank+1,52):
            k=rows[j][col]
            if k: rows[j]=[(a-k*b)%3 for a,b in zip(rows[j],r)]
        rank+=1
    return 0 if any(r[-1] for r in rows[rank:]) else 3**(39-rank)

def gauges(e):
    # Independently predict geometry by coboundary signs, then offset membership.
    sh={0:1}; bl={}
    for _ in range(26):
        for s,b in flags:
            if s in sh: bl.setdefault(b,e[s,b][0]*sh[s]%3)
            if b in bl: sh.setdefault(s,e[s,b][0]*bl[b]%3)
    assert len(sh)==len(bl)==13
    return all(e[s,b][0]==sh[s]*bl[b]%3 for s,b in flags) and gauss(e)>0

def assert_srg(A):
    n = [set() for i in range(117)]
    for s in range(13):
        for t in range(13):
            if s!=t:
                b=common[s,t]
                for a,c in product(range(9),repeat=2):
                    if A[s][b][a]==A[t][b][c]: n[s*9+a].add(t*9+c)
    assert all(len(U)==36 for U in n)
    assert all(len(n[a]&n[b])==(15 if b in n[a] else 9) for a in range(117) for b in range(a))
    return n

def run():
    f=flags[0]
    second=next(g for g in flags if g[1]!=f[1])
    third=next(g for g in flags if g[1] not in {f[1],second[1]} and any(dot(k,P[g[1]]) for k in P if not dot(k,P[f[1]]) and not dot(k,P[second[1]])))
    for name,e,num in [('canonical',fixture(),27),('one-sign',fixture([f]),9),
                       ('two-sign',fixture([f,second]),3),('three-sign',fixture([f,second,third]),1),
                       ('one-offset',fixture(shift=[f]),0)]:
        A=lookup(e); C=exact(A); n=assert_srg(A)
        assert len(C)==num==gauss(e) and (num==27)==gauges(e)
        covered=[tuple(sorted((s*9+x[s],t*9+x[t]))) for x in C for s in range(13) for t in range(s)]
        assert len(covered)==len(set(covered)) and all(b in n[a] for a,b in covered)
        print(name, 'flags', f, second, third, 'cliques',len(C),'covered edges',len(covered),'of',2106)
    rng=Random(723)
    for i in range(144):
        if i<48:
            sign=rng.sample(flags,rng.randrange(13)); shift=[] if i<24 else rng.sample(flags,rng.randrange(13))
            e=fixture(sign,shift)
        else:
            a=[rng.choice([1,2]) for s in P]; b=[rng.choice([1,2]) for t in P]
            x=[rng.choice(v) for v in R]; t=[rng.randrange(3) for _ in P]
            e={(s,j):(a[s]*b[j]%3,(t[j]-a[s]*b[j]*dot(x[s],P[j]))%3) for s,j in flags}
            if i>=96:
                f=rng.choice(flags); z,k=e[f]; e[f]=(z,(k+1)%3)
            assert gauss(e)==(27 if i<96 else 0)
        assert len(exact(lookup(e)))==gauss(e)
        assert (gauss(e)==27)==gauges(e)
    print('144 seeded exact-vs-Gaussian audits passed')
if __name__=='__main__': run()
