# exact graph constructions: O4 = KG(7,3); truncated Witt graph W (octads of S(5,8,24) missing a point, adjacent iff disjoint);
# PG(2,q) incidence graphs for prime q; helpers.
import itertools, random
def kneser(n,k):
    V=[frozenset(c) for c in itertools.combinations(range(n),k)]
    idx={v:i for i,v in enumerate(V)}
    adj=[set() for _ in V]
    for a in range(len(V)):
        for b in range(a+1,len(V)):
            if not (V[a]&V[b]): adj[a].add(b); adj[b].add(a)
    return adj
def golay_octads():
    # extended binary Golay code from the quadratic-residue code of length 23
    Q={(i*i)%23 for i in range(1,23)}
    # generator polynomial approach: use QR construction rows = cyclic shifts of indicator of {0}∪N? use standard: g has support N∪{0}? we just brute-force the span of shifts of the QR idempotent-like word and keep a [24,12,8] code
    base=[1 if (i==0 or i in Q) else 0 for i in range(23)]
    rows=[]
    for s in range(23):
        r=[base[(i-s)%23] for i in range(23)]
        r.append(sum(r)%2); rows.append(int(''.join(map(str,r)),2))
    rows.append((1<<24)-1)
    # row-reduce over GF(2)
    basis=[]
    for r in rows:
        for b in basis: r=min(r,r^b)
        if r: basis.append(r)
    code={0}
    for b in basis:
        code|={c^b for c in code}
    w=[bin(c).count('1') for c in code]
    assert len(basis)==12 and min(x for x in w if x>0)==8, (len(basis),min(x for x in w if x>0))
    octs=[c for c in code if bin(c).count('1')==8]
    assert len(octs)==759
    return octs
def witt_truncated():
    octs=[o for o in golay_octads() if not (o>>23)&1]
    assert len(octs)==506
    adj=[set() for _ in octs]
    for a in range(len(octs)):
        for b in range(a+1,len(octs)):
            if octs[a]&octs[b]==0: adj[a].add(b); adj[b].add(a)
    return adj
def pg2_incidence(q):
    # prime q only
    pts=[]
    for x in range(q):
        for y in range(q): pts.append((x,y,1))
    for x in range(q): pts.append((x,1,0))
    pts.append((1,0,0))
    lines=pts[:]  # dual
    n=len(pts); adj=[set() for _ in range(2*n)]
    for i,p in enumerate(pts):
        for k,l in enumerate(lines):
            if (p[0]*l[0]+p[1]*l[1]+p[2]*l[2])%q==0: adj[i].add(n+k); adj[n+k].add(i)
    return adj
def edges_of(adj):
    return {(a,b) for a in range(len(adj)) for b in adj[a] if a<b}
def bfs(adj,srcs):
    INF=10**9; d=[INF]*len(adj); fr=list(srcs)
    for s in fr: d[s]=0
    k=0
    while fr:
        nf=[]
        for x in fr:
            for y in adj[x]:
                if d[y]==INF: d[y]=d[x]+1; nf.append(y)
        fr=nf
    return d
def is_tclique(adj,E,t):
    # all pairs of edges at endpoint-distance <= t-1
    E=list(E); verts=sorted({x for e in E for x in e})
    D={x:bfs(adj,[x]) for x in verts}
    for i in range(len(E)):
        a,b=E[i]
        for k in range(i+1,len(E)):
            c,d=E[k]
            if min(D[a][c],D[a][d],D[b][c],D[b][d])>t-1: return False
    return True
