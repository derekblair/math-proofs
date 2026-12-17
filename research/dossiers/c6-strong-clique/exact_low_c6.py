"""Independent low-cap upper verifier for C6-free strong cliques."""
from itertools import combinations
from functools import lru_cache
from collections import Counter
import contextlib,io

with contextlib.redirect_stdout(io.StringIO()):
    import exact_c6 as C

def direct(g,d,target):
    n=len(g);m=n//2
    if max(x.bit_count() for x in g)>d:return 0
    rows,z,M=C.record(g)
    E=[(i,j) for i,j in combinations(range(n),2)
        if g[i]>>j&1 and C.hits(g[i]|g[j]|(1<<i)|(1<<j),n)]
    assert len(E)==z
    def supports(a,b):
        i,j=a;k,l=b
        return i in b or j in b or ((g[i]|g[j])&((1<<k)|(1<<l)))!=0
    excl=[sum(1<<j for j,b in enumerate(E) if i!=j and not supports(a,b)) for i,a in enumerate(E)]
    @lru_cache(None)
    def clique(S):
        if not S:return 0
        bit=S&-S;k=bit.bit_length()-1
        return max(clique(S^bit),1+clique((S^bit)&~excl[k]))
    V=[]
    for A,P,c in M:
        if c>d:continue
        T=P
        while T:
            inside=sum(1<<q for q,(i,j) in enumerate(E) if all(
                i==t or j==t or ((g[t]|A)&((1<<i)|(1<<j)))!=0 for t in C.bits(T)))
            V.append((A,T,inside))
            T=(T-1)&P
    V.sort(key=lambda q:(-q[1].bit_count(),q[0],q[1]))
    def opposite(T,U):
        return bool((((T&0x5555)<<1)|((T&0xaaaa)>>1))&U)
    def force(A,T,B,U):
        return any(i!=j and not ((g[i]>>j&1) or (A>>j&1) or (B>>i&1))
            for i in C.bits(T) for j in C.bits(U))
    visits=0
    def dfs(mat,ring,pos,sel,cur):
        nonlocal visits
        visits+=1
        assert cur+clique(sel)<target, (d,m,g,ring,cur,sel)
        room=[d-mat[i].bit_count() for i in range(n)]
        future=[0]*n
        for A,T,_ in V[pos:]:
            if all(room[i]>0 for i in C.bits(A)) and all(not opposite(T,U) for _,U in ring):
                for i in C.bits(T):future[i]=room[i]
        ext=sum(max(future[i],future[i+1],2 if future[i] and future[i+1] else 0) for i in range(0,n,2))
        if cur+clique(sel)+ext<target:return
        for q,(A,T,I) in enumerate(V[pos:],pos):
            if not all(room[i]>0 for i in C.bits(A)):continue
            if any(opposite(T,U) for _,U in ring):continue
            N=len(mat)
            bridges=[n+j for j,(B,U) in enumerate(ring) if force(B,U,A,T)]
            if A.bit_count()+len(bridges)>d:continue
            if any(mat[j].bit_count()>=d for j in bridges):continue
            partial=mat+(0,)
            for j in [*C.bits(A),*bridges]:
                if C.path(partial,j,N,5):break
                partial=C.add(partial,j,N)
            else:
                dfs(partial,ring+[(A,T)],q,sel&I,cur+T.bit_count())
    dfs(g,[],0,(1<<z)-1,0)
    return visits

def charts(m,d):
    if m==1:return [(2,1)]
    z={}
    for u in C.bank[m]:
        if max(x.bit_count() for x in u)>d:continue
        for h in C.completes(u):
            if max(x.bit_count() for x in h)<=d:z[C.key(h,m)]=h
    return list(z.values())

for cap,bounds,counts in [(3,[3,7,8,8],[1,5,8,1]),(4,[4,10,10,11],[1,5,23,10])]:
    # To exclude five disjoint selected edges, invoke the unique K5+spokes scaffold,
    # which forces degree five. No six-match clause is needed at these caps.
    assert min(max(x.bit_count() for x in s) for s in C.bank[5])==5
    for m,(b,count) in enumerate(zip(bounds,counts),1):
        G=charts(m,cap);assert len(G)==count,(cap,m,len(G))
        vs=sum(direct(g,cap,b+1) for g in G)
        print(cap,m,count,'upper',b,'visits',vs,flush=True)

def witness(g,removed,want,cap):
    assert max(r.bit_count() for r in g)==cap
    assert not any(C.path(g,i,i,6) for i in range(len(g)))
    H=[(i,j) for i,j in combinations(range(len(g)),2) if g[i]>>j&1 and (i,j) not in removed]
    assert len(H)==want
    assert all(set(e)&set(f) or any(g[a]>>b&1 for a in e for b in f) for e,f in combinations(H,2))
    print('witness',cap,len(H),len(g))
witness((66,21,42,84,42,20,9),{(0,6)},8,3)
witness((258,85,10,340,42,656,650,96,9,96),{(0,8),(5,7),(5,9)},11,4)
