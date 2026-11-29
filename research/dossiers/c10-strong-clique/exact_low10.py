"""Independent forced-projection cap-four verifier for C10."""
from itertools import combinations
from functools import lru_cache
from pathlib import Path

def bits(m):
    while m:
        q=m&-m
        yield q.bit_length()-1
        m^=q
def hits(m,n):return all(m&(3<<i) for i in range(0,n,2))
def add(g,a,b):
    g=list(g);g[a]|=1<<b;g[b]|=1<<a
    return tuple(g)
def path(g,a,b,k):
    def walk(v,S,l):
        if l==1:return bool(g[v]>>b&1)
        return any(walk(u,S^(1<<u),l-1) for u in bits(g[v]&S))
    return walk(a,((1<<len(g))-1)&~((1<<a)|(1<<b)),k)
def direct(g,d,target,z,M):
    n=len(g);m=n//2
    if max(x.bit_count() for x in g)>d:return 0
    E=[(i,j) for i,j in combinations(range(n),2)
        if g[i]>>j&1 and hits(g[i]|g[j]|(1<<i)|(1<<j),n)]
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
                i==t or j==t or ((g[t]|A)&((1<<i)|(1<<j)))!=0 for t in bits(T)))
            V.append((A,T,inside))
            T=(T-1)&P
    V.sort(key=lambda q:(-q[1].bit_count(),q[0],q[1]))
    def opposite(T,U):
        return bool((((T&0x5555)<<1)|((T&0xaaaa)>>1))&U)
    def force(A,T,B,U):
        return any(i!=j and not ((g[i]>>j&1) or (A>>j&1) or (B>>i&1))
            for i in bits(T) for j in bits(U))
    visits=0
    def dfs(mat,ring,pos,sel,cur):
        nonlocal visits
        visits+=1
        assert cur+clique(sel)<target, (d,m,g,ring,cur,sel)
        room=[d-mat[i].bit_count() for i in range(n)]
        future=[0]*n
        for A,T,_ in V[pos:]:
            if all(room[i]>0 for i in bits(A)) and all(not opposite(T,U) for _,U in ring):
                for i in bits(T):future[i]=room[i]
        ext=sum(max(future[i],future[i+1],2 if future[i] and future[i+1] else 0) for i in range(0,n,2))
        if cur+clique(sel)+ext<target:return
        for q,(A,T,I) in enumerate(V[pos:],pos):
            if not all(room[i]>0 for i in bits(A)):continue
            if any(opposite(T,U) for _,U in ring):continue
            N=len(mat)
            bridges=[n+j for j,(B,U) in enumerate(ring) if force(B,U,A,T)]
            if A.bit_count()+len(bridges)>d:continue
            if any(mat[j].bit_count()>=d for j in bridges):continue
            partial=mat+(0,)
            for j in [*bits(A),*bridges]:
                if path(partial,j,N,9):break
                partial=add(partial,j,N)
            else:
                dfs(partial,ring+[(A,T)],q,sel&I,cur+T.bit_count())
    dfs(g,[],0,(1<<z)-1,0)
    return visits

for k,expected in [(3,72),(4,1439),(5,187)]:
    lines=Path(f"charts{k}.txt").read_text().splitlines()
    assert len(lines)==expected
    visits=0
    for line in lines:
        key,val=line.split(';')
        _,z,*g=key.split()
        g=tuple(map(int,g));d=[u.bit_count() for u in g]
        M=[]
        for t in val.split():
            a,p=map(int,t.split(':'))
            M.append((a,p,max(a.bit_count(),max(d[i]+1 for i in bits(a)))))
        visits+=direct(g,4,19,int(z),M)
    print(k,'supports',expected,'no 19-edge strong clique','visits',visits,flush=True)

G=tuple(sum(1<<((i+s)%9) for s in [-3,-1,1,3]) for i in range(9))
E=[(i,j) for i,j in combinations(range(9),2) if G[i]>>j&1]
assert all(r.bit_count()==4 for r in G)
assert len(E)==18 and all(set(e)&set(f) or any(G[i]>>j&1 for i in e for j in f) for e,f in combinations(E,2))
print('circulant witness: 9 vertices, all 18 edges strong')
