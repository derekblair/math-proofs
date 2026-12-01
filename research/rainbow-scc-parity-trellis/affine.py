"""Affine-rank parity compression of the all-colors determinant oracle."""
from itertools import permutations
from random import Random
from collections import Counter
P=1000003

def add(v,basis):
    while v:
        b=v.bit_length()-1
        if b not in basis:
            basis[b]=v
            return
        v ^= basis[b]

def within(v,basis):
    while v:
        b=v.bit_length()-1
        if b not in basis:return False
        v^=basis[b]
    return True

def support(A):
    k=len(A); rev=[-1]*k
    def augment(i,seen):
        for j,c in enumerate(A[i]):
            if c is None or j in seen:continue
            seen.add(j)
            if rev[j]<0 or augment(rev[j],seen):
                rev[j]=i;return True
        return False
    if not all(augment(i,set()) for i in range(k)):return
    m=[-1]*k
    for j,i in enumerate(rev):m[i]=j
    reach=[(1<<i)|sum(1<<rev[j] for j,c in enumerate(A[i]) if c is not None) for i in range(k)]
    for v in range(k):
        for u in range(k):
            if reach[u]>>v&1:reach[u]|=reach[v]
    H=[[c if c is not None and (reach[rev[j]]>>i&1) else None for j,c in enumerate(row)]
       for i,row in enumerate(A)]
    return m,rev,H

def aff(A):
    S=support(A)
    if S is None:return
    m,rev,H=S;k=len(A);base=0
    for i in range(k):base^=1<<H[i][m[i]]
    # Eliminate endpoint-incidences, tracking transported color vectors.
    # Each dependence yields one color toggle from the incidence kernel.
    ep={}; colors={}
    for i,row in enumerate(H):
        for j,c in enumerate(row):
            if c is None:continue
            v=(1<<i)^(1<<rev[j]);q=(1<<c)^(1<<H[i][m[i]])
            while v and v.bit_length()-1 in ep:
                vp,qp=ep[v.bit_length()-1]
                v^=vp;q^=qp
            if v:ep[v.bit_length()-1]=v,q
            else:add(q,colors)
    return base,colors,H

def det(A):
    k=len(A); A=[list(row) for row in A]; d=1
    for j in range(k):
        pivot=next((i for i in range(j,k) if A[i][j]),None)
        if pivot is None:return 0
        if pivot!=j:A[pivot],A[j]=A[j],A[pivot];d=-d
        w=A[j][j];d=d*w%P
        inv=pow(w,P-2,P)
        for i in range(j+1,k):
            v=A[i][j]*inv%P
            for h in range(j+1,k):A[i][h]=(A[i][h]-v*A[j][h])%P
    return d%P

def trial(A,W, compressed=True):
    k=len(A); t=(1<<k)-1
    if compressed:
        L=aff(A)
        if L is None:return 0,0
        a,b,H=L
        if not within(t^a,b):return 0,0
        I=sorted(b)
    else:
        I=list(range(k));H=A
    d=0
    for s in range(1<<len(I)):
        hw=sum(1<<c for j,c in enumerate(I) if s>>j&1)
        M=[[0 if c is None else ((-W[i][j])%P if hw>>c&1 else W[i][j]%P)
            for j,c in enumerate(row)] for i,row in enumerate(H)]
        d+=(-1 if (hw&t).bit_count()%2 else 1)*det(M)
    return d*pow(1<<len(I),P-2,P)%P,1<<len(I)

def literal(A,W):
    k=len(A);ps=set(); d=0
    for p in permutations(range(k)):
        if any(A[i][j] is None for i,j in enumerate(p)):continue
        q=0;w=1
        for i,j in enumerate(p):q^=1<<A[i][j];w=(w*W[i][j])%P
        ps.add(q)
        if q==(1<<k)-1:
            odd=sum(p[i]>p[j] for i in range(k) for j in range(i+1,k))%2
            d+=(-w if odd else w)
    return ps,d%P

def mul(A,rng):return [[rng.randrange(P) for c in row] for row in A]

def circ(k,rng,density):
    u=pow(2,-1,k)
    G=[[None]*k for _ in range(k)]
    for i in range(k):
        for j in range(i+1,k):
            if rng.random()<density:G[i][j]=G[j][i]=(i+j)*u%k
    return G

def condense(G,rows,cols,C):
    D={c:i for i,c in enumerate(C)}
    return [[D.get(G[i][j]) for j in cols] for i in rows]

def rank_one_witness(A,target=None):
    C=aff(A); k=len(A); t=(1<<k)-1 if target is None else target
    if C is None:return None
    a,B,H=C
    assert len(B)<=1
    if not within(t^a,B):return None
    m,rev,H=support(H)
    if a==t:return m
    bit=next(iter(B))
    F=[[(rev[j],((1<<c)^(1<<H[i][m[i]]))>>bit&1) for j,c in enumerate(row) if c is not None]
       for i,row in enumerate(H)]
    from collections import deque
    for v in range(k):
        q=deque([(v,0)]); parent={(v,0):None}
        while q and (v,1) not in parent:
            x,p=q.popleft()
            for y,h in F[x]:
                z=(y,p^h)
                if z not in parent:parent[z]=(x,p);q.append(z)
        if (v,1) not in parent:continue
        trail=[]; z=(v,1)
        while z is not None:trail.append(z);z=parent[z]
        trail.reverse()
        # First repeat along the odd closed walk gives a simple cycle.
        # If even, erase it; stored prefix parities are unchanged.
        while True:
            seen={}
            for j,(x,p) in enumerate(trail):
                if x not in seen:seen[x]=j;continue
                i=seen[x]
                if trail[i][1]!=p:
                    ans=m.copy()
                    for (u,_),(w,_) in zip(trail[i:j],trail[i+1:j+1]):ans[u]=m[w]
                    return ans
                trail=trail[:i]+trail[j:]
                break
            else:raise AssertionError("odd walk no longer closes")
    raise AssertionError("rank-one pivot must have an odd directed cycle")

def test():
    rng=Random(711201); counts=Counter(); defects=[]; ranks=Counter()
    def run(A,scope):
        W=mul(A,rng); ps,d=literal(A,W); C=aff(A); assert bool(ps)==(C is not None)
        if C is not None:
            q,b,H=C; cb={}
            for h in ps:add(h^q,cb)
            assert q in ps and len(b)==len(cb)
            assert all(within(v,cb) for v in b.values())
            assert all(within(v,b) for v in cb.values())
            ranks[scope,len(A),len(b)]+=1
            if within(q^((1<<len(A))-1),b) and ((1<<len(A))-1) not in ps and len(defects)<2:
                defects.append((A,sorted(ps),q,sorted(b.values())))
        a,nt=trial(A,W); raw,nr=trial(A,W,False)
        assert a==raw==d
        if C is None or len(C[1])<=1:
            ans=rank_one_witness(A)
            assert (ans is not None)==(((1<<len(A))-1) in ps)
            if ans is not None:assert len(set(ans))==len(A)==len({A[i][j] for i,j in enumerate(ans)}) and all(A[i][j] is not None for i,j in enumerate(ans))
        assert (C is None or not within(C[0]^((1<<len(A))-1),C[1]))==(nt==0)
        counts[scope]+=1
    for k in range(1,7):
        for _ in range(100):
            run([[None if rng.random()<rng.random() else rng.randrange(k) for j in range(k)] for i in range(k)],'generic')
    for k in (3,5,7):
        for _ in range(50):
            G=circ(k,rng,rng.random())
            run(G,'factorization-restriction')
            n=rng.randrange(1,k)
            run(condense(G,*[rng.sample(range(k),n) for _ in range(3)]),'distinct-row-col-sets')
    # Odd circular factors, using exactly the n edges of one rainbow polygon.
    for k in (3,5,7,9):
        G=[[None]*k for _ in range(k)]
        for i in range(k):
            j=(i+1)%k;G[i][j]=G[j][i]=(i+j)*pow(2,-1,k)%k
        C=aff(G);assert C and len(C[1])==0 and C[0]==(1<<k)-1
        assert len(literal(G,[[1]*k for _ in range(k)])[0])==1
    # A genuine canonical-prefix failure already at rank two.
    E={(0,2),(0,3),(0,4),(0,5),(0,6),(1,3),(1,4),(2,4),(2,5),(2,6),(3,5),(4,5),(4,6),(5,6)}
    G=[[None]*7 for _ in range(7)]
    for i,j in E:G[i][j]=G[j][i]=(i+j)*4%7
    A=condense(G,list(range(1,7)),[0,1,2,3,4,6],[0,1,2,3,4,5])
    for b in range(1,6):A[b-1][0]=None
    ps,d=literal(A,[[1]*6 for _ in range(6)])
    C=aff(A);assert C and len(C[1])==2 and within(C[0]^63,C[1])
    assert ps=={12,18,33} and 12^18^33==63
    run(A,"canonical-rank2-countermodel")
    # Full cyclic near-factorizations give a sharp obstruction; binary-group examples attain log.
    for k in (5,9,13,17):assert len(aff(circ(k,rng,1))[1])==k-1
    for h in (2,3,4,5):
        k=(1<<h)-1
        G=[[None if i==j else ((i+1)^(j+1))-1 for j in range(k)] for i in range(k)]
        assert len(aff(G)[1])==k-1-h
    print("canonical rank-two countermodel", sorted(ps), "missing target",63)
    print("full rank controls: cyclic n=5,9,13,17; binary-group n=3,7,15,31")
    # Affine membership alone is insufficient.
    assert defects
    print('exact comparisons',sorted(counts.items()))
    print('affine membership countermodels',defects)
    print('successful ordinary assignment ranks:',sorted(ranks.items()))
if __name__=='__main__':test()
