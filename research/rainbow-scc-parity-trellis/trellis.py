"""Parity trellis using SCC components of a contracted matching support."""
from affine import add,aff,det,trial,support,literal,mul,circ,Random,P,rank_one_witness
from collections import Counter

def span(vs):
    b={}
    for v in vs:add(v,b)
    return b

def allspan(b):
    ans=[0]
    for v in b.values():ans += [x^v for x in ans]
    return ans

def section(A,B,t):
    """Return z, I with A∩(t+B)=z+I, bases and vectors in ambient labels."""
    e={};I={}
    for v,a in [(v,v) for v in A.values()]+[(v,0) for v in B.values()]:
        while v and v.bit_length()-1 in e:
            u,b=e[v.bit_length()-1];v^=u;a^=b
        if v:e[v.bit_length()-1]=v,a
        else:add(a,I)
    z=0
    while t:
        j=t.bit_length()-1
        if j not in e:return None
        u,b=e[j];t^=u;z^=b
    return z,I

def arrays(A,W,C):
    """Compute every signed weighted coefficient keyed by the parity *toggle*."""
    a,B,H=C; cs=sorted(B);d=1<<len(cs)
    def Project(y):return sum(((y>>c)&1)<<i for i,c in enumerate(cs))
    def lift(y):return sum(((y>>i)&1)<<c for i,c in enumerate(cs))
    T=[]
    for s in range(d):
        m=lift(s)
        T.append(det([[0 if c is None else (-W[i][j])%P if m>>c&1 else W[i][j]
                       for j,c in enumerate(row)] for i,row in enumerate(H)]))
    q=1
    while q<d:
        for s in range(0,d,q*2):
            for i in range(s,s+q):
                a0,b0=T[i],T[i+q]; T[i]=(a0+b0)%P;T[i+q]=(a0-b0)%P
        q*=2
    di=pow(d,P-2,P)
    return {z:T[Project(z^a)]*di%P for z in allspan(B)}

def split(A,W):
    k=len(A);S=support(A)
    if S is None:return
    m,rev,H=S
    sets=[{i}|{rev[j] for j,c in enumerate(row) if c is not None} for i,row in enumerate(H)]
    groups=[]; remaining=set(range(k))
    while remaining:
        g={min(remaining)}
        while (v:=set().union(*(sets[i] for i in g)))!=g:g=v
        groups.append(sorted(g));remaining-=g
    blocks=[]
    for g in groups:
        X=[[H[i][m[j]] for j in g] for i in g]
        Z=[[W[i][m[j]] for j in g] for i in g]
        blocks.append((X,Z,aff(X)))
    return m,groups,blocks

def easy_witness(A):
    k=len(A);S=split(A,[[1]*k for _ in range(k)])
    if S is None:return None
    m,groups,blocks=S; t=(1<<k)-1
    basis={}
    for i,(X,Z,C) in enumerate(blocks):
        a,B,H=C;t^=a
        assert len(B)<=1
        if not B:continue
        v=next(iter(B.values()));q=1<<i
        while v and v.bit_length()-1 in basis:
            u,w=basis[v.bit_length()-1];v^=u;q^=w
        if v:basis[v.bit_length()-1]=v,q
    q=0
    while t:
        j=t.bit_length()-1
        if j not in basis:return None
        v,w=basis[j];t^=v;q^=w
    ans=[None]*k
    for i,(g,(X,Z,C)) in enumerate(zip(groups,blocks)):
        a,B,H=C
        if q>>i&1:a^=next(iter(B.values()))
        M=rank_one_witness(X,a)
        assert M is not None
        for row,j in zip(g,M):ans[row]=m[g[j]]
    return ans

def trellis(A,W):
    k=len(A);S=split(A,W)
    if S is None:return 0,(),()
    m,groups,blocks=S
    a=0
    for X,Z,C in blocks:a^=C[0]
    t=a^((1<<k)-1)
    ranks=tuple(len(C[1]) for X,Z,C in blocks)
    prefixes=[{}]
    for X,Z,C in blocks:prefixes.append(span([*prefixes[-1].values(),*C[1].values()]))
    suffixes=[{}]
    for X,Z,C in blocks[::-1]:suffixes.append(span([*suffixes[-1].values(),*C[1].values()]))
    sections=[section(pa,su,t) for pa,su in zip(prefixes,reversed(suffixes))]
    if any(x is None for x in sections):return 0,ranks,()
    widths=tuple(len(b) for z,b in sections)
    dp={0:1}
    for (X,Z,C),(loc,B) in zip(blocks,sections[1:]):
        co=arrays(X,Z,C)
        ys={loc^x for x in allspan(B)}
        Y={y:0 for y in ys}
        if len(ys)<len(co):
            for y in ys:Y[y]=sum(u*co.get(x^y,0) for x,u in dp.items())%P
        else:
            for x,u in dp.items():
                for v,w in co.items():
                    y=x^v
                    if y in ys:Y[y]=(Y[y]+u*w)%P
        dp={y:w for y,w in Y.items() if w}
        if not dp:break
    neg=sum(m[i]>m[j] for i in range(k) for j in range(i+1,k))%2
    return ((-1 if neg else 1)*dp.get(t,0))%P,ranks,widths

def disjoint(q):
    G=[[None]*(5*q) for _ in range(5*q)]
    for a in range(q):
        for i,j in [(0,1),(0,2),(0,3),(1,3),(1,4),(2,4)]:
            u=a+q*i;v=a+q*j;c=(u+v)*pow(2,-1,5*q)%(5*q)
            G[u][v]=G[v][u]=c
    return G

def test():
    R=Random(1312218);checks=Counter()
    for k in range(1,7):
        for z in range(75):
            A=[[None if R.random()<R.random() else R.randrange(k) for j in range(k)] for i in range(k)]
            W=mul(A,R)
            y,r,w=trellis(A,W)
            assert y==literal(A,W)[1]==trial(A,W,False)[0]
            checks['generic']+=1
    for k in range(2,9):
        for z in range(30):
            cut=R.randrange(1,k)
            cols=R.sample(range(k),k)
            A=[[R.randrange(k) if (i<cut)==(cols[j]<cut) else None for j in range(k)] for i in range(k)]
            W=mul(A,R)
            y,r,w=trellis(A,W)
            assert y==literal(A,W)[1]==trial(A,W,False)[0]
            checks['mixed block label sets']+=1
            if all(x<=1 for x in r):
                M=easy_witness(A)
                assert (M is not None)==((1<<k)-1 in literal(A,W)[0])
                if M is not None:
                    assert len(set(M))==len(set(A[i][j] for i,j in enumerate(M)))==k
                    assert all(A[i][j] is not None for i,j in enumerate(M))
                checks['rank-one block controls']+=1
                if w and any(w):checks['rank-one overlapping block controls']+=1
            if w and any(w):checks['nonzero width']+=1
    A=[[0,2,None,None],[0,1,None,None],[None,None,2,1],[None,None,3,3]]
    W=mul(A,R);y,r,w=trellis(A,W)
    assert r==(1,1) and w==(0,1,0)
    assert y==literal(A,W)[1]==trial(A,W,False)[0]
    M=easy_witness(A); assert len(set(M))==len({A[i][j] for i,j in enumerate(M)})==4
    checks['explicit rank-one overlap']+=1
    assert checks['nonzero width']
    for q in (1,3,5,7,9):
        G=disjoint(q); W=[[1]*(5*q) for _ in range(5*q)]
        y,r,w=trellis(G,W)
        assert len(aff(G)[1])==q and r==(1,)*q and w==(0,)*(q+1)
        assert y==pow(2,q,P)
        M=easy_witness(G);assert len(set(M))==len(set(G[i][j] for i,j in enumerate(M)))==5*q
        print('proper cyclic restriction',5*q,'global rank',q,'block ranks',r,'widths',w,'evaluations',2*q)
    print('signed coefficient controls',dict(checks))
if __name__=='__main__':test()
