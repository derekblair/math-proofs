"""Independent verifier: fixed-hue feasibility, explicit spans, RREF and XOR joins."""
import sys,json
from collections import Counter
from itertools import product,permutations,combinations
from functools import cache
A={ (0,1),(0,2),(1,3),(2,3),(4,5) }
E=[p for p in combinations(range(6),2) if p not in A]
PALETTE=[(0,)+p for p in permutations((1,2,3))]
D=[]
for p in PALETTE:
    D.append([next(y for y in range(4) if all((y&p[x]).bit_count()%2==(z&x).bit_count()%2 for x in (1,2))) for z in range(4)])
    assert all(p[a^b]==p[a]^p[b] for a,b in product(range(4),repeat=2))
MAP=[]
for k,s,other in product(range(4),(-1,1),(0,1)):
    c=(0,1,3,2);a=[0]*6
    for i in range(4):a[c[i]]=c[(k+s*i)%4]
    a[4],a[5]=4+other,5-other
    MAP.append(tuple(E.index(tuple(sorted((a[u],a[v])))) for u,v in E))
ALL=set(combinations(range(6),2))
def xor(L):
    a=0
    for x in L:a^=x
    return a
def dot(a,b):return (a&b).bit_count()%2

def decode(s):
    T=list(map(int,s.split()[1:])); ng=T[0]
    target=T[1:1+3*ng]
    graph=T[1+3*ng:19+3*ng]
    lens=T[19+3*ng:]
    G=[tuple(graph[i:i+2]) for i in range(0,18,2)]
    groups=[target[i:i+3] for i in range(0,len(target),3)]
    untouched=[i for i in range(10) if i not in target]
    tag=[(i,a) for i,a in enumerate(untouched)]
    nxt=10
    for u,(a,b,c) in enumerate(groups,start=len(untouched)):
        if c==-1:
            G.extend(((u,nxt),(u,nxt+1)))
            tag.extend(((nxt,a),(nxt+1,b)));nxt+=2
        else:
            G.extend(((nxt,u2:=nxt+1),(nxt,u3:=nxt+2),(u,nxt),(u,u4:=nxt+3)))
            tag.extend(((u2,a),(u3,b),(u4,c)));nxt+=4
    assert nxt==18
    return G,tag,lens

def adj(G):
    X=[[] for i in range(18)]
    for i,(a,b) in enumerate(G):
        X[a].append((b,i,False));X[b].append((a,i,True))
    return X

def key(G,tag,H):
    T=dict(tag);X=adj(G)
    assert len(G)==17 and sorted(T.values())==list(range(10))
    assert all(len(X[u])==(1 if u in T else 3) for u in range(18))
    def side(a,p):
        if a in T:return 1<<T[a]
        return sum(side(b,a) for b,_,_ in X[a] if b!=p)
    masks=[side(a,b) for a,b in G]
    def pbit(m,p):
        w=sum(1<<p[j] for j in range(10) if m>>j&1)
        return min(w,w^1023)
    return min(tuple(sorted((pbit(m,p),h) for m,h in zip(masks,H))) for p in MAP)

def possible(G,tag,lengths,H,ordinary=None):
    T=dict(tag);X=adj(G)
    if len(H)!=10 or not all(x in (1,2,3) for x in H):return False
    if ordinary is not None:
        if sum(lengths)!=len(ordinary) or not all(x in (1,2,3) for x in ordinary):return False
        L=[];start=0
        for n in lengths:L.append(ordinary[start:start+n]);start+=n
    def trans(b,parent,e,reversed):
        options=f(b,parent)
        if ordinary is None:
            h=lengths[e]
            return {c for c,u in product((1,2,3),options) if h==2 or (c!=u)==bool(h)}
        w=L[e][::-1] if reversed else L[e]
        result=set()
        for x in (1,2,3):
            c=x
            for y in w:
                c^=y
                if not c:break
            else:
                if c in options:result.add(x)
        return result
    def f(u,p):
        if u in T:return {H[T[u]]}
        D=[trans(v,u,i,s) for v,i,s in X[u] if v!=p]
        assert len(D)==2
        return {a^b for a,b in product(*D) if a!=b}
    r=min(T)
    v,e,rev=X[r][0]
    return H[T[r]] in trans(v,r,e,rev)

@cache
def ranknine(H,z):
    if not (0<z<1024):return False
    S={0}
    for c,(a,b) in zip(H,E):
        u=((c<<(2*a))^(c<<(2*b)))&1023
        if dot(u,z):return False
        S.update(t^u for t in tuple(S))
    return len(S)==512

def equation(H,S,z):
    for i,p in enumerate(PALETTE):
        Zh=[D[i][(z>>(2*m))&3] for m in range(6)]
        coeff=sum(t<<(2*m) for m,t in enumerate(Zh))
        constant=1
        for (a,b),c in zip(E,H):
            u,v=[h for h in (1,2,3) if h!=p[c]][::-1]
            constant^=dot(u,Zh[a])^dot(v,Zh[b])
        for j,c in enumerate(S):
            for m,h in enumerate(Zh):
                if dot(h,p[c]):coeff|=1<<(10+6*j+m)
        yield coeff,constant

def eliminate(rows,n):
    a=[2*w+z for w,z in rows]
    r=0
    for col in range(n):
        bit=1<<(1+col)
        j=next((k for k in range(r,len(a)) if a[k]&bit),None)
        if j is None:continue
        a[j],a[r]=a[r],a[j]
        v=a[r]
        for k in range(len(a)):
            if k!=r and a[k]&bit:a[k]^=v
        r+=1
    return a

def contains_robust_label_candidate(A,M):
    R=[(w>>11,w&1) for w in A if w>1 and ((w>>1)&1023)==0]
    goal=sum((v&1)<<i for i,(w,v) in enumerate(R))
    S=[[sum(((row>>(6*j+k))&1)<<i for i,(row,v) in enumerate(R))
        for k in range(6)] for j in range(M)]
    def enumerate_half(a,b):
        return sorted((xor(S[a+j][x] for j,x in enumerate(q)),
                       sum(1<<i for i in set(q) if i<4))
                      for q in product(range(6),repeat=b-a))
    mid=M//2
    L=enumerate_half(0,mid)
    R=sorted((x^goal,s) for x,s in enumerate_half(mid,M))
    i=j=0
    while i<len(L) and j<len(R):
        a,b=L[i][0],R[j][0]
        if a<b:i+=1
        elif b<a:j+=1
        else:
            X=set();Y=set()
            while i<len(L) and L[i][0]==a:X.add(L[i][1]);i+=1
            while j<len(R) and R[j][0]==a:Y.add(R[j][1]);j+=1
            if any(x|y==15 for x,y in product(X,Y)):return True
    return False

Z=json.load(open(sys.argv[1]))
keys={key(G,T,H) for G,T,H,W in Z['types']}
for f in sys.argv[2:]:
    J={key(*decode(line)) for line in open(f)}
    assert J==keys and len(J)==77
print('independent atlases and explicit types match 77 keys',flush=True)
for G,T,H,W in Z['types']:
    s=set()
    for U,z in W:
        assert ranknine(tuple(U),z)
        assert possible(G,T,H,U)
        s|={(i,j) for i,j in ALL if (z>>(2*i))&3!=(z>>(2*j))&3}
    assert s==ALL
all_cases={(i,L) for i,(_,_,H,_) in enumerate(Z['types'])
           for L in product(*((2,3,4) if h==2 else (h,) for h in H)) if sum(L)>=4}
assert len(all_cases)==358
counts=Counter()
for i,L,kind,W in Z['cases']:
    all_cases.remove((i,tuple(L)))
    G,T,H,_=Z['types'][i]
    M=sum(L)
    rows=[(63<<(10+6*j),1) for j in range(M)]
    for u,s,d in W:
        assert ranknine(tuple(u),d)
        assert possible(G,T,L,u,s)
        rows.extend(equation(u,s,d))
    A=eliminate(rows,10+6*M)
    if 1 in A:
        assert kind=='GF2'
    else:
        assert kind=='JOIN' and not contains_robust_label_candidate(A,M)
    counts[kind]+=1
assert not all_cases and counts==Counter({'GF2':326,'JOIN':32})
print('every witness physically checked; exact affine certificates',counts,flush=True)
