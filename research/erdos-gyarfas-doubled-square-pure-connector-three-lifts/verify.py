from itertools import product
from pathlib import Path
import gzip,json

def tags(E,n):
    P=list(range(n));r=0;T=[]
    def root(i):
        while P[i]!=i:i=P[i]
        return i
    for a,b,w in E:
        x,y=root(a),root(b)
        if x==y:k=r;r+=1
        else:P[x]=y;k=-1
        T.append((a,b,w,k))
    assert len({root(i)for i in range(n)})==1
    return T,r

def lift(E,v):
    return [(3*a+s,3*b+(s+(v[k]if k>=0 else 0))%3,w)
            for a,b,w,k in E for s in range(3)]

def ring():
    A,k=tags([(0,1,4),(0,1,4),(2,3,4),(2,3,4),(0,2,1),(1,3,7)],4)
    assert k==3
    H=lift(A,(0,0,1))
    W={}
    G=[set()for _ in range(12)]
    for a,b,w in H:
        G[a].add(b);G[b].add(a)
        W.setdefault(tuple(sorted((a,b))),[]).append(w)
    assert len(W)==12 and all(len(d)==2 for d in G)
    P=[0,next(a for a in G[0]if len(W[(0,a)])==2)]
    while len(P)<12:P.append(next(a for a in G[P[-1]]if a!=P[-2]))
    assert len(set(P))==12 and P[0]in G[P[-1]]
    E=[]
    for i,(a,b) in enumerate(zip(P,P[1:]+P[:1])):
        w=W[tuple(sorted((a,b)))]
        assert w==[4,4] if i%2==0 else w in ([1],[7])
        E.append((a,b,w))
    assert all(E[i][2]!=E[(i+2)%12][2]for i in range(1,12,2))
    return E

def graph(E,x,z):
    R=[]
    for i,(a,b,W) in enumerate(E):
        R.append((a,b,W[0],z if i==11 else -1))
        if len(W)==2:R.append((a,b,4,x[i//2]))
    # The fourth entry here is a literal voltage, not a chord index.
    return [(3*a+s,3*b+(s+max(w,0))%3,L)
            for a,b,L,w in R for s in range(3)]

def row(E,n,I,r):
    assert len(I)>=2 and len(set(I))==len(I) and all(0<=i<len(E)for i in I)
    for origin in E[I[0]][:2]:
        j=origin
        visited=set()
        W=[0]*r
        L=p=q=0
        for k in I:
            a,b,h,t=E[k]
            if j in visited or j not in (a,b):break
            visited.add(j)
            s=1 if j==a else -1
            j=b if s==1 else a
            if t>=0:W[t]=(W[t]+s)%3
            L+=h;p+=h==1;q+=h==7
        else:
            if j==origin:
                assert L in (8,64) and p==q
                return tuple(W)
    raise AssertionError('invalid literal simple circuit')

def basis_coefficients(rows):
    B=[]
    def reduce(a):
        x=list(a);v=[0]*len(B)
        for j,w,z in sorted(B):
            k=x[j]
            if k:
                x=[(a-k*b)%3 for a,b in zip(x,w)]
                for i,b in enumerate(z):v[i]=(v[i]+k*b)%3
        return x,v
    for w in rows:
        u,v=reduce(w)
        j=next((i for i,x in enumerate(u)if x),None)
        if j is not None:
            t=u[j]
            B.append((j,[t*x%3 for x in u],[(-t*y)%3 for y in v]+[t]))
    return [reduce(row)[1]for row in rows]

def covers_binary(rows):
    if any(not any(r)for r in rows):return True
    C=basis_coefficients(rows);r=len(C[0])
    full=(1<<(1<<(r-1)))-1
    for c in C:
        M=[0]*3;M[c[0]]=1
        b=1
        for a in c[1:]:
            M=[M[(j-a)%3]|M[(j-2*a)%3]<<b for j in range(3)]
            b*=2
        full&=~M[0]
        if full==0:return True
    return False

def three_zeros(x):
    t=list(x)*2
    return any(t[i:i+3]==[0,0,0]for i in range(6))

E=ring()
data=json.loads(gzip.decompress(Path(__file__).with_name('charts.json.gz').read_bytes()))
seen=set();count=chains=0
for x,z,P in data:
    assert len(x)==6 and set(x)<={0,1} and z in (0,1,2)
    v=tuple(x)+(z,)
    assert any(v) and v not in seen
    seen.add(v)
    if P is None:
        assert three_zeros(x)
        chains+=1
    else:
        G,r=tags(graph(E,x,z),36)
        assert r==19 and P
        rows=[row(G,36,I,r)for I in P]
        assert covers_binary(rows)
        count+=len(P)
assert len(seen)==191
print(len(seen),chains,count,'all nonzero normalized ring states accounted for')
