from math import factorial
from collections import Counter
from functools import cache
from itertools import product,combinations
from width import parts,canon,width,components
from engine import Mat,mult,diag,dot,edgevalue,crt_scale,recover_tree,product_tree
from gram_rank import primes
from tensor import tensor
from paired import calls

# Exactly the six canonical quotients whose generic elimination width exceeds 5.
SPECIAL={
(5,((0,2),(0,4),(1,3),(1,4),(2,3),(2,4),(3,4))): 'double_triangle_edge_weight',
(5,((0,4),(1,3),(1,4),(2,3),(2,4),(3,4))): 'diamond_hub_leaf',
(6,((0,1),(0,4),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5))): 'theta1223',
(6,((0,4),(0,5),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5))): 'K24',
(6,((0,4),(1,2),(1,5),(2,5),(3,4),(3,5),(4,5))): 'two_triangles_noncenter_leaf',
(6,((0,5),(1,2),(1,5),(2,5),(3,4),(3,5),(4,5))): 'two_triangles_center_leaf',
}

@cache
def coefficients():
    C=Counter()
    for P in parts(8):
        a={i:j for j,B in enumerate(P) for i in B}
        E={tuple(sorted((a[i],a[(i+1)%8]))) for i in range(8)}
        if any(a==b for a,b in E):continue
        name=len(P),canon(len(P),E)
        mu=1
        for B in P:mu*=(-1)**(len(B)-1)*factorial(len(B)-1)
        C[name]+=mu
    assert len(C)==35 and all(C.values())
    return dict(C)

def had(A,B,p):
    if A.n==1:return Mat(1,d=A.d*B.d%p)
    def parts(F,G):
        return [([x*z%p for x,z in zip(u,a)],[y*w%p for y,w in zip(v,b)])
                for (u,v),(a,b) in product(F,G)]
    return Mat(A.n,had(A.L,B.L,p),had(A.R,B.R,p),parts(A.LR,B.LR),parts(A.RL,B.RL))

def diagonal(A,d,p):
    if A.n==1:return Mat(1,d=d[0]%p)
    a=A.L.n
    return Mat(A.n,diagonal(A.L,d[:a],p),diagonal(A.R,d[a:],p))

def frobenius_square(A,p):
    if A.n==1:return A.d*A.d%p
    val=frobenius_square(A.L,p)+frobenius_square(A.R,p)
    for F in (A.LR,A.RL):
        val+=sum(dot(u,x,p)*dot(v,y,p) for (u,v),(x,y) in product(F,F))
    return val%p

def specialized(G,A,p):
    B=mult(A,A,p);C=mult(B,A,p);D=had(A,B,p)
    d=list(map(len,G));T=diag(C)
    H=diag(mult(mult(A,diagonal(A,d,p),p),B,p))
    W=diag(mult(A,mult(D,D,p),p))
    F=had(B,B,p)
    Z={
        'K24':frobenius_square(F,p),
        'double_triangle_edge_weight':sum(W),
        'two_triangles_noncenter_leaf':sum(a*b for a,b in zip(T,H)),
        'two_triangles_center_leaf':sum(a*a*b for a,b in zip(T,d)),
        'diamond_hub_leaf':0,
        'theta1223':0,
    }
    for a,ns in enumerate(G):
        for b in ns:
            if a>=b:continue
            u=edgevalue(B,a,b,p);v=edgevalue(C,a,b,p)
            Z['diamond_hub_leaf']+=(d[a]+d[b])*u*u
            Z['theta1223']+=2*u*u*v
    return {x:y%p for x,y in Z.items()}

def modular(G,A,p,controls=False,optimize=True):
    C=coefficients()
    S=specialized(G,A,p)
    R={}
    for K in C:
        n,E=K
        if K in SPECIAL:
            R[K]=S[SPECIAL[K]]
            if controls:assert R[K]==tensor(A,n,E,p),K
        else:
            R[K]=tensor(A,n,E,p,optimize=optimize)
    return R

def lifted(G,controls=False,crt=False,optimize=True):
    if not G:return {K:0 for K in coefficients()}
    T=recover_tree(G,0,len(G));D=product_tree(T)
    P=1;Z={}
    # Default exact test uses a single field large enough for these small n.
    for p in primes(5003) if crt else [2147483647]:
        if not D%p:continue
        A=crt_scale(T,p);S=modular(G,A,p,controls,optimize)
        d=pow(P,-1,p)
        Z={x:Z.get(x,0)+P*((y-Z.get(x,0))*d%p) for x,y in S.items()}
        P*=p
        if P>len(G)**8:return Z
    raise AssertionError("insufficient modulus for control size")

def literal(G,s,u,X):
    if len(X)==8:return int(s in G[u] and X[1]<X[-1])
    return sum(literal(G,s,v,X+(v,)) for v in G[u] if v>s and v not in X)

def direct(G,k,E):
    links=tuple(tuple(i for i,j in E if j==v) for v in range(k))
    frontier=tuple(tuple(i for i in range(j) if any(a==i and b>=j for a,b in E))
                   for j in range(k+1))
    @cache
    def go(j,H):
        if j==k:return 1
        prev=dict(zip(frontier[j],H))
        z=0
        for v in range(len(G)):
            if all(prev[i] in G[v] for i in links[j]):
                z+=go(j+1,tuple(v if i==j else prev[i] for i in frontier[j+1]))
        return z
    return go(0,())

def graph(n,edges):
    G=[set() for _ in range(n)]
    for i,j in edges:G[i].add(j);G[j].add(i)
    return G

if __name__=='__main__':
    from random import Random
    C=coefficients()
    counts=Counter()
    for K,v in C.items():
        z=width(*K)[0];counts[z]+=1
        assert (z>5)==(K in SPECIAL)
        n,E=K
        cap=max(sum((a in I)!=(b in I) for a,b in E)
                for k in range(1,n+1) for I in combinations(range(n),k)
                if len(components(n,E,I))==1)
        if K not in SPECIAL:assert cap<=4
        print("QUOTIENT",len(K[1]),z,cap,v,SPECIAL.get(K,"TENSOR"),K,flush=True)
    print("PASS all 35 quotient coefficients and widths",dict(sorted(counts.items())),flush=True)
    rng=Random(82128)
    N=32
    samples=[graph(8,((i,(i+1)%8) for i in range(8))),
             graph(8,combinations(range(8),2)),
             graph(8,((i,j) for i in range(3) for j in range(3,8))),
             graph(4,combinations(range(4),2))]
    for i in range(N):
        n=rng.randrange(5,10);p=rng.randrange(95)
        samples.append(graph(n,(e for e in combinations(range(n),2) if rng.randrange(100)<p)))
    for i,G in enumerate(samples):
        T=lifted(G,controls=(i<8),crt=False,optimize=False)
        assert sum(C[K]*T[K] for K in C)==16*sum(literal(G,v,v,(v,)) for v in range(len(G)))
        if i<8:
            for K in C:assert T[K]==direct(G,*K),(i,K)
        if i in (0,3):assert T==lifted(G,controls=False,crt=True,optimize=False)
        if i in (0,1,3,4):
            assert T==lifted(G,controls=False,crt=False,optimize=True)
        if i in (3,7,15,23,35):print("CHECKPOINT",i+1,"host graphs",flush=True)
    assert calls[0]
    print("PASS",calls[0],"width-five Strassen contractions on four complete matching quotient vectors")
    print("PASS",len(samples),"full simple C8 checks; 280 literal hom checks and 48 specialized/tensor cross-checks; two exact CRT fixtures")
