from itertools import combinations, product
from collections import Counter
from math import factorial
from random import Random
from recovery import recover, graph

class Mat:
    def __init__(self,n,L=None,R=None,LR=None,RL=None,d=0):
        self.n=n;self.L=L;self.R=R;self.LR=LR or [];self.RL=RL or [];self.d=d

def dot(a,b,M):return sum(x*y for x,y in zip(a,b))%M

def mv(A,v,M,tr=False):
    if A.n==1:return [A.d*v[0]%M]
    k=A.L.n
    x,y=mv(A.L,v[:k],M,tr),mv(A.R,v[k:],M,tr)
    F,G=([(b,a) for a,b in A.RL],[(b,a) for a,b in A.LR]) if tr else (A.LR,A.RL)
    for vec,w in F:
        a=dot(w,v[k:],M)
        x=[(z+a*y)%M for z,y in zip(x,vec)]
    for vec,w in G:
        a=dot(w,v[:k],M)
        y=[(z+a*x)%M for z,x in zip(y,vec)]
    return x+y

def add(A,U,V,M):
    if A.n==1:A.d=(A.d+U[0]*V[0])%M;return
    k=A.L.n
    A.LR.append((U[:k],V[k:]));A.RL.append((U[k:],V[:k]))
    add(A.L,U[:k],V[:k],M);add(A.R,U[k:],V[k:],M)

def mult(A,B,M):
    if A.n==1:return Mat(1,d=A.d*B.d%M)
    L,R=mult(A.L,B.L,M),mult(A.R,B.R,M)
    LR=[(mv(A.L,u,M),v) for u,v in B.LR]+[(u,mv(B.R,v,M,True)) for u,v in A.LR]
    RL=[(mv(A.R,u,M),v) for u,v in B.RL]+[(u,mv(B.L,v,M,True)) for u,v in A.RL]
    def correction(C,X,Y):
        for u,v in X:
            coeff=[dot(v,w,M) for w,z in Y]
            z=[sum(a*f[j] for a,(w,f) in zip(coeff,Y))%M for j in range(len(u))]
            add(C,u,z,M)
    correction(L,A.LR,B.RL);correction(R,A.RL,B.LR)
    return Mat(A.n,L,R,LR,RL)

def recover_tree(G,a,b):
    if b-a==1:return None
    k=(a+b)//2
    D,U,V=recover([{y-k for y in G[x] if k<=y<b} for x in range(a,k)],b-k)
    return D,U,V,recover_tree(G,a,k),recover_tree(G,k,b)

def vt(x):return (x&-x).bit_length()-1

def maxval(T):
    return 0 if T is None else max(vt(T[0]),maxval(T[3]),maxval(T[4]))

def scale(T,b,M):
    if T is None:return Mat(1)
    D,U,V,L,R=T
    a=vt(D); c=(1<<(b-a))*pow(D>>a,-1,M)
    F=[([c*x%M for x in u],list(v)) for u,v in zip(zip(*U),zip(*V))]
    L,R=scale(L,b,M),scale(R,b,M)
    return Mat(L.n+R.n,L,R,F,[(v,u) for u,v in F])

def diag(A):
    return [A.d] if A.n==1 else diag(A.L)+diag(A.R)

def diamond(A,B,M):
    if A.n==1:return 0
    z=diamond(A.L,B.L,M)+diamond(A.R,B.R,M)
    for F,H in ((A.LR,B.LR),(A.RL,B.RL)):
        for (u,v),(x,y),(s,t) in product(F,H,H):
            z+=(sum(a*b*c for a,b,c in zip(u,x,s))%M)*(sum(a*b*c for a,b,c in zip(v,y,t))%M)
    return z%M

def parts(I):
    if not I:
        yield ();return
    x,*R=I
    for P in parts(R):
        yield ((x,),)+P
        for j in range(len(P)):
            yield P[:j]+((x,)+P[j],)+P[j+1:]

def classify(n,E):
    e=len(E)
    if n==6:return 'hexagon'
    if n==5:return {5:'square_leaf',6:'two_triangles'}[e]
    if n==4:
        if e==3:return 'star' if max(sum(v in q for q in E) for v in range(n))==3 else 'path4'
        if e==4:return 'paw' if max(sum(v in q for q in E) for v in range(n))==3 else 'square'
        if e==5:return 'diamond'
    if n==3:return 'triangle' if e==3 else 'path3'
    if n==2:return 'edge'
    raise ValueError((n,E))

def coeffs():
    C=Counter();Q={}
    for P in parts(list(range(6))):
        a={v:i for i,B in enumerate(P) for v in B}
        E={tuple(sorted((a[v],a[(v+1)%6]))) for v in range(6)}
        if any(x==y for x,y in E):continue
        name=classify(len(P),E)
        mu=1
        for B in P:mu*=(-1)**(len(B)-1)*factorial(len(B)-1)
        C[name]+=mu
        Q[name]=(len(P),E)
    return dict(C),Q

def product_tree(T):
    if T is None:return 1
    return T[0]*product_tree(T[3])*product_tree(T[4])

def crt_scale(T,M):
    if T is None:return Mat(1)
    D,U,V,L,R=T
    c=pow(D,-1,M)
    F=[([c*x%M for x in u],list(v)) for u,v in zip(zip(*U),zip(*V))]
    L,R=crt_scale(L,M),crt_scale(R,M)
    return Mat(L.n+R.n,L,R,F,[(v,u) for u,v in F])

def edgevalue(A,i,j,M):
    if A.n==1:return A.d
    k=A.L.n
    if i<k and j<k:return edgevalue(A.L,i,j,M)
    if i>=k and j>=k:return edgevalue(A.R,i-k,j-k,M)
    H,x,y=(A.LR,i,j-k) if i<k else (A.RL,i-k,j)
    return sum(u[x]*v[y] for u,v in H)%M

def formulas(G,A,S,M,audit=False):
    n=len(G)
    P=mult(A,A,M); Q=mult(P,A,M); U=mult(P,P,M); V=mult(Q,Q,M)
    t,f,h=map(diag,(Q,U,V))
    d=[len(x)*S for x in G]
    source_diamond=(2*S*sum(edgevalue(P,i,j,M)**2 for i in range(n) for j in G[i] if i<j))%M
    if audit:assert source_diamond==diamond(A,P,M)
    stats={
      'hexagon':(6,sum(h)), 'square_leaf':(5,sum(x*y for x,y in zip(d,f))),
      'two_triangles':(6,sum(x*x for x in t)), 'diamond':(5,source_diamond),
      'triangle':(3,sum(t)), 'paw':(4,sum(x*y for x,y in zip(d,t))),
      'square':(4,sum(f)), 'star':(3,sum(x**3 for x in d)),
      'path4':(3,sum(x*y for x,y in zip(d,mv(A,d,M)))), 'path3':(2,sum(x*x for x in d)),
      'edge':(1,sum(d))}
    if audit:
        for B,k in ((A,1),(P,2),(Q,3),(U,4),(V,6)):
            for i in range(n):
                x=[int(i==j) for j in range(n)]
                for _ in range(k):x=[sum(x[j] for j in G[l]) for l in range(n)]
                assert mv(B,[int(i==j) for j in range(n)],M)==[y*(S**k)%M for y in x]
    return stats

def all_stats(G,audit):
    n=len(G);T=recover_tree(G,0,n);b=maxval(T)
    M=1<<(6*b+6*(n+1).bit_length()+2)
    S=1<<b; A=scale(T,b,M)
    out={}
    for name,(e,val) in formulas(G,A,S,M,audit).items():
        x,rem=divmod(val%M,S**e);assert not rem
        out[name]=x
    return out,b

def all_stats_crt(G):
    n=len(G);T=recover_tree(G,0,n)
    Ds=product_tree(T)
    p=2;P=1;Z={}
    # Test fixture uses trial enumeration, not the production sieve/remainder tree.
    while P<=n**6:
        if Ds%p and all(p%d for d in range(2,int(p**0.5)+1)):
            data=formulas(G,crt_scale(T,p),1,p)
            for q,(_,w) in data.items():
                z=Z.get(q,0)
                Z[q]=z+P*((w-z)*pow(P,-1,p)%p)
            P*=p
        p+=1
    return Z


def literal(G,s,u,A):
    if len(A)==6:return int(s in G[u] and A[1]<A[-1])
    return sum(literal(G,s,v,A+(v,)) for v in G[u] if v>s and v not in A)

def hom(G,n,E):
    return sum(all(p[i] in G[p[j]] for i,j in E) for p in product(range(len(G)),repeat=n))

C,F=coeffs()
rng=Random(781)
active=0
for k in range(200):
    n=rng.randrange(2,11);p=rng.randrange(101)
    G=graph(n,(xy for xy in combinations(range(n),2) if rng.randrange(100)<p))
    z,b=all_stats(G,True)
    active+=b>0
    x=sum(C[q]*z[q] for q in C)
    assert x==12*sum(literal(G,i,i,(i,)) for i in range(n))
    if k<32 or b>0:
        assert z==all_stats_crt(G)
    if k<32:
        for q,(h,E) in F.items():assert z[q]==hom(G,h,E),(q,z[q])
assert active
print('Exact quotient coefficients',dict(sorted(C.items())))
print('PASS 200 full C6 and matrix power checks;', active, 'nontrivial 2-adic denominator cases; 32 literal quotient comparisons and CRT checks on those and all even-denominator cases')
