"""Exact reference for the three-regime mixed search; requires SymPy.

Fixed parameters 20,12 and the default kernel thresholds implement the
159/482 algorithm. Arithmetic/library constants are not a wall-time claim.
"""
from fractions import Fraction as F
from itertools import islice
from math import factorial, gcd, isqrt, lcm
from random import Random
from sys import argv
from os import environ
from subprocess import run

from sympy import Matrix, Poly, QQ, symbols
from mixed_lattice_exponents import f_series, iroot, powers, cf_pair

Z=symbols("z")

def integer_lll_normal(rows):
    """Textbook exact rational LLL, tracking the first reduced row's coefficients."""
    b=[list(map(int,row)) for row in rows.tolist()]
    d=len(b)
    U=[[int(i==j) for j in range(d)] for i in range(d)]
    def gram():
        orth=[];norm=[];mu=[[F(0)]*d for _ in range(d)]
        for i,v in enumerate(b):
            w=list(map(F,v))
            for j,q in enumerate(orth):
                a=sum(x*y for x,y in zip(w,q))/norm[j]
                mu[i][j]=a
                w=[x-a*y for x,y in zip(w,q)]
            orth.append(w)
            norm.append(sum(x*x for x in w))
        assert all(norm)
        return mu,norm
    mu,squared=gram()
    k=1
    while k<d:
        for j in range(k-1,-1,-1):
            q=(mu[k][j]+F(1,2)).__floor__()
            if q:
                b[k]=[a-q*z for a,z in zip(b[k],b[j])]
                U[k]=[a-q*z for a,z in zip(U[k],U[j])]
                mu[k][j]-=q
                for l in range(j):
                    mu[k][l]-=q*mu[j][l]
        t=mu[k][k-1]
        if squared[k]>=(F(3,4)-t*t)*squared[k-1]:
            k+=1
            continue
        # Gram-Schmidt update after adjacent interchange. Values in columns
        # < k-1 just exchange; later rows keep the same orthogonal remainder.
        v=squared[k]+t*t*squared[k-1]
        kappa=squared[k-1]/v
        squared[k],squared[k-1]=squared[k]*kappa,v
        b[k],b[k-1]=b[k-1],b[k]
        U[k],U[k-1]=U[k-1],U[k]
        for j in range(k-1):
            mu[k][j],mu[k-1][j]=mu[k-1][j],mu[k][j]
        mu[k][k-1]=t*kappa
        for i in range(k+1,d):
            w=mu[i][k]
            mu[i][k]=mu[i][k-1]-t*w
            mu[i][k-1]=w+mu[k][k-1]*mu[i][k]
        k=max(1,k-1)
    fresh, norms=gram()
    assert fresh==mu and norms==squared
    assert all(abs(mu[i][j])<=F(1,2) for i in range(d) for j in range(i))
    assert all(squared[k]>=(F(3,4)-mu[k][k-1]**2)*squared[k-1] for k in range(1,d))
    return b[0],U[0]

def lll_block(A,B,delta,Q,y0,H,d,s,P0,Cd):
    """Return all (x,y) in a thin block, and the verified rational normal width."""
    D=d+s
    coeff=f_series(A,B,delta,y0,d)
    scale=1<<((d+1)*Q.bit_length()+12)
    r=F(isqrt((B*y0**3+delta)*scale**2//A),scale)
    approx=[(a*r*scale).__floor__()*F(1,scale) for a in coeff]
    mat=[[F(0)]*D for _ in range(D)]
    offset=[F(0)]*D
    for i in range(1,d+1):
        mat[i-1][i-1]=F(H**i)
    for j in range(s):
        E=F(Cd*P0*H**(d+1),Q**(d-j+1))
        row=d+j
        offset[row]=(approx[0] if j==0 else 0)-E
        mat[row][row]=2*E
        for i in range(max(1,j),d+1):
            mat[row][i-1]=approx[i-j]*H**i
    import os
    normal=None
    if not os.environ.get("MIXED_FORCE_LLL"):
        # Direct tangent candidates are only an acceleration. Test their
        # exact width over the whole padded box before accepting any.
        slope=approx[1]
        a,z=slope.numerator,slope.denominator
        p,pp,q,qq=1,0,0,1
        while z:
            c,a,z=a//z,z,a%z
            p,pp,q,qq=c*p+pp,p,c*q+qq,q
            if q>H:
                break
            row=[0]*D;row[0]=-p;row[d]=q
            w=[q*mat[d][i]-p*mat[0][i] for i in range(D)]
            if sum(map(abs,w))<1:
                normal=row;v=w;break
    if normal is None:
        den=lcm(*(a.denominator for row in mat for a in row))
        integer_rows=[[int(a*den) for a in row] for row in mat]
        order=sorted(range(D),key=lambda j:sum(a*a for a in integer_rows[j]))
        source=Matrix([integer_rows[j] for j in order])
        command=environ.get("MIXED_LLL_BACKEND")
        if command:
            inputs=source.tolist()
            data=f"{D} {den}\n"+"".join(" ".join(map(str,row))+"\n" for row in inputs)
            normal=list(map(int,run([command], input=data, text=True, capture_output=True,check=True).stdout.split()))
            assert len(normal)==D
            b0=[sum(normal[i]*inputs[i][j] for i in range(D)) for j in range(D)]
        else:
            # Work around the float-backed MPQ floor in some SymPy releases,
            # only for this isolated process, then restore the imported module.
            import sympy.polys.matrices.lll as backend
            floor=getattr(backend,"mfloor",None)
            try:
                if floor is not None:
                    backend.mfloor=lambda v: int(v.numerator)//int(v.denominator)
                basis,T=source.lll_transform(delta=QQ(3,4))
                b0,normal=list(basis.row(0)),[int(a) for a in T.row(0)]
            except (AssertionError, OverflowError):
                b0,normal=integer_lll_normal(source)
            finally:
                if floor is not None:
                    backend.mfloor=floor
        u=normal
        normal=[0]*D
        for j,x in zip(order,u): normal[j]=x
        v=[F(int(a),den) for a in b0]
    assert any(normal)
    assert v==[sum(c*mat[i][j] for i,c in enumerate(normal)) for j in range(D)]
    width=sum(map(abs,v))
    assert width<1
    shift=sum(c*w for c,w in zip(normal,offset))
    lo=shift+sum(t for t in v if t<0)
    hi=shift+sum(t for t in v if t>0)
    k=lo.__ceil__()
    if k>hi:
        return set(),width
    U=Poly(sum(normal[i-1]*Z**i for i in range(1,d+1))-k,Z)
    V=Poly(sum(normal[d+j]*Z**j for j in range(s)),Z)
    R=A*U**2-Poly(B*(y0+Z)**3+delta,Z)*V**2
    assert not R.is_zero
    out=set()
    for z in R.ground_roots():
        if z.denominator!=1 or not 0<=z<H:
            continue
        h=int(z); y=y0+h; n=B*y**3+delta
        x=isqrt(n//A)
        if x and A*x*x==n:
            out.add((x,y))
    return out,width

def block_size(A,B,Q,d,s):
    P0=1+isqrt(B*Q**3//A)
    L,C,_,_=powers(d,s); D=d+s; Cd=32*4**(d+1)
    # With V <= 1/(2^(D²) D^D), LLL's ordinary first-vector bound
    # implies normal width at most sqrt(D)*2^((D-1)/4)*V^(1/D) < 1.
    factor=(1<<(D*D))*D**D*(2*Cd*P0)**s
    H=min(Q//8,iroot(Q**C//factor,L))
    return H,P0,Cd

def fixed_pair(A,B,delta,X,d=20,s=12):
    y_max=iroot(X//B,3)
    for y in [1] if y_max else []:
        n=B*y**3+delta
        if 0<n<=X:
            x=isqrt(n//A)
            if x and A*x*x==n:
                yield x,y
    Q=2
    while Q<=y_max:
        limit=min(2*Q,y_max+1)
        if (16*B*Q**3)>=A:
            H,P0,Cd=block_size(A,B,Q,d,s)
            if H<16:
                for y in range(Q,limit):
                    n=B*y**3+delta
                    if 0<n<=X:
                        x=isqrt(n//A)
                        if x and A*x*x==n:
                            yield x,y
            else:
                for start in range(Q,limit,H):
                    found,_=lll_block(A,B,delta,Q,start,H,d,s,P0,Cd)
                    for x,y in found:
                        if y<limit and A*x*x<=X:
                            yield x,y
        Q*=2

def cube_kernels(X):
    for d in range(1,iroot(X,5)+1):
        D=d**5
        for c in range(1,iroot(X//D,4)+1):
            yield D*c**4

def primes_through(n):
    rows=bytearray(b"\1")*(n+1)
    for i in range(2,isqrt(n)+1):
        if rows[i]:
            rows[i*i::i]=b"\0"*((n-i*i)//i+1)
    return [i for i in range(2,n+1) if rows[i]]

def products(xs):
    levels=[xs]
    while len(levels[-1])>1:
        a=levels[-1]
        levels.append([a[i]*(a[i+1] if i+1<len(a) else 1)for i in range(0,len(a),2)])
    return levels

def remainders(P,xs):
    levels=products(xs); values=[P%levels[-1][0]]
    for a in reversed(levels[:-1]):
        values=[values[i//2]%x for i,x in enumerate(a)]
    return values

def neighbors(X,T):
    C=iroot(X,5)+1
    primes=primes_through(C)
    P=products(primes)[-1][0] if primes else 1
    def records():
        for B in cube_kernels(X):
            if B<=T:
                continue
            for y in range(1,iroot(X//B,3)+1):
                n=B*y**3
                for m in (n-1,n+1):
                    if 1<=m<=X:
                        yield m,n
    stream=records()
    while batch:=list(islice(stream,C)):
        for (m,n),rr in zip(batch,remainders(P,[x for x,y in batch]),strict=True):
            g=gcd(m,rr)
            if m%(g*g):
                continue
            q=m
            while (z:=gcd(q,g))>1:
                q//=z
            if isqrt(q)**2==q or iroot(q,3)**3==q:
                yield m,n

def search(X,d=20,s=12,limits=None):
    # Returns (squarefull, cubefull) minima for their respective orientation.
    if X<1:
        return {}
    U,T=limits or (iroot(X**87,241),iroot(X**10,241))
    best={}
    def take(m,n):
        sign=1 if m>n else -1
        if sign not in best or min(m,n)<min(*best[sign]):
            best[sign]=(m,n)
    for B in cube_kernels(T):
        for delta in (-1,1):
            for a in range(1,iroot(U,3)+1):
                A=a**3
                for x,y in fixed_pair(A,B,delta,X,d,s):
                    take(A*x*x,B*y**3)
            for x in range(1,isqrt(X//(U+1))+1):
                # U is an integer floor: a^3 > U implies a^3 >= U+1.
                for a,y in cf_pair(x*x,B,delta,X):
                    take(x*x*a**3,B*y**3)
    for m,n in neighbors(X,T):
        take(m,n)
    return best

def tests():
    tested=0
    for X in [1,8,9,26,27,64,729,1000,12168,100000]:
        v=[255]*(X+1)
        for p in primes_through(X):
            for j in range(p,X+1,p):
                m,e=j,0
                while m%p==0:
                    m//=p;e+=1
                v[j]=min(v[j],e)
        expected={}
        for n in range(1,X):
            if v[n]>=2 and v[n+1]>=3: expected.setdefault(-1,(n,n+1))
            if v[n]>=3 and v[n+1]>=2: expected.setdefault(1,(n+1,n))
        for limits in [None,(X,X),(1,X),(1,1),(10,30)]:
            assert search(X,limits=limits)==expected
            tested+=1
    rng=Random(367036)
    for _ in range(40):
        X0=5000; A=rng.randint(1,200);B=rng.randint(1,30);delta=rng.choice((-1,1))
        expected=set()
        for y in range(1,iroot(X0//B,3)+1):
            n=B*y**3+delta
            x=isqrt(n//A)
            if x>0 and n<=X0 and A*x*x==n:expected.add((x,y))
        assert set(fixed_pair(A,B,delta,X0,d=3,s=2))==expected
    widths=[]
    for d,s,bits in [(2,1,22),(3,2,26),(7,4,35),(20,12,16)]:
        Q=1<<bits; y0=Q+101
        delta=-1;B=16
        A=B*(y0+3)**3+delta
        H,P0,Cd=block_size(A,B,Q,d,s)
        assert H>3
        sol,w=lll_block(A,B,delta,Q,y0,H,d,s,P0,Cd)
        assert (1,y0+3) in sol
        widths.append((d+s,H,float(w)))
    canonical=[]
    for A,B,Q,delta in [(1,16,1<<24,1),(8,1,1<<26,-1),(27,32,1<<28,1)]:
        H,P0,Cd=block_size(A,B,Q,20,12)
        assert H>=16
        y0=Q+190
        got,w=lll_block(A,B,delta,Q,y0,H,20,12,P0,Cd)
        expected=set()
        for y in range(y0,y0+H):
            n=B*y**3+delta
            x=isqrt(n//A)
            if x>0 and A*x*x==n:
                expected.add((x,y))
        assert got==expected
        canonical.append((A,B,H))
    print(tested,"full finite search controls; 40 literal fixed-pair controls")
    print('32-dimensional actual kernel pairs (A,B,H):',canonical)
    print("positive thin LLL blocks (dimension, H, verified width):",widths)

if __name__=="__main__":
    if len(argv)>1:
        print(search(int(argv[1])))
    else:
        tests()
