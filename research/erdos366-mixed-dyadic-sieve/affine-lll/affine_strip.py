"""Synthetic exact translated-strip helper for small chosen degree pairs."""
from fractions import Fraction as F
from math import isqrt, lcm, ceil, floor, comb
import sympy as S
from lll_fraction import lll, gso, dot

def transpose(x):
    return list(map(list,zip(*x)))

def translate_compress(M, shift):
    """All x in Z^n with ||Mx-shift||_infty<=1 have the returned equality.
    None proves emptiness. A too-small determinant can instead raise ValueError.
    """
    denom=lcm(*(a.denominator for row in M for a in row))
    B,T=lll([[int(a*denom) for a in row] for row in transpose(M)])
    W,G,_=gso(B)
    v=[a*denom/G[-1] for a in W[-1]]
    radius=sum(map(abs,v))
    if radius*2>=1:
        raise ValueError("reshape block: no one-integer certificate")
    middle=dot(v,shift)
    left,right=ceil(middle-radius),floor(middle+radius)
    c=tuple(dot(v,row) for row in transpose(M))
    assert all(a.denominator==1 for a in c) and any(c)
    if left>right:
        return None
    assert left==right
    return tuple(map(int,c)),left

def rational_sqrt_lower(n,d,precision):
    return F(isqrt(n*precision*precision//d),precision)

def strip(C,M,e,root_residue,V,u0,U,H,D,Sd):
    """Validated O(H^(D+1)) Taylor neighborhood for a dyadic shell."""
    assert H>0 and 8*H<=V and 0<=root_residue<C
    N=C*u0**e-M
    assert N>0
    Q=1<<max(180,8*(C*max(1,U)**e*V**(D+2)).bit_length())
    g0=rational_sqrt_lower(N,C*C,Q)
    P=rational_sqrt_lower(U**(e-1)*V,C,Q)+F(1,Q)
    # q = q(0) sqrt(1 + sum_i r_i h^i).
    T=[F(1)]
    for k in range(1,D+1):
        rhs=F(C*comb(e,k)*u0**(e-k),N) if k<=e else F(0)
        T.append((rhs-sum(T[i]*T[k-i] for i in range(1,k)))/2)
    R=[]; offset=[]
    for k in range(1,D+1):
        R.append([F(i==k-1,H**k) for i in range(D+Sd)])
        offset.append(F(0))
    # 64 safely bounds q/P on the shell complex disk for e<=5 (see proof).
    for j in range(Sd):
        width=128*P*4**(D-j+1)*F(H**(D+1),V**(D-j+1))
        width+=sum(abs(T[k])*F(H**(k+j),Q) for k in range(D-j+1))
        p=[F(0)]*(D+1)
        for k in range(D-j+1):
            p[k+j]=g0*T[k]-(F(root_residue,C) if k==0 else 0)
        R.append([-p[k]/width for k in range(1,D+1)]+[F(i==j)/width for i in range(Sd)])
        offset.append(p[0]/width)
    return R,offset

def solve_block(C,M,e,r,u0,H,D,Sd,rows,shift):
    def literal(h):
        n=C*(u0+h)**e-M
        if n<=0: return None
        z=isqrt(n)
        return (u0+h,z) if z*z==n and z%C==r else None
    try:
        ans=translate_compress(rows,shift)
    except ValueError:
        return [a for h in range(H) if (a:=literal(h)) is not None],False
    if ans is None:
        return [],True
    c,b=ans
    h=S.Symbol("h")
    U=sum(c[k-1]*h**k for k in range(1,D+1))-b
    V=sum(c[D+j]*h**j for j in range(Sd))
    P=S.Poly((r*V-C*U)**2+(M-C*(u0+h)**e)*V**2,h)
    assert not P.is_zero  # positive M implies only simple roots of C*u^e-M
    hs=set()
    for (lo,hi),_ in P.intervals(inf=0,sup=H-1,eps=S.Rational(1,4)):
        hs.update(range(max(0,ceil(lo)),min(H-1,floor(hi))+1))
    return sorted(a for q in hs if (a:=literal(q)) is not None),True

def solve_row(C,M,e,r,lo,hi,D,Sd):
    """Inclusive exact interval for one supplied CRT residue. No dispatcher."""
    if hi<lo or hi<1 or C*hi**e<=M:
        return []
    a,b=0,hi
    while b-a>1:
        m=(a+b)//2
        if C*m**e>=M:b=m
        else:a=m
    alpha=b
    out=[]
    def push(u):
        N=C*u**e-M
        if N>0:
            t=isqrt(N)
            if t*t==N and t%C==r: out.append((u,t))
    if lo<=alpha<=hi:push(alpha)
    left=max(lo,alpha+1)
    n=D+Sd
    determinant_cut=2**(n*n+3*n)
    while left<=hi:
        V=1<<((left-alpha).bit_length()-1)
        U=alpha+2*V
        right=min(hi,U-1)
        while left<=right:
            lim=min(V//8,right-left+1)
            buf=None
            H=1
            while H<=lim:
                R,offset=strip(C,M,e,r,V,left,U,H,D,Sd)
                det=F(1)
                for i in range(n):
                    det*=R[i][i]
                if det<=determinant_cut:break
                buf=(H,R,offset)
                H*=2
            if buf is None:
                push(left);left+=1
            else:
                H,R,offset=buf
                result,certificate=solve_block(C,M,e,r,left,H,D,Sd,R,offset)
                assert certificate
                out.extend(result)
                left+=H
    return out
