"""Exact source-first *local interval* affine rectangle solver; not a production bound."""
import argparse
from fractions import Fraction as Fr
from itertools import product
from math import gcd, lcm
from typing import NamedTuple
import sympy as S
import sympy.polys.matrices.lll as slll
from lll_fraction import gso

s,t,x,y=S.symbols('s t x y')
Q=S.Rational

class Row(NamedTuple):
    K:int; L:int; p:int; q:int
    A:int; C:int; B:int; D:int
    mid:object; half:object
    I:int=2; J:int=4

def exact_floor(z):
    return int(z.numerator)//int(z.denominator)

def exact_lll(M):
    # SymPy 1.14's math.floor on PythonMPQ may round through float.
    # The scoped replacement keeps the library's closest-integer choice exact.
    old=slll.mfloor
    try:
        slll.mfloor=exact_floor
        R,T=M.lll_transform()
    finally:
        slll.mfloor=old
    assert T*M==R and abs(T.det())==1
    return R,T

def iroot(z,k):
    if z<0:raise ValueError(z)
    a,b=0,1
    while b**k<=z:b*=2
    while b-a>1:
        m=(a+b)//2
        if m**k<=z:a=m
        else:b=m
    return a

def rat_root_lower(z,k,W):
    z=Q(z)
    return Q(iroot(int(z.p)*W**k//int(z.q),k),W)

def floor_ratio_root(n,d,p,W=1):
    return rat_root_lower(Q(n,d),p,W)

def dyad_upper(y):
    y=Q(y); assert y>0
    k=int(y.p).bit_length()-int(y.q).bit_length()
    b=Q(2)**k
    return b if b>=y else 2*b

def jet_aux(R, stats):
    K,L,p,q,A,C,B,D,s0,H,I,J=R
    s0,H=Q(s0),Q(H)
    assert s0-H>0 and H>0 and H/s0<=Q(1,4)
    mons=list(product(range(I+1),range(J+1)));r=len(mons)
    W= max(100,4*K*A**p*B**q)
    f0=rat_root_lower(Q(L,K)*(Q(D,B)**q)*(Q(C,A)**p)*s0**(-q),p,W)
    assert f0>0
    # |t^p-f(s)^p|<=1/(K A^p B^q) and t>=1/2.
    # Replacing f(s0) by f0 perturbs f(s) by <=2^q/W for H/s0<=1/4.
    E=Q(2**(p-1),K*A**p*B**q)+Q(2**q,W)
    raw_scales=[A**i*C**(I-i)*B**j*D**(J-j) for i,j in mons]
    trunc=max(r+3,2*(J+q*I)+2)
    def col(u,v):
        return S.Matrix([S.binomial(i,v)*S.binomial(j-Q(q,p)*(i-v),u)*f0**(i-v)*s0**(j-u) if i>=v else 0 for i,j in mons])
    jets=[(H**u*E**v,u,v) for v in range(I+1) for u in range(trunc)]
    jets.sort(reverse=True)
    raw=S.Matrix.hstack(*(col(u,v) for _,u,v in jets))
    _,pivots=raw.rref()
    assert len(pivots)==r
    P=raw[:,list(pivots)];Qinv=P.inv();expanded=Qinv*raw
    bounds=[sum(abs(expanded[i,j])*wt for j,(wt,_,_) in enumerate(jets)) for i in range(r)]
    tail=[]
    for i,j in mons:
        vtot=Q(0)
        for v in range(i+1):
            exponent=j-Q(q,p)*(i-v)
            ratio=(H/s0)*(trunc+abs(exponent))/(trunc+1)
            assert ratio<=Q(1,2)
            vtot+=2*abs(S.binomial(i,v)*S.binomial(exponent,trunc))*E**v*f0**(i-v)*s0**j*(H/s0)**trunc
        tail.append(vtot)
    bounds=[(v+sum(abs(Qinv[i,j])*tail[j] for j in range(r)))*2**(I+J) for i,v in enumerate(bounds)]
    Z=S.diag(*[1/dyad_upper(z) for z in bounds])*Qinv*S.diag(*[Q(1,z) for z in raw_scales])
    Lcm=lcm(*[int(z.q) for z in Z])
    int_basis=Z.T*Lcm
    red,T=exact_lll(int_basis)
    _,gs,_=gso(red.tolist())
    start=r
    while start and gs[start-1]>r*Lcm**2:start-=1
    stats['rank']=r;stats['normal_jets']=sum(jets[i][2]>0 for i in pivots)
    stats['auxiliaries']=r-start
    if start==r:return []
    Uinv=T.T.inv()
    out=[]
    for i in range(start,r):
        P0=S.Poly(sum(Uinv[i,k]*scale*t**jj[0]*s**jj[1] for k,(jj,scale) in enumerate(zip(mons,raw_scales))),s,t)
        out.append(P0.primitive()[1])
    return out

def rr(P,z):
    P=S.Poly(P,z)
    if P.is_zero:return None
    return [Q(root) for root in P.ground_roots()]

def intersect(F,G,u=s,v=t):
    """Return all rational affine intersections or None for a shared component."""
    F,G=S.Poly(F,u,v),S.Poly(G,u,v)
    if not F.total_degree() or not G.total_degree():return set()
    # Two nonconstant polynomials independent of the eliminated variable
    # can share a vertical component even though their resultant is 1.
    if F.degree(v)==G.degree(v)==0:
        return None if S.gcd(F,G).total_degree()>0 else set()
    Res=S.Poly(S.resultant(F.as_expr(),G.as_expr(),v),u)
    roots=rr(Res,u)
    if roots is None:return None
    out=set()
    for a in roots:
        A=S.Poly(F.as_expr().subs(u,a),v)
        B=S.Poly(G.as_expr().subs(u,a),v)
        if A.is_zero and B.is_zero:return None
        H=B if A.is_zero else A if B.is_zero else S.gcd(A,B)
        for b in rr(H,v) or []:
            assert F.eval({u:a,v:b})==G.eval({u:a,v:b})==0
            out.add((a,b))
    return out

def decode(R,z,w):
    raw_s=z*Q(R.B,R.D);raw_t=w*Q(R.A,R.C)
    a,c,b,d=map(int,(raw_t.p,raw_t.q,raw_s.p,raw_s.q))
    if not(R.A<=a<2*R.A and R.C<=c<2*R.C and R.B<=b<2*R.B and R.D<=d<2*R.D):return None
    if abs(z-R.mid)>R.half:return None
    if abs(R.K*a**R.p*b**R.q-R.L*c**R.p*d**R.q)!=1:return None
    return a,c,b,d

def algebraic_factor_slice(R,G,stats):
    """Small exact affine denominator slices. This is not the asymptotic enumerator."""
    out=set()
    for c in range(R.C,2*R.C):
        for d in range(R.D,2*R.D):
            # y=b, x=a. Incidence with the factor and literal signed gap.
            F=G.as_expr().subs({s:y*Q(R.D,d*R.B),t:x*Q(R.C,c*R.A)})
            for sig in (-1,1):
                H=R.K*x**R.p*y**R.q-R.L*c**R.p*d**R.q-sig
                Z=intersect(F,H,x,y)
                stats['affine_slices']=stats.get('affine_slices',0)+1
                if Z is None:
                    # Shared component or degenerate projection: exact local scan of y,
                    # recovering x by an integer root; no asymptotic assertion.
                    stats['shared_slice_scans']=stats.get('shared_slice_scans',0)+1
                    Z=set()
                    for b in range(R.B,2*R.B):
                        k=R.K*b**R.q
                        if (R.L*c**R.p*d**R.q+sig)%k:continue
                        z=(R.L*c**R.p*d**R.q+sig)//k
                        if z<=0:continue
                        a=iroot(z,R.p)
                        if a**R.p==z and F.subs({x:a,y:b})==0:Z.add((Q(a),Q(b)))
                for a,b in Z:
                    if a.q!=1 or b.q!=1 or gcd(int(a),c)!=1 or gcd(int(b),d)!=1:continue
                    C=decode(R,b*Q(R.D,d*R.B),a*Q(R.C,c*R.A))
                    if C:out.add(C)
    return out

def solve(R, *, split_first=False, force_affine=False):
    stats={};aux=jet_aux(R,stats)
    if not aux:raise ArithmeticError('local interval not certified by real auxiliary; shrink it or choose other degrees')
    factor_lists=[S.factor_list(P.as_expr(),s,t)[1] for P in aux]
    stats['factors']=[[(P.degree(s),P.degree(t),mult) for expr,mult in items for P in (S.Poly(expr,s,t),)] for items in factor_lists]
    out=set()
    first=max(range(len(aux)),key=lambda i:len(factor_lists[i])) if split_first else 0
    stats['first_factor_index']=first
    other=[] if force_affine else [G for i,G in enumerate(aux) if i!=first]
    for expr,mult in factor_lists[first]:
        F=S.Poly(expr,s,t)
        # Try independent checked auxiliaries before conducting affine chart slices.
        for G in other:
            Z=intersect(F,G)
            if Z is not None:
                stats['zero_dimensional']=stats.get('zero_dimensional',0)+1
                for zz,ww in Z:
                    C=decode(R,zz,ww)
                    if C:out.add(C)
                break
        else:
            out.update(algebraic_factor_slice(R,F,stats))
    return out,stats

def box(v):return 1<<(v.bit_length()-1)

def plant(a,c,b,d,p,q,width=0):
    U=a**p*b**q;V=c**p*d**q
    assert gcd(U,V)==1
    K=pow(U,-1,V)+V;L=(K*U-1)//V
    A,C,B,D=map(box,(a,c,b,d))
    val=Q(b*D,d*B)
    if not width:width=max(64,2*iroot(K*U,6))
    center=Q(2*int(val*width)+1,2*width)
    return Row(K,L,p,q,A,C,B,D,center,Q(1,2*width))

def oracle(R):
    return {(a,c,b,d) for a,c,b,d in product(range(R.A,2*R.A),range(R.C,2*R.C),range(R.B,2*R.B),range(R.D,2*R.D))
      if abs(Q(b*R.D,d*R.B)-R.mid)<=R.half and abs(R.K*a**R.p*b**R.q-R.L*c**R.p*d**R.q)==1}

if __name__=='__main__':
    assert intersect(s-1,(s-1)*(s+1)) is None
    assert intersect(s-1,s+1)==set()
    print("vertical shared-component controls: 2",flush=True)
    for sample in ((11,13,17,19,3,4),(13,11,19,17,3,5),(7,11,13,17,3,4)):
        R=plant(*sample)
        O=oracle(R);ans,stats=solve(R,split_first=True)
        assert ans==O=={sample[:4]} and stats.get('zero_dimensional',0)
        print('split-priority',sample,ans,stats,flush=True)
    # Uses the literal gap equation and an actual mixed high-rank factor,
    # not a second independently generated relation.
    R=plant(3,5,7,11,3,4)
    ans,stats=solve(R,force_affine=True)
    assert ans==oracle(R)=={(3,5,7,11)} and stats.get('affine_slices',0) and not stats.get('shared_slice_scans',0)
    assert any(a and b for a,b,_ in stats['factors'][0])
    print('one-auxiliary affine intersections',ans,stats,flush=True)
    # Shift the chart away from the planted ratio and reverse the orientation
    # in separate fixtures, preserving exact boxes and raw endpoints.
    R=plant(5,7,11,13,3,4)
    blank=R._replace(mid=R.mid+6*R.half)
    ans,stats=solve(blank)
    assert ans==oracle(blank)==set()
    print('empty',ans,stats,flush=True)
    mirror=Row(R.L,R.K,R.p,R.q,R.C,R.A,R.D,R.B,Q(1)/R.mid,R.half*3)
    ans,stats=solve(mirror)
    assert ans==oracle(mirror)=={(7,5,13,11)}
    print('negative gap',ans,stats,flush=True)
