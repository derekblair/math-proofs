# Independent checker #2: generic outward-rounded floating interval arithmetic,
# 3-D boxes in (t,d,lam) with E = lam*U(t,d), lam in [0,1] (covers E in [0,U] exactly),
# round-robin splitting t->d->lam, explicit stack (no recursion), no monotonicity shortcuts
# except interval rules themselves.
import sys, math
from fractions import Fraction
num,den=map(int,sys.argv[1].split('/')); 
dn=lambda x: math.nextafter(x,-math.inf); up=lambda x: math.nextafter(x,math.inf)
class I:
    __slots__=('lo','hi')
    def __init__(s,lo,hi=None): s.lo=lo; s.hi=lo if hi is None else hi
    def __add__(a,b): b=b if isinstance(b,I) else I(b,b); return I(dn(a.lo+b.lo),up(a.hi+b.hi))
    def __sub__(a,b): b=b if isinstance(b,I) else I(b,b); return I(dn(a.lo-b.hi),up(a.hi-b.lo))
    def __mul__(a,b):
        b=b if isinstance(b,I) else I(b,b)
        p=[a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi]; return I(dn(min(p)),up(max(p)))
    def __truediv__(a,b):
        b=b if isinstance(b,I) else I(b,b)
        assert b.lo>0, 'div by interval containing 0'
        p=[a.lo/b.lo,a.lo/b.hi,a.hi/b.lo,a.hi/b.hi]; return I(dn(min(p)),up(max(p)))
def imin(a,b): return I(min(a.lo,b.lo),min(a.hi,b.hi))
def imax(a,b): return I(max(a.lo,b.lo),max(a.hi,b.hi))
# beta as outward interval
B=I(dn(num/den),up(num/den)); beta_lo=dn(num/den)  # must prove Phi_hi <= beta_lo (conservative)
def phi_hi(t0,t1,d0,d1,l0,l1):
    t=I(t0,t1); d=I(d0,d1); lam=I(l0,l1)
    s=I(1.0)-t
    sd=imax(s-d,I(0.0))          # s-d >= 0 on the true domain (d<=1-t)
    X=B*sd*sd
    den_=d*d+X
    g2hi=None if den_.lo>0 else up(d.hi*d.hi)  # d^2X/(d^2+X) <= min(d^2,X)
    U1=B*s*s
    if g2hi is None: U2=d*sd+(d*d*X)/(d*d+X)
    else: U2=d*sd+I(0.0,up(min(g2hi,X.hi)))
    U=imin(U1,U2); U=I(max(U.lo,0.0),U.hi)
    E=lam*U
    T=t*s
    # k=t/d>=1 always (d<=t); interval of k: lower bound only matters in a lower bound of k*E^2/(c+E)
    klo=1.0 if d.hi==0 else max(1.0, dn(t.lo/d.hi))
    c=t*t
    if E.lo<=0: pen_lo=0.0
    else: pen_lo=dn(klo*dn(dn(E.lo*E.lo)/up(c.hi+E.hi)))
    return up(up(T.hi+E.hi)-pen_lo)
stack=[(0.0,1.0,0.0,0.5,0.0,1.0,0)]; n=0; worst=-1; maxdepth=0
while stack:
    t0,t1,d0,d1,l0,l1,dep=stack.pop(); n+=1
    if d0>t1 or d0>=1-t0: continue          # empty: domain is d<=t, d<1-t (dyadic floats, exact)
    d1c=min(d1,t1,up(1-t0))
    h=phi_hi(t0,t1,d0,d1c,l0,l1)
    if h<=beta_lo: worst=max(worst,h); maxdepth=max(maxdepth,dep); continue
    if dep>120: print('FAIL',t0,t1,d0,d1,l0,l1,h); sys.exit(1)
    ax=dep%3
    if ax==0: m=(t0+t1)/2; stack+= [(t0,m,d0,d1,l0,l1,dep+1),(m,t1,d0,d1,l0,l1,dep+1)]
    elif ax==1: m=(d0+d1)/2; stack+= [(t0,t1,d0,m,l0,l1,dep+1),(t0,t1,m,d1,l0,l1,dep+1)]
    else: m=(l0+l1)/2; stack+= [(t0,t1,d0,d1,l0,m,dep+1),(t0,t1,d0,d1,m,l1,dep+1)]
print('beta',sys.argv[1],'CERTIFIED boxes',n,'maxdepth',maxdepth,'max leaf',worst)
