# Independent checker #2 for the two-step functional induction (target 2982/10000).
# Differences vs iter2.py: IEEE floats with outward rounding (nextafter) instead of Fractions;
# max over eps taken via the closed-form maximiser E*=c(sqrt(k/(k-1))-1) evaluated in interval
# arithmetic (iter2.py uses a tangent-line bound); psi max monotonicity (dec. in k, inc. in c, inc. in U);
# F1 on a different grid (default 1024 cells) computed by "guess-and-verify" depth-first splitting
# (iter2.py: best-first); stage 2 uses fixed round-robin split order t -> r -> d (iter2.py: widest side).
import sys, math
dn=lambda x: math.nextafter(x,-math.inf); up=lambda x: math.nextafter(x,math.inf)
def frac(sx):
    a,b=map(int,sx.split('/')); return a,b
a,b=frac(sys.argv[1]); TARGET=dn(a/b)            # must show bound <= TARGET (conservative)
NC=int(sys.argv[2]) if len(sys.argv)>2 else 1024
B0hi=up(2991/10000); B0lo=dn(2991/10000)
def mul(x,y): return up(x*y)                       # nonnegative operands, upper bound
def mul_lo(x,y): return dn(x*y)
def add(x,y): return up(x+y)
def add_lo(x,y): return dn(x+y)
def div(x,y): return up(x/y)
def div_lo(x,y): return dn(x/y)
def Tbar(t0,t1):
    if t0<=0.5<=t1: return 0.25
    return max(up(t0*up(1-t0)) if True else 0, up(t1*up(1-t1)))
def psimax_hi(klo,chi,Uhi):
    # Psi(k,c,U)=max_{0<=E<=U} E-kE^2/(c+E) is dec. in k, inc. in c and U. Closed form:
    # if U>=E*=c(sqrt(k/(k-1))-1): Psi=c(sqrt k - sqrt(k-1))^2 ; else Psi=psi(U) (psi increasing on [0,E*]).
    if Uhi<=0: return 0.0
    def psiU():
        return up(Uhi - dn(mul_lo(klo,mul_lo(Uhi,Uhi))/up(chi+Uhi)))
    if klo<=1.0: return psiU()
    q_lo=dn(math.sqrt(dn(klo/up(klo-1))))
    Estar_lo=max(0.0,dn(chi*dn(q_lo-1)))   # NB uses chi; E* inc. in c, but we only need: if Uhi<=E*(klo,chi) region test conservatively
    glob=mul(chi, up(up(math.sqrt(up(klo)))-dn(math.sqrt(dn(klo-1))))**2)
    glob=up(glob*(1+4e-16))
    # both psi(U) (valid if U<=E*) and glob (always valid) are upper bounds when U<=E*; when U>E* only glob.
    if Uhi<=Estar_lo: return min(psiU(),glob)
    return glob
def gam_hi(d0,d1,s1):   # upper bound of Gamma(d,s), d in [d0,d1], s<=s1
    sd=dn(s1-d0) if s1>d0 else 0.0
    sdh=up(s1-d0)
    if sdh<=0: return 0.0
    X=mul(B0hi,mul(sdh,sdh)); dd=mul(d1,d1)
    return add(mul(d1,sdh), div(mul(dd,X), max(add_lo(mul_lo(d0,d0),mul_lo(B0lo,mul_lo(sd,sd))), 1e-300)) if (d0>0 or sd>0) else min(dd,X))
def gam_hi2(d0,d1,s1):
    # d^2X/(d^2+X) <= min(d^2, X) and <= hi(d^2X)/lo(d^2+X)
    sdh=up(s1-d0)
    if sdh<=0: return 0.0
    sd=max(0.0,dn(s1-d1))
    Xh=mul(B0hi,mul(sdh,sdh)); Xl=mul_lo(B0lo,mul_lo(sd,sd)); dd=mul(d1,d1)
    denlo=add_lo(mul_lo(d0,d0),Xl)
    t2=min(dd,Xh) if denlo<=0 else min(dd,Xh,div(mul(dd,Xh),denlo))
    return add(mul(d1,sdh),t2)
def box1(t0,t1,d0,d1):
    d1e=min(d1,t1,1-t0)
    klo=max(1.0,dn(t0/d1e)) if d1e>0 else 1.0
    s1=up(1-t0)
    U=min(mul(B0hi,mul(s1,s1)), gam_hi2(d0,d1e,s1))
    return add(Tbar(t0,t1), psimax_hi(klo,mul(t1,t1),U))
def F0cell(u0,u1):
    X=mul(B0hi,mul(up(1-u0),up(1-u0))); dd=mul(u1,u1)
    g=add(Tbar(u0,u1), min(dd,X))   # u^2X/(u^2+X) <= min(u^2,X)
    return min(B0hi,g)
def sample_cell(t0,t1):
    best=0.0
    for i in range(9):
        t=t0+(t1-t0)*i/8
        s=1-t
        for j in range(1,60):
            d=min(t,s)*j/60
            if d<=0: continue
            U=min(2991/10000*s*s, d*(s-d)+0.2991*d*d*(s-d)**2/(d*d+0.2991*(s-d)**2))
            k=t/d; c=t*t
            E=U if k<=1 else min(U,c*(math.sqrt(k/(k-1))-1))
            best=max(best,t*s+E-k*E*E/(c+E),t*s)
    return best
def verify1(t0,t1,v):
    # returns rigorous upper bound: max(v, bounds of leaves forced at depth limit)
    st=[(t0,t1,0.0,min(t1,1-t0),0)]; out=v
    while st:
        a0,a1,c0,c1,dep=st.pop()
        if c0>a1 or c0>=1-a0: continue
        bb=box1(a0,a1,c0,c1)
        if bb<=v: continue
        if dep>=24: out=max(out,bb); continue
        if dep%2==0: m=(a0+a1)/2; st+=[(a0,m,c0,c1,dep+1),(m,a1,c0,c1,dep+1)]
        else: m=(c0+c1)/2; st+=[(a0,a1,c0,m,dep+1),(a0,a1,m,c1,dep+1)]
    return out
F1=[]
for i in range(NC):
    u0=i/NC; u1=(i+1)/NC
    f0=F0cell(u0,u1)
    v=up(sample_cell(u0,u1)+2e-6)
    F1.append(min(verify1(u0,u1,v),f0))
print('stage1: max F1',max(F1),flush=True)
def F1max(ulo,uhi):
    i0=max(0,min(NC-1,int(math.floor(dn(ulo)*NC)))); i1=max(0,min(NC-1,int(math.floor(up(uhi)*NC))))
    return max(F1[i0:i1+1])
st=[(0.0,1.0,0.0,0.5,0.0,1.0,0)]; n=0; worst=0.0
while st:
    t0,t1,d0,d1,r0,r1,dep=st.pop(); n+=1
    if d0>t1 or d0>=1-t0: continue
    rlo=max(r0,d0); rhi=min(r1,1-t0)
    if rlo>rhi: continue
    d1e=min(d1,t1,1-t0)
    f=F1max(dn(d0/rhi) if rhi>0 else 0.0, min(1.0,up(d1e/rlo)) if rlo>0 else 1.0)
    cap=mul(f,mul(rhi,rhi))
    klo=max(1.0,dn(t0/d1e)) if d1e>0 else 1.0
    bnd=add(Tbar(t0,t1),psimax_hi(klo,mul(t1,t1),cap))
    if bnd<=TARGET: worst=max(worst,bnd); continue
    if dep>90: print('FAIL',t0,t1,d0,d1,r0,r1,bnd); sys.exit(1)
    ax=dep%3
    if ax==0: m=(t0+t1)/2; st+=[(t0,m,d0,d1,r0,r1,dep+1),(m,t1,d0,d1,r0,r1,dep+1)]
    elif ax==1: m=(r0+r1)/2; st+=[(t0,t1,d0,d1,r0,m,dep+1),(t0,t1,d0,d1,m,r1,dep+1)]
    else: m=(d0+d1)/2; st+=[(t0,t1,d0,m,r0,r1,dep+1),(t0,t1,m,d1,r0,r1,dep+1)]
print('target',sys.argv[1],'NC',NC,'CERTIFIED boxes',n,'max leaf',worst)
