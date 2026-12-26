# Checker B for the NEW-1 recursion: exact rationals (Fractions), sqrt-free.
# Bound: |E(H)|/σ² ≤ min(b1, w+), b1 = A + ε − kε²/(t²+ε), w+ = larger root of w² − (A+ε)w + kε² (none ⇒ infeasible).
# "min(b1,w+) ≤ v on ε∈[e0,e1]" is shown by EITHER  b1-bound ≤ v (tangent-line bound of the concave ψ)
#   OR  [ v ≥ (Ahi+e1)/2  and  v² − (Ahi+e1)v + klo·e0² ≥ 0 ]  (then v ≥ w+ or no root exists).
# Different from checker A: rationals, sqrt-free root test, tangent-based ψ bound, widest-side splitting,
# cell grid NC (default 768), stage-1 values by guess-and-verify with exact arithmetic.
import sys, math, os
from fractions import Fraction as Fr
b0=Fr(2982,10000); target=Fr(sys.argv[1]); NC=int(sys.argv[2]) if len(sys.argv)>2 else 768
def Tbar(t0,t1):
    if t0<=Fr(1,2)<=t1: return Fr(1,4)
    return max(t0*(1-t0),t1*(1-t1))
def psi_tan_hi(k,c,e0,e1):
    # max over [e0,e1] of psi(E)=E-kE^2/(c+E) (concave) <= tangent bound at E0 in [e0,e1]
    psi=lambda E: E-k*E*E/(c+E)
    dpsi=lambda E: 1-k*(E*E+2*c*E)/((c+E)**2)
    if k>1:
        Es=float(c)*(math.sqrt(float(k)/float(k-1))-1); E0=Fr(Es).limit_denominator(10**7)
    else: E0=e1
    E0=min(max(E0,e0),e1); g=dpsi(E0)
    return psi(E0)+max(g*(e0-E0),g*(e1-E0))
def ok_interval(Ahi,klo,chi,e0,e1,v):
    s=Ahi+e1
    if v>=s/2 and v*v-s*v+klo*e0*e0>=0: return True
    return Ahi+psi_tan_hi(klo,chi,e0,e1)<=v
def epscheck(Ahi,klo,chi,cap,v,lim=26):
    st=[(Fr(0),cap,0)]
    while st:
        e0,e1,dep=st.pop()
        if ok_interval(Ahi,klo,chi,e0,e1,v): continue
        if dep>=lim: return False
        m=(e0+e1)/2; st+=[(e0,m,dep+1),(m,e1,dep+1)]
    return True
def params(t0,t1,d0,d1):
    d1e=min(d1,t1,1-t0); klo=max(Fr(1),t0/d1e) if d1e>0 else Fr(1)
    return Tbar(t0,t1),klo,t1*t1,d1e
def gam_hi(d0,d1,s1):
    if s1-d0<=0: return Fr(0)
    X1=b0*(s1-d0)**2
    return d1*(s1-d0)+d1*d1*X1/(d1*d1+X1)
def F0cell(u0,u1):
    X=b0*(1-u0)**2
    return min(b0, Tbar(u0,u1)+(u1*u1*X/(u1*u1+X) if u1>0 else 0))
def sample(t0,t1):
    best=0.0; b=float(b0)
    for i in range(7):
        t=float(t0)+(float(t1)-float(t0))*i/6; s=1-t
        for j in range(1,50):
            d=min(t,s)*j/50
            if d<=0: continue
            C=min(b*s*s,d*(s-d)+b*d*d*(s-d)**2/(d*d+b*(s-d)**2)); A=t*s; k=t/d
            for l in range(41):
                E=C*l/40
                if E==0: best=max(best,A); continue
                disc=(A+E)**2-4*k*E*E
                if disc<0: continue
                best=max(best,min(A+E-k*E*E/(t*t+E),(A+E+math.sqrt(disc))/2))
    return best
def verify_cell(t0,t1,v):
    st=[(t0,t1,Fr(0),min(t1,1-t0),0)]
    while st:
        a0,a1,c0,c1,dep=st.pop()
        if c0>a1 or c0>=1-a0: continue
        Ahi,klo,chi,d1e=params(a0,a1,c0,c1); s1=1-a0
        cap=min(b0*s1*s1,gam_hi(c0,d1e,s1))
        if epscheck(Ahi,klo,chi,cap,v,22): continue
        if dep>=30: return False
        if (a1-a0)>=(c1-c0): m=(a0+a1)/2; st+=[(a0,m,c0,c1,dep+1),(m,a1,c0,c1,dep+1)]
        else: m=(c0+c1)/2; st+=[(a0,a1,c0,m,dep+1),(a0,a1,m,c1,dep+1)]
    return True
ck='iter3x_F1_NC%d.ckpt'%NC
F1=[Fr(x) for x in open(ck).read().split()] if os.path.exists(ck) else []
fh=open(ck,'a')
for i in range(len(F1),NC):
    u0=Fr(i,NC); u1=Fr(i+1,NC); f0=F0cell(u0,u1)
    v=Fr(sample(u0,u1)+3e-6).limit_denominator(10**8)
    while v<f0 and not verify_cell(u0,u1,v): v+=Fr(1,10**5)
    F1.append(min(v,f0)); fh.write(str(F1[-1])+'\n'); fh.flush()
print('stage1 max F1',float(max(F1)),flush=True)
def F1max(ulo,uhi):
    i0=max(0,min(NC-1,math.floor(ulo*NC))); i1=max(0,min(NC-1,math.floor(uhi*NC)))
    return max(F1[i0:i1+1])
st=[(Fr(0),Fr(1),Fr(0),Fr(1,2),Fr(0),Fr(1),0)]; n=0
while st:
    t0,t1,d0,d1,r0,r1,dep=st.pop(); n+=1
    if d0>t1 or d0>=1-t0: continue
    rlo=max(r0,d0); rhi=min(r1,1-t0)
    if rlo>rhi: continue
    Ahi,klo,chi,d1e=params(t0,t1,d0,d1)
    f=F1max(d0/rhi if rhi>0 else Fr(0), min(Fr(1),d1e/rlo) if rlo>0 else Fr(1))
    if epscheck(Ahi,klo,chi,f*rhi*rhi,target): continue
    if dep>90: print('FAIL',[float(x) for x in (t0,t1,d0,d1,r0,r1)]); sys.exit(1)
    w=[t1-t0,d1-d0,r1-r0]; ax=w.index(max(w))
    if ax==0: m=(t0+t1)/2; st+=[(t0,m,d0,d1,r0,r1,dep+1),(m,t1,d0,d1,r0,r1,dep+1)]
    elif ax==1: m=(d0+d1)/2; st+=[(t0,t1,d0,m,r0,r1,dep+1),(t0,t1,m,d1,r0,r1,dep+1)]
    else: m=(r0+r1)/2; st+=[(t0,t1,d0,d1,r0,m,dep+1),(t0,t1,d0,d1,m,r1,dep+1)]
print('target',target,'NC',NC,'CERTIFIED boxes',n)
