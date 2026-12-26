# Checker A for the NEW-1 recursion (outward-rounded IEEE floats).
# Valid bound for a bipartite strong clique (σ=1, t=Δ/σ, d=Δ(F)/σ, ε=|E(F)|/σ², k=t/d, A=t(1-t)):
#   |E(H)| ≤ min( A + ε − kε²/(t²+ε),  w+ ),  w+ = ((A+ε)+sqrt((A+ε)²−4kε²))/2,  infeasible if disc<0;
#   ε ≤ sup_{d<r≤1−t} F(d/r) r²  for any valid F.
# Stage 1: F0=min(b0,g_{b0}) (valid, b0=2982/10000 proven), F1=min(F0,T[F0]) step function on NC cells.
# Stage 2: check sup T[F1] ≤ target.
import sys, math
dn=lambda x: math.nextafter(x,-math.inf); up=lambda x: math.nextafter(x,math.inf)
num,den=map(int,sys.argv[1].split('/')); TARGET=dn(num/den)
NC=int(sys.argv[2]) if len(sys.argv)>2 else 1024
B0hi=up(2982/10000); B0lo=dn(2982/10000)
def Tbar(t0,t1):
    if t0<=0.5<=t1: return 0.25
    return max(up(t0*up(1-t0)),up(t1*up(1-t1)))
def psi_hi(k,c,e):  # upper bound of e - k e^2/(c+e) at point e (k,c are the dominating params)
    return up(e - dn(dn(k*dn(e*e))/up(c+e)))
def psimax_iv(k,c,e0,e1):
    if k<=1.0: return psi_hi(k,c,e1)          # increasing
    q_lo=dn(math.sqrt(dn(k/up(k-1)))); q_hi=up(math.sqrt(up(k/dn(k-1))))
    Es_lo=max(0.0,dn(c*dn(q_lo-1))); Es_hi=up(c*up(q_hi-1))
    if e1<=Es_lo: return psi_hi(k,c,e1)
    if e0>=Es_hi:
        return psi_hi(k,c,e0)
    glob=up(up(c*up(up(math.sqrt(up(k)))-dn(math.sqrt(dn(k-1))))**2)*(1+4e-16))
    return glob
def boundE(Ahi,klo,chi,e0,e1):
    # upper bound of min(b1,w+) over eps in [e0,e1]; returns -inf if infeasible on the whole interval
    disc_hi=up(up(up(Ahi+e1)**2*(1+4e-16)) - dn(4*klo*dn(e0*e0)))
    if disc_hi<0: return -math.inf
    w=up(up(up(Ahi+e1)+up(math.sqrt(disc_hi)))/2)
    b1=up(Ahi+psimax_iv(klo,chi,e0,e1))
    return min(w,b1)
def epscheck(Ahi,klo,chi,cap,v,depth_lim=40):
    # True iff we can show max over eps in [0,cap] <= v ; returns (ok, worst bound at forced leaves)
    st=[(0.0,cap,0)]; worst=-math.inf
    while st:
        e0,e1,dep=st.pop()
        b=boundE(Ahi,klo,chi,e0,e1)
        if b<=v: continue
        if dep>=depth_lim: return False
        m=(e0+e1)/2; st+=[(e0,m,dep+1),(m,e1,dep+1)]
    return True
def boxparams(t0,t1,d0,d1):
    d1e=min(d1,t1,1-t0)
    klo=max(1.0,dn(t0/d1e)) if d1e>0 else 1.0
    return Tbar(t0,t1),klo,up(t1*t1),d1e
def gam_hi2(d0,d1,s1,Bhi,Blo):
    sdh=up(s1-d0)
    if sdh<=0: return 0.0
    sd=max(0.0,dn(s1-d1))
    Xh=up(Bhi*up(sdh*sdh)); Xl=dn(Blo*dn(sd*sd)); dd=up(d1*d1)
    denlo=dn(dn(d0*d0)+Xl)
    t2=min(dd,Xh) if denlo<=0 else min(dd,Xh,up(up(dd*Xh)/denlo))
    return up(up(d1*sdh)+t2)
def F0cell(u0,u1):
    X=up(B0hi*up(up(1-u0)**2*(1+4e-16))); dd=up(u1*u1)
    return min(B0hi, up(Tbar(u0,u1)+min(dd,X)))
def sample(t0,t1,capf):
    best=0.0
    for i in range(7):
        t=t0+(t1-t0)*i/6; s=1-t
        for j in range(1,50):
            d=min(t,s)*j/50
            if d<=0: continue
            C=capf(t,d); A=t*s; k=t/d
            for l in range(0,41):
                E=C*l/40
                if E==0: best=max(best,A); continue
                disc=(A+E)**2-4*k*E*E
                if disc<0: continue
                best=max(best,min(A+E-k*E*E/(t*t+E),(A+E+math.sqrt(disc))/2))
    return best
def verify_cell(t0,t1,v):
    st=[(t0,t1,0.0,min(t1,1-t0),0)]
    while st:
        a0,a1,c0,c1,dep=st.pop()
        if c0>a1 or c0>=1-a0: continue
        Ahi,klo,chi,d1e=boxparams(a0,a1,c0,c1)
        s1=up(1-a0)
        cap=min(up(B0hi*up(s1*s1)), gam_hi2(c0,d1e,s1,B0hi,B0lo))
        if epscheck(Ahi,klo,chi,cap,v,24): continue
        if dep>=30: return False
        if dep%2==0: m=(a0+a1)/2; st+=[(a0,m,c0,c1,dep+1),(m,a1,c0,c1,dep+1)]
        else: m=(c0+c1)/2; st+=[(a0,a1,c0,m,dep+1),(a0,a1,m,c1,dep+1)]
    return True
cap0=lambda t,d: min(0.2982*(1-t)**2, d*(1-t-d)+0.2982*d*d*(1-t-d)**2/(d*d+0.2982*(1-t-d)**2))
import json, os
ck='iter3_F1_NC%d.ckpt'%NC          # checkpoint: one verified cell value per line (repr float)
F1=[float(x) for x in open(ck).read().split()] if os.path.exists(ck) else []
fh=open(ck,'a')
for i in range(len(F1),NC):
    u0=i/NC; u1=(i+1)/NC; f0=F0cell(u0,u1)
    v=up(sample(u0,u1,cap0)+3e-5)
    while v<f0 and not verify_cell(u0,u1,v): v=up(v+3e-5)
    F1.append(min(v,f0)); fh.write(repr(F1[-1])+'\n'); fh.flush()
print('stage1 max F1',max(F1),flush=True)
def F1max(ulo,uhi):
    i0=max(0,min(NC-1,int(math.floor(dn(ulo)*NC)))); i1=max(0,min(NC-1,int(math.floor(up(uhi)*NC))))
    return max(F1[i0:i1+1])
st=[(0.0,1.0,0.0,0.5,0.0,1.0,0)]; n=0
while st:
    t0,t1,d0,d1,r0,r1,dep=st.pop(); n+=1
    if d0>t1 or d0>=1-t0: continue
    rlo=max(r0,d0); rhi=min(r1,1-t0)
    if rlo>rhi: continue
    Ahi,klo,chi,d1e=boxparams(t0,t1,d0,d1)
    f=F1max(dn(d0/rhi) if rhi>0 else 0.0, min(1.0,up(d1e/rlo)) if rlo>0 else 1.0)
    cap=up(f*up(rhi*rhi))
    if epscheck(Ahi,klo,chi,cap,TARGET,24): continue
    if dep>90: print('FAIL',t0,t1,d0,d1,r0,r1); sys.exit(1)
    ax=dep%3
    if ax==0: m=(t0+t1)/2; st+=[(t0,m,d0,d1,r0,r1,dep+1),(m,t1,d0,d1,r0,r1,dep+1)]
    elif ax==1: m=(d0+d1)/2; st+=[(t0,t1,d0,m,r0,r1,dep+1),(t0,t1,m,d1,r0,r1,dep+1)]
    else: m=(r0+r1)/2; st+=[(t0,t1,d0,d1,r0,m,dep+1),(t0,t1,d0,d1,m,r1,dep+1)]
print('target',sys.argv[1],'NC',NC,'CERTIFIED boxes',n)
