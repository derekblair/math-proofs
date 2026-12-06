# Rigorous two-step functional induction (exact rationals).
# F0(u)=min(b0, g_{b0}(u)) is a valid bound for all bipartite strong cliques (u=Delta/sigma),
#   by the proven b0=2991/10000 theorem + KMP one-step.
# Stage 1: step-function F1 on NC u-cells, F1[c] >= sup_{t in cell} min(F0, T[F0])(t).
# Stage 2: check sup T[F1] <= target over (t,d,r), cap eps <= F1(d/r) r^2, r in [d, 1-t].
import sys, math, heapq
from fractions import Fraction as Fr
b0=Fr(2991,10000); target=Fr(sys.argv[1]); NC=int(sys.argv[2]) if len(sys.argv)>2 else 256
TOL=Fr(1,10**5)
def Tbar(t0,t1):
    if t0<=Fr(1,2)<=t1: return Fr(1,4)
    return max(t0*(1-t0),t1*(1-t1))
def psibound(k,c,Ub):
    if Ub<=0: return Fr(0)
    psi=lambda E: E-k*E*E/(c+E)
    dpsi=lambda E: 1-k*(E*E+2*c*E)/((c+E)**2)
    if k>1:
        Es=float(c)*(math.sqrt(float(k)/float(k-1))-1); E0=min(Fr(Es).limit_denominator(10**9),Ub)
    else: E0=Ub
    E0=max(E0,Fr(0)); g=dpsi(E0)
    return psi(E0)+max(g*(0-E0),g*(Ub-E0))
def Gam_hi(d0,d1,s1):   # upper bound of Gamma(d,s)=d(s-d)+b0 d^2 (s-d)^2/(d^2+b0 (s-d)^2), s<=s1, d in[d0,d1]
    if s1-d0<=0: return Fr(0)
    X1=b0*(s1-d0)**2
    return d1*(s1-d0)+d1*d1*X1/(d1*d1+X1)
def box1(t0,t1,d0,d1):  # stage-1 upper bound of Phi with cap U(t,d)
    d1e=min(d1,t1,1-t0)
    k=max(Fr(1),t0/d1e) if d1e>0 else Fr(1); c=t1*t1
    s1=1-t0; Ub=min(b0*s1*s1,Gam_hi(d0,d1e,s1))
    return Tbar(t0,t1)+psibound(k,c,Ub)
def phi_pt(t,d,b):  # lower estimate at a point (float, only for stopping rule)
    s=1-t; U=min(b*s*s, d*(s-d)+b*d*d*(s-d)**2/(d*d+b*(s-d)**2))
    k=t/d; c=t*t
    Es=c*(math.sqrt(k/(k-1))-1) if k>1 else U; E=min(max(Es,0),U)
    return max(t*s, t*s+E-k*E*E/(c+E))
def cellmax1(t0,t1):
    # best-first B&B on (t,d) in [t0,t1]x[0,min(t1,1-t0)]
    dmax=min(t1,1-t0)
    if dmax<=0: return Tbar(t0,t1)
    heap=[(-box1(t0,t1,Fr(0),dmax),t0,t1,Fr(0),dmax)]; lb=0.0; n=0
    while True:
        ub,a0,a1,c0,c1=heapq.heappop(heap); ub=-ub; n+=1
        if float(ub)-lb<=float(TOL) or n>20000:
            return ub
        tm=float(a0+a1)/2; dm=min(float(c0+c1)/2,tm,1-tm)
        if dm>0: lb=max(lb,phi_pt(tm,dm,float(b0)))
        if (a1-a0)>=(c1-c0):
            m=(a0+a1)/2; parts=[(a0,m,c0,c1),(m,a1,c0,c1)]
        else:
            m=(c0+c1)/2; parts=[(a0,a1,c0,m),(a0,a1,m,c1)]
        for p in parts:
            if p[2]>p[1] or p[2]>=1-p[0]: continue
            heapq.heappush(heap,(-box1(*p),)+p)
        if not heap: return Fr(0)
def F0cellmax(u0,u1):   # rigorous upper bound of min(b0,g(u)) on [u0,u1]
    # g(u)=u(1-u)+b0 u^2(1-u)^2/(u^2+b0(1-u)^2)
    if u1<=0: return Fr(0)
    a=Tbar(u0,u1); X=b0*(1-u0)**2
    return min(b0, a+ u1*u1*X/(u1*u1+X) if u1>0 else a)
# ---- stage 1
cells=[(Fr(i,NC),Fr(i+1,NC)) for i in range(NC)]
F1=[]
for (u0,u1) in cells:
    v=min(cellmax1(u0,u1),F0cellmax(u0,u1)); F1.append(v)
print('stage1 done: max F1 cell',float(max(F1)),flush=True)
def F1range(ulo,uhi):
    i0=max(0,min(NC-1,int(math.floor(ulo*NC)))); i1=max(0,min(NC-1,int(math.floor(uhi*NC))))
    if uhi*NC==int(uhi*NC) and i1>0 and uhi*NC==i1: pass
    return max(F1[i0:i1+1])
# ---- stage 2 (check)
stats={'n':0,'w':Fr(-1)}
def check(t0,t1,d0,d1,r0,r1,dep):
    stats['n']+=1
    if d0>t1 or d0>=1-t0: return True
    rlo=max(r0,d0); rhi=min(r1,1-t0)
    if rlo>rhi: return True
    d1e=min(d1,t1,1-t0)
    if rlo==0: cap=Fr(1,4)*rhi*rhi if False else None
    if rlo>0: cap=F1range(d0/rhi if rhi>0 else Fr(0), min(Fr(1),d1e/rlo))*rhi*rhi
    else: cap=max(F1)*rhi*rhi
    k=max(Fr(1),t0/d1e) if d1e>0 else Fr(1)
    bnd=Tbar(t0,t1)+psibound(k,t1*t1,cap)
    if bnd<=target:
        stats['w']=max(stats['w'],bnd); return True
    if dep>60: print('FAIL',[float(x) for x in (t0,t1,d0,d1,r0,r1)],float(bnd)); return False
    w=[t1-t0,d1-d0,r1-r0]; ax=w.index(max(w))
    if ax==0: m=(t0+t1)/2; return check(t0,m,d0,d1,r0,r1,dep+1) and check(m,t1,d0,d1,r0,r1,dep+1)
    if ax==1: m=(d0+d1)/2; return check(t0,t1,d0,m,r0,r1,dep+1) and check(t0,t1,m,d1,r0,r1,dep+1)
    m=(r0+r1)/2; return check(t0,t1,d0,d1,r0,m,dep+1) and check(t0,t1,d0,d1,m,r1,dep+1)
sys.setrecursionlimit(100000)
ok=check(Fr(0),Fr(1),Fr(0),Fr(1,2),Fr(0),Fr(1),0)
print('target',target,'NC',NC,'CERTIFIED' if ok else 'NOT CERTIFIED','boxes',stats['n'],'max leaf',float(stats['w']))
