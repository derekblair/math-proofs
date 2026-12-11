# Round 21 (my own code, from my own derivation in notes/G6_ROUND21.md): per-vertex Minkowski test (Stage 1) for
# 6-regular H = G of girth 6. It shares no code with neon28's verify_r10.py.
# For a root v with profile p:
#   lhs(p) = U(p) + 4*K6*c6(p) + 4*a2*cp2 + 3*a3*cp3 - a2*Xov - (a3 - 2a2)*X3min
#   rhs(p) = (sqrt(LB0) - Ebad - Neps)_+^2
# A profile is killed iff lhs < rhs. If every profile is killed, the summed inequality is contradicted.
from fractions import Fraction as F
from math import isqrt
import itertools
from g6_enum import profiles
SC=10**6
def sqlo(x):
    x=F(x); return F(0) if x<=0 else F(isqrt(x.numerator*SC*SC//x.denominator),SC)
def sqhi(x):
    x=F(x)
    if x<=0: return F(0)
    return F(isqrt(-(-x.numerator*SC*SC//x.denominator))+1,SC)
PAIRS=list(itertools.combinations(range(6),2))
def p0norm2(f):
    # ||P0 off(f f^T)||^2 in the 2*sum_{i<j} convention, using ||P0 D||^2 = 2 sum d^2 - 1/2 sum R^2 + S^2/5 (r17/p0_check.py).
    d=[F(f[i]*f[j]) for i,j in PAIRS]; R=[sum(d[t] for t,(i,j) in enumerate(PAIRS) if a in (i,j)) for a in range(6)]
    return 2*sum(x*x for x in d)-F(1,2)*sum(r*r for r in R)+sum(d)**2/5
_C={}
def tstats(t,fmax):
    if (t,fmax) in _C: return _C[(t,fmax)]
    k,m,w,md=t
    sup=range(k)
    fv=[f for f in itertools.product(range(1,fmax+1),repeat=k) if sum(f)==w]
    assert fv, t
    if md==0: ds=[(0,)*k]
    elif md==1: ds=[tuple(1 if i in pr else 0 for i in sup) for pr in itertools.combinations(sup,2)]
    elif md==2: ds=[tuple((i in p1)+(i in p2) for i in sup) for p1 in itertools.combinations(sup,2) for p2 in itertools.combinations(sup,2)]
    else: ds=[tuple(2 if i in tr else 0 for i in sup) for tr in itertools.combinations(sup,3)]
    S=dict(maxP=0,sumP=0,maxQ=0,sumQ=0,sumPQ=0,sp=0,maxg=0)
    for f in fv:
        for d in ds:
            if any(f[i]+d[i]>w for i in sup): continue
            P=[0]*6;Q=[0]*6;gf=[0]*6
            for i in sup:
                val=w-f[i]-d[i]-2
                if val>=0: P[i]=f[i]*val
                else: Q[i]=-f[i]*val
                gf[i]=P[i]+Q[i]-f[i]
            S['maxP']=max(S['maxP'],max(P)); S['sumP']=max(S['sumP'],sum(P))
            S['maxQ']=max(S['maxQ'],max(Q)); S['sumQ']=max(S['sumQ'],sum(Q))
            S['sumPQ']=max(S['sumPQ'],sum(P)+sum(Q)); S['sp']=max(S['sp'],max(gf)-min(gf))
            S['maxg']=max(S['maxg'],max(P[i]+Q[i] for i in range(6)))
    S['enorm']=F(0) if w==k else sqhi(max(p0norm2(f+(0,)*(6-k)) for f in fv))
    _C[(t,fmax)]=S; return S
def forests(e):
    # All edge sets of e edges on vertices 0..2e-1 that form a forest (lateral graphs have girth >= 6, so e <= 3 is a forest).
    V=range(2*e); E=list(itertools.combinations(V,2))
    for es in itertools.combinations(E,e):
        par=list(V)
        def fd(x):
            while par[x]!=x: x=par[x]
            return x
        ok=True
        for a,b in es:
            ra,rb=fd(a),fd(b)
            if ra==rb: ok=False;break
            par[ra]=rb
        if ok: yield es
_P1={}
def Pi1(cp2,e,lam2):
    if e<=1: return 0
    if cp2==0: return e*(e-1)
    key=(e,lam2)
    if key in _P1: return _P1[key]
    best=None
    for es in forests(e):
        deg=[0]*(2*e); adj=[[] for _ in range(2*e)]
        for a,b in es: deg[a]+=1;deg[b]+=1;adj[a].append(b);adj[b].append(a)
        for zs in range(2*e):
            if deg[zs]!=lam2: continue
            p=lambda x:2 if x==zs else 1
            val=sum(p(b)*p(z) for t in range(2*e) for b in adj[t] for z in adj[t] if b!=z)
            best=val if best is None else max(best,val)
    _P1[key]=best if best is not None else 0
    return _P1[key]
def Neps(p,Cmax):
    cp2,cp3,e,lam2=p['cp2'],p['cp3'],p['e'],p['lam2']; C3=cp2+2*cp3
    n1=F(Pi1(cp2,e,lam2)) if cp3==0 else F(0)
    n2=F(4*lam2)+(e-lam2)*sqhi(8) if cp2==1 else e*sqhi(8)
    n3=(sqhi(2)*abs(2-lam2) if cp2==1 else (4*sqhi(2) if cp2==2 else (sqhi(6) if cp3 else F(0))))
    X=Xov(p); q,r=divmod(X,Cmax)
    n4=F(0) if X==0 else (C3+e+lam2)*sqhi(q*Cmax*Cmax+r*r)
    return n1+n2+n3+n4
def Xov(p): return sum((t[2]-t[0])*n for t,n in p['types'])
def X3min(p): return sum(max(0,t[2]-2*t[0])*n for t,n in p['types'])
def evalp(p,fmax):
    cp2,cp3,e,lam2=p['cp2'],p['cp3'],p['e'],p['lam2']; C3=cp2+2*cp3; E=p['E']
    Pm=Ps=0; Qm=2*p['n111']+p['n222']; Qs=2*p['n111']+2*p['n222']; PQ=Qs
    spread_bad=p['n111']; N=p['n333']; R=0; Q3b=0; c01=p['n222']; eoth=F(0)
    for t,n in p['types']:
        k,m,w,md=t; S=tstats(t,fmax)
        Pm+=n*S['maxP']; Ps+=n*S['sumP']; Qm+=n*S['maxQ']; Qs+=n*S['sumQ']; PQ+=n*S['sumPQ']
        if k==3 and w==3: N+=n; R+=n*(3-m); spread_bad+=n*S['maxg']
        else:
            spread_bad+=n*S['sp']
            if k==3: Q3b+=n*(6-m)
            if w==k and k in (2,4): c01+=n
            else: eoth+=n*S['enorm']
    T=E.get((3,4),0)+E.get((3,5),0)+E.get((3,6),0)+Q3b
    LB0=8*(F(15*N,2)-F(N*N,40)-F(13*T,2))
    raw=F(Pm*Ps+Qm*Qs)
    spread=(T+R)//3+C3+e+spread_bad
    pop=6*(F(PQ,6)**2+F(spread*spread,4))
    return dict(U=min(raw,pop),LB0=LB0,Ebad=sqhi(F(6*c01*c01,5))+eoth,Pmax=Pm,c6=cp2+3*cp3,T=T)
def K6of(P,ev,kp,Cmax):
    Pc6=max(x['Pmax'] for p,x in zip(P,ev) if x['c6']>=1)
    worst=0
    for p in P:
        cp2,cp3,e=p['cp2'],p['cp3'],p['e']
        if cp2+cp3==0: continue
        C3=cp2+2*cp3; X=Xov(p)
        worst=max(worst,C3+(2*cp2+4*cp3+2*e)+(2*e+2*cp2+cp3+(e+cp2+cp3)*min(X,Cmax)))
    return 50-kp+Pc6+2*Cmax+worst,Pc6
def run(kp,a2,a3,P=None):
    delta=3*kp; fmax=2 if delta<=9 else 3; Cmax=1 if delta<=6 else 2
    P=P or profiles(kp); ev=[evalp(p,fmax) for p in P]
    K6,Pc6=K6of(P,ev,kp,Cmax)
    surv=[]; worst=None
    for p,x in zip(P,ev):
        lo=sqlo(x['LB0'])-x['Ebad']-Neps(p,Cmax); rhs=lo*lo if lo>0 else F(0)
        lhs=x['U']+4*K6*x['c6']+4*a2*p['cp2']+3*a3*p['cp3']-a2*Xov(p)-(a3-2*a2)*X3min(p)
        mg=lhs-rhs
        if mg>=0: surv.append((p,x,mg))
        elif worst is None or mg>worst: worst=mg
    return dict(n=len(P),K6=K6,Pc6=Pc6,surv=surv,worst=worst)
if __name__=="__main__":
    import sys,pickle
    for kp,a2,a3 in [(2,0,0),(3,20,40)]:
        try: P=pickle.load(open(f'/var/tmp/e934/r21_prof{kp}.pkl','rb'))
        except Exception: P=None
        r=run(kp,a2,a3,P)
        print("k",kp,"profiles",r['n'],"K6",r['K6'],"Pmax_c6",r['Pc6'],"stage1 survivors",len(r['surv']),"worst kill",float(r['worst']))
        for p,x,mg in sorted(r['surv'],key=lambda s:-s[2]):
            print("   surv mg %.2f"%float(mg),(p['cp2'],p['cp3'],p['e'],p['lam2']),'Xov',Xov(p),'n111/222/333',p['n111'],p['n222'],p['n333'],p['types'],'T',x['T'])
