# My own exact per-profile maximisation of ||E_bad||^2 for the crude survivors (6-regular, girth >= 8),
# subject to sum a = n2, sum b = n4, the Mantel bound b_Q >= L(a_Q, d_Q), and the balance condition
# spread_i(B_i - A_i + m_i) <= D = floor(T/3)  (with n1 = 0 in every survivor; asserted below).
from reg8_refine import *
from explore import L, parts, minL
import itertools
PAIRS=list(itertools.combinations(range(6),2))
def G(Q,R):
    s=len(set(Q)&set(R))
    return F(6,5) if s==2 else (F(-3,10) if s==1 else F(1,5))
GM=[[G(Q,R) for R in PAIRS] for Q in PAIRS]
def compositions(total,slots):
    if slots==1: yield (total,); return
    for x in range(total+1):
        for r in compositions(total-x,slots-1): yield (x,)+r
def placements(part):
    # Assign the part values to distinct pairs; equal values are taken as combinations so no placement repeats.
    from collections import Counter
    vals=sorted(Counter(part).items())
    def rec(i,used):
        if i==len(vals): yield {}; return
        v,c=vals[i]
        free=[q for q in range(15) if q not in used]
        for comb in itertools.combinations(free,c):
            for rest in rec(i+1,used|set(comb)):
                d=dict(rest); d.update({q:v for q in comb}); yield d
    yield from rec(0,frozenset())
def maxF(p):
    assert p['n1']==0
    n2,n4,n5,e25,D=p['n2'],p['n4'],p['n5'],p['e25'],p['T']//3
    best=None
    mvecs=list(compositions(n5,6))
    for part in parts(n2):
        if len(part)>15 or minL(part,e25)>n4: continue
        for pl in placements(part):
            qs=sorted(pl)
            # Distribute the e25 V_2-V_5 edges over the occupied pairs, with d <= 4a.
            for dv in (compositions(e25,len(qs)) if qs else [()]):
                if any(dv[t]>4*pl[q] for t,q in enumerate(qs)): continue
                Lb=[0]*15
                for t,q in enumerate(qs): Lb[q]=L(pl[q],dv[t])
                slack=n4-sum(Lb)
                if slack<0: continue
                a=[pl.get(q,0) for q in range(15)]
                A=[sum(a[q] for q in range(15) if i in PAIRS[q]) for i in range(6)]
                for s in compositions(slack,15):
                    b=[Lb[q]+s[q] for q in range(15)]
                    B=[sum(b[q] for q in range(15) if i in PAIRS[q]) for i in range(6)]
                    base=[B[i]-A[i] for i in range(6)]
                    okb=False
                    for m in mvecs:
                        z=[base[i]+m[i] for i in range(6)]
                        if max(z)-min(z)<=D: okb=True; break
                    if not okb: continue
                    c=[a[q]+b[q] for q in range(15)]
                    Fv=sum(c[q]*GM[q][r]*c[r] for q in range(15) for r in range(15) if c[q] and c[r])
                    if best is None or Fv>best: best=Fv
    return best
def margin_exact(p,lam,Fb):
    n1,n2,n3,n4,n5,n6,T=[p[x] for x in ('n1','n2','n3','n4','n5','n6','T')]
    D=T//3
    Pmax=n4+2*n5+3*n6; Psum=4*n4+10*n5+18*n6; Qmax=2*n1+n2; Qsum=2*n1+2*n2
    raw=F(4,5)*Pmax*Psum if Qsum==0 else F(Pmax*Psum+Qmax*Qsum)
    xb=F(Psum+Qsum,6); pop=6*(xb*xb+F((D+n1+n5)**2,4))
    rhs=8*(F(15*n3,2)-F(n3*n3,40)-F(13*T,2))
    return (1+1/lam)*min(raw,pop)+(1+lam)*Fb-rhs
if __name__=="__main__":
    import sys,time
    lams={3:F(3,2),4:F(8,5)}
    for k in (3,4):
        infeas=killed=surv=0; worst=None
        for p in profiles(k):
            if margin(p,lams[k])<0: continue
            Fb=maxF(p)
            if Fb is None: infeas+=1; continue
            mg=margin_exact(p,lams[k],Fb)
            worst=mg if worst is None or mg>worst else worst
            if mg<0: killed+=1
            else: surv+=1; print("SURVIVOR",k,p,float(mg),float(Fb))
        print("k",k,"refine-survivors handled: infeasible",infeas,"killed",killed,"survive",surv,"worst",None if worst is None else float(worst)); sys.stdout.flush()
