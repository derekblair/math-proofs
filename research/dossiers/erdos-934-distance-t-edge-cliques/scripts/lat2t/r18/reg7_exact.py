# Girth-7 regular (my own): exact maximisation of E_bad for the reg7_b survivors. The balance condition is
# spread(B_i - A_i + m5_i - n1_i - lam_i) <= D, where lam ranges over degree sequences of loopless
# multigraphs on 6 branches with e edges (lam_i <= e).
from reg7_try import profiles
from reg7_b import margin as mb
from reg8_exact import GM, PAIRS, compositions, placements, L, parts, minL
from fractions import Fraction as F
import itertools, sys
def latseqs(e):
    out=set()
    for edges in itertools.combinations_with_replacement(PAIRS,e):
        d=[0]*6
        for a,b in edges: d[a]+=1; d[b]+=1
        out.add(tuple(d))
    return sorted(out)
def maxF(p):
    n1,n2,n4,n5,e25,D,e=p['n1'],p['n2'],p['n4'],p['n5'],p['e25'],p['T']//3,p['e']
    shifts=set()
    for m in compositions(n5,6):
        for o in compositions(n1,6):
            for l in latseqs(e):
                shifts.add(tuple(m[i]-o[i]-l[i] for i in range(6)))
    shifts=list(shifts)
    best=None
    for part in parts(n2):
        if len(part)>15 or minL(part,e25)>n4: continue
        for pl in placements(part):
            qs=sorted(pl)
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
                    if not any(max(base[i]+sh[i] for i in range(6))-min(base[i]+sh[i] for i in range(6))<=D for sh in shifts): continue
                    c=[a[q]+b[q] for q in range(15)]
                    Fv=sum(c[q]*GM[q][r]*c[r] for q in range(15) for r in range(15) if c[q] and c[r])
                    if best is None or Fv>best: best=Fv
    return best
def margin_exact(p,lam,MP,MQ,Fb):
    S=p['n2']+p['n4']
    return mb(p,lam,MP,MQ)-(1+lam)*F(6*S*S,5)+(1+lam)*Fb
if __name__=="__main__":
    lams=[F(1),F(5,4),F(3,2),F(8,5),F(2),F(5,2),F(3)]
    for k in (2,3,4):
        P=profiles(k); MP=max(p['n4']+2*p['n5']+3*p['n6'] for p in P); MQ=max(2*p['n1']+p['n2'] for p in P)
        cand=[p for p in P if any(mb(p,l,MP,MQ)>=0 for l in lams)]
        Fb={id(p):maxF(p) for p in cand}
        res=[]
        for lam in lams:
            surv=[p for p in P if mb(p,lam,MP,MQ)>=0 and Fb[id(p)] is not None and margin_exact(p,lam,MP,MQ,Fb[id(p)])>=0]
            res.append((len(surv),lam,surv))
        res.sort(key=lambda r:r[0])
        n,lam,surv=res[0]
        print("k",k,"profiles",len(P),"cand",len(cand),"infeasible",sum(1 for p in cand if Fb[id(p)] is None),"best lam",lam,"survivors",n); sys.stdout.flush()
        for p in surv[:8]: print("   ",p,float(margin_exact(p,lam,MP,MQ,Fb[id(p)])))
