# Round 21 (my own): Stage 2 for girth-6 Stage-1 survivors. It gives an exact-relaxation upper bound on ||E_bad||^2
# over all balance-feasible placements, valid for any c_p2, c_p3, e (modified branch counts).
#
# Branch count in v's frame: sum_x f_x(i) = 125 - loss_i, with 0 <= loss_i <= C3 + e. Hence
#   B_i - A_i = n4 + n3good(i) + ex_i + oth_i + loss_i - 125, so B_i - A_i lies in [t, t + Dtot] for some t, where
#   Dtot = floor((T+R)/3) + X24 + sum_{other x} (maxf_x - [k_x = 6]) + C3 + e.
#   A_i = #{V2 vertices with i in S}; B_i = sum_{Q containing i} b_Q (V4 indexed by the complement pair).
# E_bad = sum_Q c_Q E_Q + (k=4 non-0-1 residuals) + (other bad types), where c_Q = sum_{x in V2(Q)} f_a f_b + b_Q.
#   This is exact for every k = 2 vertex, since off(f f^T) = f_a f_b e_Q; that is the (2,4,4)/(2,3,3) tightening.
# ||sum c_Q E_Q||^2 = 2 sum c_Q^2 - 1/2 sum R_i^2 + S^2/5, with R_i = A^w_i + B_i and S = sum c.
# For fixed (placement, weights, t):  <= 2 * max sum c^2 [DP over L_Q <= b_Q <= cap_Q, sum b = n4]
#                                       - 1/2 * min sum R^2 [water-filling over the B windows] + S^2/5.
# No-C4 lower bound: b_Q >= max(ceil((e_Q - Dl4)/2), e_Q - Dl4 - C(a_Q,2), 0), where e_Q >= qmin*a_Q - dtot
#   (V2 edges to k >= 5 placed adversarially) and Dl4 = sum over V4 vertices of (q_y - 2)^+.
import itertools
from fractions import Fraction as F
from g6_stage1 import sqlo, sqhi, p0norm2, tstats, Neps, Xov
PAIRS=list(itertools.combinations(range(6),2))
INC=[[q for q in range(15) if i in PAIRS[q]] for i in range(6)]
def resid4(t,fmax):
    k,m,w,md=t
    if w==k: return F(0)
    fv=[f for f in itertools.product(range(1,fmax+1),repeat=4) if sum(f)==w]
    EQ=[F(1) if set(PAIRS[q])<=set(range(4)) else F(0) for q in range(15)]  # off(1_S), S = first 4 branches
    best=F(0)
    for f in fv:
        d=[F(f[i]*f[j]) if j<4 else F(0) for i,j in PAIRS]; d=[d[q]-EQ[q] for q in range(15)]
        R=[sum(d[q] for q in INC[a]) for a in range(6)]
        best=max(best,2*sum(x*x for x in d)-F(1,2)*sum(r*r for r in R)+sum(d)**2/5)
    return sqhi(best)
def k2weights(t,fmax):
    k,m,w,md=t
    return sorted({f[0]*f[1] for f in itertools.product(range(1,fmax+1),repeat=2) if sum(f)==w})
def parts(n,hi=None):
    hi=n if hi is None else hi
    if n==0: yield (); return
    for x in range(min(n,hi),0,-1):
        for r in parts(n-x,x): yield (x,)+r
def placements(part):
    # The largest part goes on pair 0 = (0,1) WLOG (S6 acts transitively on pairs); the rest are placed freely.
    from collections import Counter
    if not part: yield {}; return
    first=part[0]; rest=list(part[1:])
    vals=sorted(Counter(rest).items())
    def rec(i,used):
        if i==len(vals): yield {}; return
        v,c=vals[i]
        for comb in itertools.combinations([q for q in range(15) if q not in used],c):
            for r in rec(i+1,used|set(comb)):
                d=dict(r); d.update({q:v for q in comb}); yield d
    for r in rec(0,frozenset([0])):
        d=dict(r); d[0]=first; yield d
def maxsumsq(alpha,L,cap,n4):
    # DP: maximise sum (alpha_q + b_q)^2 subject to L <= b <= cap, sum b = n4.
    NEG=None; dp={0:0}
    for q in range(15):
        nd={}
        for s,v in dp.items():
            for b in range(L[q],cap[q]+1):
                if s+b>n4: break
                val=v+(alpha[q]+b)**2
                if nd.get(s+b) is None or val>nd[s+b]: nd[s+b]=val
        dp=nd
        if not dp: return None
    return dp.get(n4)
def minsumR2(Aw,lo,hi,total):
    if sum(lo)>total or sum(hi)<total: return None
    B=list(lo); rem=total-sum(lo)
    import heapq
    h=[(Aw[i]+B[i],i) for i in range(6) if B[i]<hi[i]]; heapq.heapify(h)
    while rem>0:
        if not h: return None
        _,i=heapq.heappop(h); B[i]+=1; rem-=1
        if B[i]<hi[i]: heapq.heappush(h,(Aw[i]+B[i],i))
    return sum((Aw[i]+B[i])**2 for i in range(6))
def stage2(p,x,lhs,fmax,Cmax):
    E=p['E']; cp2,cp3,e=p['cp2'],p['cp3'],p['e']; C3=cp2+2*cp3
    v2=[(1,4)]*p['n222']  # (weight options index, q) for V2 vertices; n222 have weight 1 and q = 4
    v2w=[[1]]*p['n222']; v2q=[4]*p['n222']; n4=0; X24=0; oth=0; Dl4=0; resid=F(0); other=F(0); R=0; Q3b=0
    for t,n in p['types']:
        k,m,w,md=t; mf=min(fmax,w-k+1)
        if k==2: v2w+= [k2weights(t,fmax)]*n; v2q+=[6-m]*n; X24+=n*(w-k)
        elif k==4: n4+=n; X24+=n*(w-k); Dl4+=n*max(0,(6-m)-2); resid+=n*resid4(t,fmax)
        elif k==3 and w==3: R+=n*(3-m)
        else:
            oth+=n*(mf-(1 if k==6 else 0)); other+=n*tstats(t,fmax)['enorm']
            if k==3: Q3b+=n*(6-m)
    oth+=0  # k = 1 types (n111 included below): f is on one branch, spread 1 each
    oth+=p['n111']
    T=E.get((3,4),0)+E.get((3,5),0)+E.get((3,6),0)+Q3b
    Dtot=(T+R)//3+X24+oth+C3+e
    n2=len(v2w); dtot=E.get((2,5),0)+E.get((2,6),0); qmin=min(v2q) if v2q else 4
    Ne=Neps(p,Cmax); sLB=sqlo(x['LB0'])
    # Weight multiset: enumerate one weight per non-unit V2 vertex; vertices are placed as unit counts, and weight
    # w > 1 is attached to one occupied pair (enumerated).
    special=[ws for ws in v2w if ws!=[1]]
    best=None
    for part in parts(n2):
        if len(part)>15: continue
        for pl in placements(part):
            a=[pl.get(q,0) for q in range(15)]; occ=[q for q in range(15) if a[q]]
            A=[sum(a[q] for q in INC[i]) for i in range(6)]
            L=[0]*15
            for q in occ:
                eQ=max(0,qmin*a[q]-dtot); L[q]=max(-(-(eQ-Dl4)//2), eQ-Dl4-a[q]*(a[q]-1)//2, 0)
            if sum(L)>n4: continue
            # Attach special weights to occupied pairs (each special vertex is one of the a_q units on its pair).
            for spots in itertools.product(occ,repeat=len(special)):
                if any(spots.count(q)>a[q] for q in occ): continue
                for wch in itertools.product(*special):
                    alpha=list(a)
                    for q,wv in zip(spots,wch): alpha[q]+=wv-1
                    Aw=[sum(alpha[q] for q in INC[i]) for i in range(6)]
                    S=sum(alpha)+n4
                    BL=[sum(L[q] for q in INC[i]) for i in range(6)]
                    for t in range(-max(A)-Dtot-1, n4+1):
                        lo=[max(BL[i],A[i]+t) for i in range(6)]; hi=[A[i]+t+Dtot for i in range(6)]
                        if any(l>h for l,h in zip(lo,hi)): continue
                        r2=minsumR2(Aw,lo,hi,2*n4)
                        if r2 is None: continue
                        cap=[min(hi[i],hi[j]) for (i,j) in PAIRS]
                        if any(L[q]>cap[q] for q in range(15)): continue
                        c2=maxsumsq(alpha,L,cap,n4)
                        if c2 is None: continue
                        Fb=2*c2-F(r2,2)+F(S*S,5)
                        if best is None or Fb>best: best=Fb
    if best is None: return 'infeas',None
    lo=sLB-sqhi(max(best,0))-resid-other-Ne
    rhs=lo*lo if lo>0 else F(0)
    mg=lhs-rhs
    return ('killed' if mg<0 else 'surv'),mg
if __name__=="__main__":
    import sys,pickle
    from g6_stage1 import run
    kp=int(sys.argv[1]); a2,a3={3:(20,40),4:(40,240)}[kp]
    fmax=2 if 3*kp<=9 else 3; Cmax=1 if 3*kp<=6 else 2
    P=pickle.load(open(f'/var/tmp/e934/r21_prof{kp}.pkl','rb'))
    r=run(kp,a2,a3,P); print("k",kp,"K6",r['K6'],"stage1 survivors",len(r['surv']),"worst kill",float(r['worst'])); sys.stdout.flush()
    from collections import Counter
    res=Counter(); worst=None; left=[]
    for p,x,mg in r['surv']:
        lhs=mg+(lambda lo:(lo*lo if lo>0 else 0))(sqlo(x['LB0'])-x['Ebad']-Neps(p,Cmax))
        st,m2=stage2(p,x,lhs,fmax,Cmax); res[st]+=1
        if st=='surv': left.append((p,m2))
        if st=='killed' and (worst is None or m2>worst): worst=m2
    print("stage2",dict(res),"worst stage2 kill",None if worst is None else float(worst))
    for p,m2 in sorted(left,key=lambda s:-s[1])[:20]:
        print("  left mg %.1f"%float(m2),(p['cp2'],p['cp3'],p['e'],p['lam2']),'Xov',Xov(p),p['n111'],p['n222'],p['n333'],p['types'])
    pickle.dump(left,open(f'/var/tmp/e934/r21_left{kp}.pkl','wb'))
