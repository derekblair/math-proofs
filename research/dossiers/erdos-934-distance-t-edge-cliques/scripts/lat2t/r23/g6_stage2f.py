# Round 22 (my own): Stage 2 with Sum c^2 and Sum R^2 coupled by branch-and-bound over the per-branch degree vector B.
# Same relaxation as r21/g6_stage2.py (placements, weights, no-C4 lower bounds L_Q, window B_i - A_i in [t, t + Dtot]),
# but for each (placement, weights, t) we search B_0..B_5 coordinate by coordinate. At a node with B_0..B_{j-1} fixed:
#   UB = 2 * DP_max sum (alpha+b)^2 [L <= b_Q <= min(cap_i, cap_j), where cap = B_i if fixed, else hi_i; sum b = n4]
#        - 1/2 * (sum_{fixed} (Aw_i + B_i)^2 + water-filling minimum over the free coordinates) + S^2/5.
# A node is pruned when UB < theta^2, where theta = sqrt_lo(LB0) - resid - other - Neps - sqrt_hi(lhs) is the smallest
# ||sum c E_Q|| that would let the profile survive. A profile survives only if some leaf has UB >= theta^2.
# V2 excess (f - 1 on the pair's two branches) is placed exactly with each non-0-1 V2 vertex's ordered f-vector,
# so it is not part of Dtot. Every bound is an upper bound on the true max, so "killed" is rigorous.
import sys, itertools
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r22')
from fractions import Fraction as F
from g6_stage1 import sqlo, sqhi, tstats, Neps
from exactdeg import exists
from balance23 import partial_ok, bal_params, Mrange, leaf_ok, windows, contrast_ranges as cr23, contrasts_ok
from g6_stage2 import resid4, k2weights, parts, placements, maxsumsq, minsumR2, PAIRS, INC
def minch(nv,e):
    if nv<=0: return 0 if e==0 else 10**9
    q,r=divmod(e,nv); return r*(q+1)*q//2+(nv-r)*q*(q-1)//2
def kst_L(a,e,Dl4):
    # Smallest b such that a C4-free bipartite graph (V2(Q) of size a, V4(Q) of size b) can carry e edges:
    #   minch(b, e) <= C(a,2)   (two V2 vertices share at most one V4 neighbour),
    #   minch(a, e) <= C(b,2)   (and vice versa),
    #   e <= a*b and e <= 2b + Dl4 (V4 degrees into V2(Q) are at most q_y, sum of (q_y - 2)^+ <= Dl4).
    # minch is increasing in e, so using a lower bound for e keeps this valid.
    if e<=0: return 0
    b=0
    while True:
        if minch(b,e)<=a*(a-1)//2 and minch(a,e)<=b*(b-1)//2 and e<=a*b and e<=2*b+Dl4: return b
        b+=1
def Ltuples(avals,Vtot,Dl4):
    # Joint V budget: e_Q >= 4 a_Q - v_Q with sum_Q v_Q <= Vtot, where Vtot = e25 + e26 + sum over V2 of (4 - q_x).
    # (Each V2 vertex x on Q has q_x = 6 - m_x <= 4 edges into N4; those not going to V4(Q) go to k = 5,6 vertices.)
    # Returns the Pareto-minimal vectors (kst_L(a_Q, 4 a_Q - v_Q))_Q.
    res=set()
    def go(i,rem,cur):
        if i==len(avals): res.add(tuple(cur)); return
        a=avals[i]; prev=None
        for vq in range(0,min(rem,4*a)+1):
            l=kst_L(a,4*a-vq,Dl4)
            if l==prev: continue
            prev=l; go(i+1,rem-vq,cur+[l])
    go(0,Vtot,[])
    out=[]
    for t in sorted(res,key=sum):
        if not any(all(x<=y for x,y in zip(o,t)) for o in out): out.append(t)
    return out
def tau1(a,eQ,b,Dl4):
    mQ=min(max(0,eQ-b-Dl4),a*(a-1)//2)
    return max(0,-(-(mQ*(4*mQ-a*a))//(3*a))) if mQ>0 else 0
def joint_tau(avals,bvals,Vtot,Dl4):
    # Minimum of sum_Q tau_Q over joint budgets: v_Q >= 0 with sum v_Q <= Vtot, e_Q = 4a_Q - v_Q, consistent with
    # b_Q >= kst_L(a_Q, e_Q). tau is nondecreasing in e_Q, so min over v is a valid lower bound on the true charge.
    # Returns None if no budget split is consistent with b (then the leaf is infeasible).
    INF=10**9; dp=[0]+[INF]*Vtot   # dp[used] = min tau so far
    for a,b in zip(avals,bvals):
        nd=[INF]*(Vtot+1)
        for u in range(Vtot+1):
            if dp[u]>=INF: continue
            for vq in range(0,min(Vtot-u,4*a)+1):
                e=4*a-vq
                if kst_L(a,e,Dl4)>b: continue
                t=dp[u]+tau1(a,e,b,Dl4)
                if t<nd[u+vq]: nd[u+vq]=t
        dp=nd
    m=min(dp); return None if m>=INF else m
def setup(p,fmax):
    E=p['E']; cp2,cp3,e=p['cp2'],p['cp3'],p['e']; C3=cp2+2*cp3
    v2w=[[(1,1)]]*p['n222']; v2q=[4]*p['n222']; n4=0; X24=0; oth=p['n111']; Dl4=0; resid=F(0); other=F(0); R=0; Q3b=0
    for t,n in p['types']:
        k,m,w,md=t; mf=min(fmax,w-k+1)
        if k==2: v2w+=[sorted({(fa,w-fa) for fa in range(1,fmax+1) if 1<=w-fa<=fmax})]*n; v2q+=[6-m]*n
        elif k==4: n4+=n; X24+=n*(w-k); Dl4+=n*max(0,(6-m)-2); resid+=n*resid4(t,fmax)
        elif k==3 and w==3: R+=n*(3-m)
        else:
            oth+=n*(mf-(1 if k==6 else 0)); other+=n*tstats(t,fmax)['enorm']
            if k==3: Q3b+=n*(6-m)
    T=E.get((3,4),0)+E.get((3,5),0)+E.get((3,6),0)+Q3b
    return dict(n4=n4,v2w=v2w,v2q=v2q,Dtot=(T+R)//3+X24+oth+C3+e,Dl4=Dl4,resid=resid,other=other,
                dtot=E.get((2,5),0)+E.get((2,6),0),Vtot=E.get((2,5),0)+E.get((2,6),0)+sum(4-q for q in v2q))
LAST=[]
def stage2f(p,x,lhs,fmax,Cmax,node_cap=200000,beta=0):
    s=setup(p,fmax); n4=s['n4']; Dtot=s['Dtot']; v2w=s['v2w']; n2=len(v2w)
    qmin=min(s['v2q']) if s['v2q'] else 4
    theta=sqlo(x['LB0'])-s['resid']-s['other']-Neps(p,Cmax)-sqhi(max(lhs,0))
    if lhs<0: return 'killed-s1',None
    if theta<=0: return 'surv',('theta<=0',)
    th2=theta*theta
    special=[ws for ws in v2w if ws!=[(1,1)]]
    p['_Cmax']=Cmax; BP=bal_params(p,fmax,Cmax); CR=cr23(p,BP)
    nodes=[0]
    for part in parts(n2):
        if len(part)>15: continue
        for pl in placements(part):
            a=[pl.get(q,0) for q in range(15)]; occ=[q for q in range(15) if a[q]]
            A=[sum(a[q] for q in INC[i]) for i in range(6)]
            for Lt in Ltuples([a[q] for q in occ],s['Vtot'],s['Dl4']):
             L=[0]*15
             for q,l in zip(occ,Lt): L[q]=l
             if sum(L)>n4: continue
             BL=[sum(L[q] for q in INC[i]) for i in range(6)]
             for spots in itertools.product(occ,repeat=len(special)):
                 if any(spots.count(q)>a[q] for q in occ): continue
                 for wch in itertools.product(*special):
                     alpha=list(a); ex2=[0]*6
                     for q,(fa,fb) in zip(spots,wch):
                         alpha[q]+=fa*fb-1; i0,j0=PAIRS[q]; ex2[i0]+=fa-1; ex2[j0]+=fb-1
                     Aw=[sum(alpha[q] for q in INC[i]) for i in range(6)]; S=sum(alpha)+n4
                     for t in Mrange(BP):
                         wl,wh=windows(A,BP,t)
                         lo=[max(BL[i],wl[i],0) for i in range(6)]; hi=[min(wh[i],n4) for i in range(6)]
                         if any(l>h for l,h in zip(lo,hi)) or sum(lo)>2*n4 or sum(hi)<2*n4: continue
                         def ub(fixed):
                             cap=[fixed[i] if i<len(fixed) else hi[i] for i in range(6)]
                             capQ=[min(cap[i],cap[j]) for i,j in PAIRS]
                             if any(L[q]>capQ[q] for q in range(15)): return None
                             c2=maxsumsq(alpha,L,capQ,n4)
                             if c2 is None: return None
                             j=len(fixed); rem=2*n4-sum(fixed)
                             fr=sum((Aw[i]+fixed[i])**2 for i in range(j))
                             if j<6:
                                 Aw2=Aw[j:]+[0]*j; lo2=lo[j:]+[0]*j; hi2=hi[j:]+[0]*j
                                 r=minsumR2(Aw2,lo2,hi2,rem)
                                 if r is None: return None
                                 r-=sum(Aw2[i]**2 for i in range(6-j,6))  # padding terms are 0, nothing to remove
                                 fr+=r
                             elif rem!=0: return None
                             return 2*c2-F(fr,2)+F(S*S,5)
                         def rec(fixed):
                             nodes[0]+=1
                             if nodes[0]>node_cap: raise TimeoutError
                             if fixed and not partial_ok([fixed[i]-A[i] for i in range(len(fixed))],BP,t): return False
                             u=ub(fixed)
                             if u is None or u<th2: return False
                             if len(fixed)==6:
                                 z=[fixed[i]-A[i] for i in range(6)]
                                 if not contrasts_ok(z,CR) or not leaf_ok(z,BP,[t]): return False
                                 fr6=sum((Aw[i]+fixed[i])**2 for i in range(6))
                                 need=(th2+F(fr6,2)-F(S*S,5))/2
                                 if not beta:
                                     r_=exists(alpha,L,fixed,need)
                                     if r_: LAST[:]=[list(fixed),A,list(a),list(L),list(exists.bs)]
                                     return r_
                                 # With beta: at each full b, charge -beta * tau(b) (Moon-Moser, per pair). The pruning above used tau = 0,
                                 # which is conservative.
                                 def leaf(cur):
                                     bb=exists.bs; tau=joint_tau([a[q] for q in occ],[bb[q] for q in occ],s['Vtot'],s['Dl4'])
                                     if tau is None: return False
                                     lhs2=lhs-beta*tau
                                     if lhs2<0: return False
                                     th=sqlo(x['LB0'])-s['resid']-s['other']-Neps(p,Cmax)-sqhi(lhs2)
                                     if th<=0: return True
                                     return 2*cur-F(fr6,2)+F(S*S,5)>=th*th
                                 r_=exists(alpha,L,fixed,need,leaf=leaf)
                                 if r_: LAST[:]=[list(fixed),A,list(a),list(L),list(exists.bs)]
                                 return r_
                             j=len(fixed)
                             for bj in range(lo[j],hi[j]+1):
                                 if rec(fixed+[bj]): return True
                             return False
                         if rec([]): return 'surv',(part,pl,t)
    return 'killed',nodes[0]
