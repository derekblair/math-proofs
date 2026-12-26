# Round 26: generalised exact count-level IP for any residual profile with |N5| = 0 (a sound relaxation).
# Classes c = (type, support S, f-vector): f_i >= 1 on S, sum f = w, f_i <= fmax = 3. The mode is ignored (a relaxation).
# Constraints (proved):
#  (G1) branch identity: sum_c n_c f_c(i) + loss_i = 125, with 0 <= loss_i <= C3 + e and sum_i loss_i = 2cp2 + 6cp3 + 2e + lam2;
#  (G2) N4 edges only between classes with S u S' = [6]; class degree n_c (6 - m_c) = sum of incident class-edge counts;
#       N5 is empty, so every non-N3 neighbour of an N4 vertex is in N4;
#  (G3) the class-pair totals E(k, k') from the profile;
#  (G4) a KST relaxation for each pair Q: e(V2_Q, V4_Q) <= b_Q + C(a_Q, 2), where a_Q is enumerated over V2 placements.
#       (e = sum d_y <= b + sum (d_y - 1)^+ <= b + sum C(d_y, 2) <= b + C(a, 2), since V2(Q)-V4(Q) is C4-free.)
import itertools, sys, pickle, numpy as np, signal
from scipy.optimize import milp, LinearConstraint, Bounds
from collections import defaultdict
B=range(6); FMAX=3
def fvecs(k,w):
    out=[]
    for S in itertools.combinations(B,k):
        for f in itertools.product(range(1,FMAX+1),repeat=k):
            if sum(f)==w: out.append((S,f))
    return out
def build(p,a):
    types=[((1,1,1,0),p['n111']),((2,2,2,0),p['n222']),((3,3,3,0),p['n333'])]+list(p['types'])
    types=[(t,c) for t,c in types if c]
    cls=[]
    for ti,(t,c) in enumerate(types):
        for S,f in fvecs(t[0],t[2]): cls.append((ti,t,S,f))
    var={}
    def V(k):
        if k not in var: var[k]=len(var)
        return var[k]
    for ci in range(len(cls)): V(('n',ci))
    pairs=[]
    for i in range(len(cls)):
        for j in range(i,len(cls)):
            if set(cls[i][2])|set(cls[j][2])==set(B): pairs.append((i,j)); V(('e',i,j))
    for i in B: V(('l',i))
    R=[];lo=[];hi=[]
    def add(cs,l,h):
        r=np.zeros(len(var))
        for k,cf in cs: r[var[k]]+=cf
        R.append(r);lo.append(l);hi.append(h)
    for ti,(t,c) in enumerate(types): add([(('n',ci),1) for ci,cl in enumerate(cls) if cl[0]==ti],c,c)
    C3=p['cp2']+2*p['cp3']; Ls=2*p['cp2']+6*p['cp3']+2*p['e']+p['lam2']
    for i in B:
        add([(('n',ci),cl[3][cl[2].index(i)]) for ci,cl in enumerate(cls) if i in cl[2]]+[(('l',i),1)],125,125)
    add([(('l',i),1) for i in B],Ls,Ls)
    inc=defaultdict(list)
    for (i,j) in pairs:
        inc[i].append((('e',i,j),1 if i!=j else 2))
        if i!=j: inc[j].append((('e',i,j),1))
    for ci,cl in enumerate(cls): add([(('n',ci),6-cl[1][1])]+[(k,-cf) for k,cf in inc[ci]],0,0)
    E=p['E']
    for (k1,k2),cnt in E.items():
        add([(('e',i,j),1) for (i,j) in pairs if tuple(sorted((cls[i][1][0],cls[j][1][0])))==(k1,k2)],cnt,cnt)
    for kk in [(k1,k2) for k1 in range(1,7) for k2 in range(k1,7) if k1+k2>=6 and (k1,k2) not in E]:
        ks=[(('e',i,j),1) for (i,j) in pairs if tuple(sorted((cls[i][1][0],cls[j][1][0])))==kk]
        if ks: add(ks,0,0)
    # V2 placement a (fixed) and the KST relaxation
    Q=list(itertools.combinations(B,2))
    for q in Q:
        add([(('n',ci),1) for ci,cl in enumerate(cls) if cl[1][0]==2 and cl[2]==q],a[q],a[q])
        V2=[ci for ci,cl in enumerate(cls) if cl[1][0]==2 and cl[2]==q]
        V4=[ci for ci,cl in enumerate(cls) if cl[1][0]==4 and set(cl[2])==set(B)-set(q)]
        es=[(('e',min(i,j),max(i,j)),1) for i in V2 for j in V4 if ('e',min(i,j),max(i,j)) in var]
        if es: add(es+[(('n',j),-1) for j in V4],-np.inf,a[q]*(a[q]-1)//2)
    ub=[np.inf]*len(var)
    for i in B: ub[var[('l',i)]]=C3+p['e']
    return var,np.array(R),lo,hi,ub
def test(p,lp=False,tl=60):
    n2=p['n222']+sum(c for t,c in p['types'] if t[0]==2)
    Q=list(itertools.combinations(B,2))
    def gen(rem,start,cur):
        if rem==0: yield dict(cur); return
        for qi in range(start,15):
            for c in range(1,rem+1):
                cur[Q[qi]]=c; yield from gen(rem-c,qi+1,cur); del cur[Q[qi]]
    # The profile data does not depend on branch labels, so V2 placements are taken up to S6 (canonical form).
    perms=list(itertools.permutations(B)); seen=set(); canon=[]
    for a in gen(n2,0,{}):
        cf=min(tuple(sorted((tuple(sorted((pm[x],pm[y]))),c) for (x,y),c in a.items())) for pm in perms)
        if cf not in seen: seen.add(cf); canon.append(dict(cf))
    n=0
    for a in canon:
        aa={q:a.get(q,0) for q in Q}
        var,A,lo,hi,ub=build(p,aa)
        res=milp(np.zeros(len(var)),constraints=LinearConstraint(A,lo,hi),integrality=np.zeros(len(var)) if lp else np.ones(len(var)),bounds=Bounds(0,ub),options={'time_limit':tl})
        n+=1
        if res.status!=2: return ('feasible' if res.status==0 else 'unknown'),a,n
    return 'killed',None,n
