# Round 27: gen_exact (r26) plus the cp2 anchor structure (a sound relaxation, per root).
# cp2 >= 1: each p=2 vertex y_a in N3 has its two parents in a branch pair A_a (the anchor). Its N4-neighbours are
# exactly the mode-1 vertices attached to it (and the mode-2 vertex if cp2 = 2), and there are 4 - lat(y_a) of them.
# New constraints (all proved by girth 6 at the count level):
#  (A1) a mode-1 class anchored at a has A_a inside its support, since f_x(i) >= 1 for both parent branches via y_a;
#       a mode-2 class has A_1 u A_2 inside its support.
#  (A2) per-anchor counts: cp2 = 1 gives 4 - lam2 mode-1 vertices (as in the profile). cp2 = 2 (lam2 = 0) gives
#       4 - n_mode2 mode-1 vertices for each anchor.
#  (A3) no N4 edge between two neighbours of the same y_a (otherwise there is a triangle).
#  (A4) a vertex has at most one neighbour among the N4-neighbours of y_a (otherwise there is a C4). So for every
#       class c, sum over classes c' at anchor a of e(c', c) <= n_c.
# Anchors are enumerated jointly with the V2 placement, up to S6.
import itertools, sys, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from collections import defaultdict
B=range(6); FMAX=3; Q=list(itertools.combinations(B,2))
def fvecs(k,w):
    return [(S,f) for S in itertools.combinations(B,k) for f in itertools.product(range(1,FMAX+1),repeat=k) if sum(f)==w]
def build(p,a,anchors):
    types=[((1,1,1,0),p['n111']),((2,2,2,0),p['n222']),((3,3,3,0),p['n333'])]+list(p['types'])
    types=[(t,c) for t,c in types if c]
    cp2=p['cp2']; cls=[]   # (ti, t, S, f, anchorset): anchorset is the set of anchor indices the class is attached to
    for ti,(t,c) in enumerate(types):
        md=t[3]
        opts=[frozenset()] if md==0 else ([frozenset([x]) for x in range(cp2)] if md==1 else [frozenset(range(cp2))])
        for S,f in fvecs(t[0],t[2]):
            for an in opts:
                need=set().union(*[set(anchors[x]) for x in an]) if an else set()
                if need<=set(S): cls.append((ti,t,S,f,an))
    var={}
    def V(k):
        if k not in var: var[k]=len(var)
        return var[k]
    for ci in range(len(cls)): V(('n',ci))
    pairs=[]
    for i in range(len(cls)):
        for j in range(i,len(cls)):
            if set(cls[i][2])|set(cls[j][2])==set(B) and not (cls[i][4]&cls[j][4]): pairs.append((i,j)); V(('e',i,j))   # (A3)
    for i in B: V(('l',i))
    n2tot=p['n222']+sum(c for t,c in p['types'] if t[0]==2)
    if a is None:   # V2 placement as variables: a_q = sum_t t z_{q,t}, with sum_t z_{q,t} = 1 (binary)
        for q in Q:
            for t in range(n2tot+1): V(('z',q,t))
    R=[];lo=[];hi=[]
    def add(cs,l,h):
        r=np.zeros(len(var))
        for k,cf in cs: r[var[k]]+=cf
        R.append(r);lo.append(l);hi.append(h)
    for ti,(t,c) in enumerate(types): add([(('n',ci),1) for ci,cl in enumerate(cls) if cl[0]==ti],c,c)
    C3=p['cp2']+2*p['cp3']; Ls=2*p['cp2']+6*p['cp3']+2*p['e']+p['lam2']
    for i in B: add([(('n',ci),cl[3][cl[2].index(i)]) for ci,cl in enumerate(cls) if i in cl[2]]+[(('l',i),1)],125,125)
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
    # (A2)
    if cp2==2:
        nm2=sum(c for t,c in types if t[3]==2)
        for x in range(2): add([(('n',ci),1) for ci,cl in enumerate(cls) if cl[1][3]==1 and cl[4]==frozenset([x])],4-nm2,4-nm2)
    # (A4)
    for x in range(cp2):
        At=[ci for ci,cl in enumerate(cls) if x in cl[4]]
        for c in range(len(cls)):
            es=[]
            for c2 in At:
                k=('e',min(c,c2),max(c,c2))
                if k in var: es.append((k,2 if c==c2 else 1))
            if es: add(es+[(('n',c),-1)],-np.inf,0)
    for q in Q:
        V2=[ci for ci,cl in enumerate(cls) if cl[1][0]==2 and cl[2]==q]
        V4=[ci for ci,cl in enumerate(cls) if cl[1][0]==4 and set(cl[2])==set(B)-set(q)]
        es=[(('e',min(i,j),max(i,j)),1) for i in V2 for j in V4 if ('e',min(i,j),max(i,j)) in var]
        if a is not None:
            add([(('n',ci),1) for ci in V2],a[q],a[q])
            if es: add(es+[(('n',j),-1) for j in V4],-np.inf,a[q]*(a[q]-1)//2)
        else:
            add([(('z',q,t),1) for t in range(n2tot+1)],1,1)
            add([(('n',ci),1) for ci in V2]+[(('z',q,t),-t) for t in range(n2tot+1)],0,0)
            if es: add(es+[(('n',j),-1) for j in V4]+[(('z',q,t),-(t*(t-1)//2)) for t in range(n2tot+1)],-np.inf,0)
    ub=[np.inf]*len(var)
    for i in B: ub[var[('l',i)]]=C3+p['e']
    return var,np.array(R),lo,hi,ub
def configs(p):
    n2=p['n222']+sum(c for t,c in p['types'] if t[0]==2); cp2=p['cp2']
    def gen(rem,start,cur):
        if rem==0: yield dict(cur); return
        for qi in range(start,15):
            for c in range(1,rem+1):
                cur[Q[qi]]=c; yield from gen(rem-c,qi+1,cur); del cur[Q[qi]]
    perms=list(itertools.permutations(B)); seen=set(); out=[]
    for a in gen(n2,0,{}):
        for anc in itertools.product(Q,repeat=cp2):
            def img(pm):
                A=tuple(sorted((tuple(sorted((pm[x],pm[y]))),c) for (x,y),c in a.items()))
                N=tuple(sorted(tuple(sorted((pm[x],pm[y]))) for x,y in anc))
                return (A,N)
            cf=min(img(pm) for pm in perms)
            if cf not in seen: seen.add(cf); out.append((dict(cf[0]),cf[1]))
    return out
def solve(p,a,anc,lp=False,tl=120):
    aa={q:a.get(q,0) for q in Q}
    var,A,lo,hi,ub=build(p,aa,anc)
    return milp(np.zeros(len(var)),constraints=LinearConstraint(A,lo,hi),integrality=np.zeros(len(var)) if lp else np.ones(len(var)),bounds=Bounds(0,ub),options={'time_limit':tl})
def test(p,lp=False,tl=120):
    n=0
    for a,anc in configs(p):
        res=solve(p,a,anc,lp,tl); n+=1
        if res.status!=2: return ('feasible' if res.status==0 else 'unknown'),(a,anc),n
    return 'killed',None,n

def test_z(p,lp=False,tl=600):
    """One MILP per anchor configuration, with the V2 placement as variables (no S6 reduction for V2)."""
    perms=list(itertools.permutations(B)); seen=set(); ancs=[]
    for anc in itertools.product(Q,repeat=p['cp2']):
        cf=min(tuple(sorted(tuple(sorted((pm[x],pm[y]))) for x,y in anc)) for pm in perms)
        if cf not in seen: seen.add(cf); ancs.append(cf)
    n=0
    for anc in ancs:
        var,A,lo,hi,ub=build(p,None,anc)
        integ=np.zeros(len(var)) if lp else np.ones(len(var))
        if lp:
            for k,ix in var.items():
                if k[0]=='z': integ[ix]=1
            ub=list(ub)
        for k,ix in var.items():
            if k[0]=='z': ub[ix]=1
        res=milp(np.zeros(len(var)),constraints=LinearConstraint(A,lo,hi),integrality=integ,bounds=Bounds(0,ub),options={'time_limit':tl})
        n+=1
        if res.status!=2: return ('feasible' if res.status==0 else 'unknown'),anc,n
    return 'killed',None,n
