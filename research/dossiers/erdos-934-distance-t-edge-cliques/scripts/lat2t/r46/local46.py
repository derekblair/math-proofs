# Round 46: copy of r45/local45.py generalised to the l=2 world (anchor case h1 with s=0, or h2) -- see header below.
# Round 45: VERTEX-LEVEL local model with z-identity (N2-owner data) around the two anchors of a cp2=2 root v,
# for profile 275989 (6x(3,2,3,1), 2x(3,3,4,1), rest (3,3,3,0)), anchor case h=1 (A1={0,1}, A2={0,2}).
# Exploratory (CP-SAT); nothing here is used in a certificate.
# Fixed: v, u_i (6), z(i,j) (30), the N3 child slots c(i,j,k) (5 per z); anchors y1 = c(0,0,0)=c(1,0,0),
#        y2 = c(0,s,0)=c(2,0,0)  with s=1 (l(v)=1: parents differ) or s=0 (l(v)=2: shared parent; then y2 = c(0,0,1)).
# Unknown: N3-adjacency a[x,y] of the 8 N4 vertices attached to anchors (types as in the profile).
# Constraints (all necessary for a real root, the 'world' ones only inside the LP optimum's world, see LOG 44.4):
#   types: (3,2,3,1) at Y: one p=1 nbr, branch outside A(Y);  (3,3,4,1) at Y: two p=1 nbrs, exactly one branch outside A(Y).
#   C4: no two N3 nbrs of x share a parent (incl. Y's parents); two x share <= 1 N3 nbr.   (no C3/C5 can arise here)
#   6-cycles enumerated: C1, C2, T1 (doubling u-z-y-x-y'-z'), T2 (z_a-y-x-y'-z_b-Y, z_a,z_b = parents of an anchor Y),
#   T3 (x-y-z-y'-x'-Y, x,x' both at anchor Y, y,y' siblings).   Modeled cycles are real cycles, so upper bounds are sound.
#   P <= 2 at every vertex (roster):  c6 <= 3 always, and (WORLD) c6 <= 2;
#   WORLD (LP optimum of 44.4): every c6=2 vertex is h=1 with l=1: exactly 3 edges at it are on its cycles;
#          c6(u_i) = (2,2,2,0,0,0) exactly (Lemma 44.2: every 6-cycle through u_i avoiding v is a T1 doubling at h=1).
import sys, itertools, os
from ortools.sat.python import cp_model
def build(split, s, world, extra=None, NW=0, needE=False, anc_mode='h1', wmode='l1', c6u=(2,2,2,0,0,0), kfix=None):
    m=cp_model.CpModel()
    Z=[(i,j) for i in range(6) for j in range(5)]
    # N3 vertices: dict id -> list of parents
    N3={}
    if anc_mode=='h2': y1=('c',0,0,0); y2=('c',0,1,0)
    else: y1=('c',0,0,0); y2=('c',0,s,0) if s==1 else ('c',0,0,1)
    for (i,j) in Z:
        for k in range(5):
            N3[('c',i,j,k)]=[(i,j)]
    del N3[('c',1,0,0)]; N3[y1]=[(0,0),(1,0)]
    if anc_mode=='h2':
        del N3[('c',1,1,0)]; N3[y2]=[(0,1),(1,1)]; anc={y1:(0,1),y2:(0,1)}
    else:
        del N3[('c',2,0,0)]; N3[y2]=[(0,s if s==1 else 0),(2,0)]
        anc={y1:(0,1),y2:(0,2)}
    p1=[y for y in N3 if len(N3[y])==1]
    br=lambda y: N3[y][0][0]
    # 8 attached x's: split = number of (3,3,4,1) at y1 (the rest at y2); each anchor carries 4
    X=[]
    for Y,nd in ((y1,split),(y2,2-split)):
        for t in range(4): X.append((Y,'d' if t<nd else 'a',t))
    a={}
    for x in X:
        Y=x[0]
        for y in p1:
            if set(N3[y])&set(N3[Y]): continue        # C4 x-Y-z-y
            a[x,y]=m.NewBoolVar('')
    A=lambda x,y: (1 if y==x[0] else (a.get((x,y),0)))
    W=[('w',t) for t in range(NW)]
    for w in W:
        for y in p1: a[w,y]=m.NewBoolVar('')
        m.Add(sum(a[w,y] for y in p1)==3)
        for b in range(6): m.Add(sum(a[w,y] for y in p1 if br(y)==b)<=1)
    for x in X:
        Y,ty,_=x; out=[b for b in range(6) if b not in anc[Y]]
        ys=[y for y in p1 if (x,y) in a]
        m.Add(sum(a[x,y] for y in ys)==(1 if ty=='a' else 2))
        bo={b:m.NewBoolVar('') for b in out}
        for b in out:
            for y in ys:
                if br(y)==b: m.AddImplication(a[x,y],bo[b])
            m.Add(bo[b]<=sum(a[x,y] for y in ys if br(y)==b))
        m.Add(sum(bo.values())==1)
        if ty=='a':
            for y in ys:
                if br(y) in anc[Y]: m.Add(a[x,y]==0)
        # C4: two nbrs with same parent
        for z in Z:
            ch=[y for y in ys if z in N3[y]]
            if len(ch)>1: m.Add(sum(a[x,y] for y in ch)<=1)
    for x,x2 in itertools.combinations(X+W,2):
        com=[y for y in p1 if (x,y) in a and (x2,y) in a]
        if x[0]==x2[0] and x[0]!='w':
            for y in com: m.AddBoolOr([a[x,y].Not(),a[x2,y].Not()])   # they already share Y
        else:
            m.Add(sum(m.NewBoolVar('') if False else 0 for _ in [])+0==0)
            for y,yy in itertools.combinations(com,2):
                m.AddBoolOr([a[x,y].Not(),a[x2,y].Not(),a[x,yy].Not(),a[x2,yy].Not()])
    if extra: extra(m,a,X,N3,y1,y2,p1)
    # cycles: list of (literal or 1, vertex set, edge set)
    cyc=[]
    def AND(lits):
        lits=[l for l in lits if not (isinstance(l,int) and l==1)]
        if any(isinstance(l,int) and l==0 for l in lits): return None
        if not lits: return 1
        b=m.NewBoolVar(''); m.AddBoolAnd(lits).OnlyEnforceIf(b); m.AddBoolOr([l.Not() for l in lits]).OnlyEnforceIf(b.Not()); return b
    E=lambda p,q: frozenset((p,q))
    def path_cycle(vs):
        return frozenset(vs), frozenset(E(vs[k],vs[(k+1)%len(vs)]) for k in range(len(vs)))
    cyc.append((1,)+path_cycle(['v',('u',0),('z',0,0),y1,('z',1,0),('u',1)]))
    if anc_mode=='h2': cyc.append((1,)+path_cycle(['v',('u',0),('z',0,1),y2,('z',1,1),('u',1)]))
    else: cyc.append((1,)+path_cycle(['v',('u',0),('z',0,s if s==1 else 0),y2,('z',2,0),('u',2)]))
    Zn=lambda z:('z',)+z
    for x in X+W:   # round 45b: T1/T2 also for the free W vertices
        nb=([x[0]] if x[0]!='w' else [])+[y for y in p1 if (x,y) in a]
        for y,yy in itertools.combinations(nb,2):
            l=AND([A(x,y),A(x,yy)])
            if l is None: continue
            for zp in N3[y]:
                for zq in N3[yy]:
                    if zp==zq: continue
                    if zp[0]==zq[0]:    # T1 in branch zp[0]
                        cyc.append((l,)+path_cycle([('u',zp[0]),Zn(zp),y,x,yy,Zn(zq)]))
                    for Y in (y1,y2):   # T2: zp,zq parents of anchor Y
                        if set(N3[Y])=={zp,zq} and Y not in (y,yy):
                            cyc.append((l,)+path_cycle([Zn(zp),y,x,yy,Zn(zq),Y]))
    for x,x2 in itertools.combinations(X,2):
        if x[0]!=x2[0]: continue
        Y=x[0]
        for z in Z:
            ch=[y for y in N3 if z in N3[y]]
            for y in ch:
                for yy in ch:
                    if y==yy: continue
                    l=AND([A(x,y),A(x2,yy)])
                    if l is None or isinstance(l,int): continue
                    cyc.append((l,)+path_cycle([x,y,Zn(z),yy,x2,Y]))
    Ecyc={y1:[],y2:[]}
    for Y in (y1,y2):
        za=N3[Y][0]
        ds=[y for y in N3 if za in N3[y] and y!=Y]   # round 46: includes the other anchor if it shares za (l(v)=2)
        for x in X:
            if x[0]!=Y: continue
            for c in X+W:
                if c==x: continue
                for b in p1:
                    if (x,b) not in a or (c,b) not in a: continue
                    for d in ds:
                        lcd=A(c,d)
                        if d==b or (isinstance(lcd,int) and lcd==0): continue
                        l=AND([a[x,b],a[c,b],lcd])
                        if l is None: continue
                        cc=(l,)+path_cycle([Zn(za),Y,x,b,c,d]); cyc.append(cc); Ecyc[Y].append(l)
    if needE:
        for Y in (y1,y2): m.Add(sum(Ecyc[Y])>=1)
    if NW or needE:
        # round 45c: all OTHER cycles of shape p-y-z-y'-q-b (p,q in X u W sharing an N3 vertex b; y,y' siblings) and
        # p-b1-q-b2-r-b3 are FORBIDDEN (a stronger requirement: a feasible point is still a valid local realization,
        # an infeasible one refutes nothing).  The enumerated ones (same anchor; E-type at z_a(Y) with y = Y) stay counted.
        P=X+W; sh={}
        for pp,qq in itertools.combinations(P,2):
            com=[b for b in p1 if (pp,b) in a and (qq,b) in a]
            if not com: continue
            sp=m.NewBoolVar('')
            for b in com: m.AddBoolOr([a[pp,b].Not(),a[qq,b].Not(),sp])
            sh[pp,qq]=sp
            for z in Z:
                anch=[Y for Y in (y1,y2) if N3[Y][0]==z and (pp[0]==Y or qq[0]==Y)]
                if (pp[0]==qq[0] and pp[0]!='w') or anch: continue
                ch=[y for y in N3 if z in N3[y]]
                for y in ch:
                    for yy in ch:
                        if y==yy: continue
                        l1=A(pp,y); l2=A(qq,yy)
                        if isinstance(l1,int) and l1==0: continue
                        if isinstance(l2,int) and l2==0: continue
                        m.AddBoolOr([sp.Not()]+[l.Not() for l in (l1,l2) if not isinstance(l,int)])
        for pp,qq,rr in itertools.combinations(P,3):
            ks=[sh.get(k) for k in ((pp,qq),(qq,rr),(pp,rr))]
            if all(k is not None for k in ks): m.AddBoolOr([k.Not() for k in ks])
    allv=set().union(*[c[1] for c in cyc])
    c6={w:[c[0] for c in cyc if w in c[1]] for w in allv}
    def S(ls): return sum(ls)
    for w,ls in c6.items():
        m.Add(S(ls)<=(2 if world else 3))
    if world:
        for i,t in enumerate(c6u): m.Add(S(c6.get(('u',i),[]))==t)
        if needE:
            must=['v',('u',0),('u',1),('u',2),('z',0,0),('z',1,0),('z',0,s),('z',2,0),y1,y2]+[x for x in X if x[1]=='d']
            for w_ in must: m.Add(S(c6.get(w_,[]))==2)
        # h=1, l=1 at every modeled vertex on 2 cycles: exactly 3 distinct cycle edges at w
        edges={}
        for c in cyc:
            for e in c[2]: edges.setdefault(e,[]).append(c[0])
        for w,ls in c6.items():
            if len(ls)<2: continue
            two=m.NewBoolVar(''); m.Add(S(ls)==2).OnlyEnforceIf(two); m.Add(S(ls)<=1).OnlyEnforceIf(two.Not())
            us=[]
            for e,el in edges.items():
                if w in e:
                    b=m.NewBoolVar(''); m.Add(S(el)>=1).OnlyEnforceIf(b); m.Add(S(el)==0).OnlyEnforceIf(b.Not()); us.append(b)
            if wmode=='l1': m.Add(S(us)==3).OnlyEnforceIf(two)
    if world and wmode=='l2':
        # every pair of meeting hexagons shares a path of length exactly 2: d_e = (edge on 2 cycles); k(w) = sum d_e at w;
        # a vertex on 2 cycles has k in {1,2}; an endpoint's (k=1) shared neighbour is interior (k=2), an interior's two shared
        # neighbours are endpoints (k=1).
        edges={}
        for c in cyc:
            for e in c[2]: edges.setdefault(e,[]).append(c[0])
        d={}
        for e,el in edges.items():
            if len(el)<2: d[e]=0; continue
            b=m.NewBoolVar(''); m.Add(S(el)==2).OnlyEnforceIf(b); m.Add(S(el)<=1).OnlyEnforceIf(b.Not()); d[e]=b
        inc={}
        for e in edges:
            for w in e: inc.setdefault(w,[]).append(e)
        k1={};k2={}
        for w,ls in c6.items():
            two=m.NewBoolVar(''); m.Add(S(ls)==2).OnlyEnforceIf(two); m.Add(S(ls)<=1).OnlyEnforceIf(two.Not())
            kk=S([d[e] for e in inc.get(w,[])])
            k1[w]=m.NewBoolVar(''); k2[w]=m.NewBoolVar('')
            m.Add(kk==1).OnlyEnforceIf(k1[w]); m.Add(kk==2).OnlyEnforceIf(k2[w])
            m.Add(k1[w]+k2[w]==1).OnlyEnforceIf(two); m.Add(k1[w]+k2[w]==0).OnlyEnforceIf(two.Not())
        for e,b in d.items():
            if isinstance(b,int): continue
            p_,q_=tuple(e)
            for w,q in ((p_,q_),(q_,p_)):
                m.AddImplication(k2[q],k1[w]).OnlyEnforceIf(b) if False else m.AddBoolOr([b.Not(),k1[w].Not(),k2[q]])
                m.AddBoolOr([b.Not(),k2[w].Not(),k1[q]])
        if kfix:
            for w,val in kfix.items(): m.Add((k2 if val==2 else k1)[w]==1)
    return m,a,X+W,cyc,N3
def solve(split,s,world,extra=None,tl=300,NW=0,needE=False,**kw):
    m,a,X,cyc,N3=build(split,s,world,extra,NW,needE,**kw)
    sv=cp_model.CpSolver(); sv.parameters.max_time_in_seconds=tl; sv.parameters.num_workers=1
    st=sv.Solve(m)
    res=sv.StatusName(st)
    sol=None
    if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        sol={x:[y for y in N3 if (x,y) in a and sv.Value(a[x,y])] for x in set(k[0] for k in a)}
        act=[c for c in cyc if isinstance(c[0],int) or sv.Value(c[0])]
        sol['cycles']=[sorted(map(str,c[1])) for c in act]
    return res,sol,len(cyc)
if __name__=="__main__" and False:
    for world in (False,True):
        for split in (1,2):
            for s in (1,0):
                if world and s==0: continue      # world has l(v)=1
                res,sol,nc=solve(split,s,world)
                print('world',world,'split(#3341 at y1)',split,'l(v)',2-s,'->',res,'candidate cycles',nc,flush=True)
                if sol and world:
                    for x in [k for k in sol if k!='cycles']: print('   ',x,'->',sol[x])
                    for c in sol['cycles']: print('    cycle',c)
