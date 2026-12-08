# Round 37 VERIFIER MODEL (pure Python, integers only, no numpy/scipy, no import of gen27).
# Re-derived from the per-root facts of a root v of a 6-regular girth-6 graph at n = 433 (t = 4, Delta = 6), profile p.
# Every row below is a necessary condition on the integer vector of class counts of a real root, so infeasibility of the
# system (all anchor configurations) proves that no root of G has profile p.  Facts used (all per-root, girth 6):
#  V  variables (all nonnegative integers):
#     n[c]   number of N4 vertices x of class c = (type t, support S = S(x), ordered f-vector f on S, anchor set an).
#     e[c,c'] number of N4-N4 edges between classes c <= c' (only if S u S' = [6]: clique rule; and an & an' = {}:
#            two N4-neighbours of the same p=2 vertex y_a are never adjacent, else a triangle).
#     l[i]   loss of branch i: 125 - sum_x f_x(i).   z[q,t] one-hot: a_q := #k=2 vertices with support q equals t.
#  R1 type counts: sum_{c of type t} n[c] = count(t).
#  R2 branch i: the 125 = 5^3 N4-endpoints of geodesics in branch i: sum_c f_c(i) n[c] + l[i] = 125.
#  R3 sum_i l[i] = 2cp2 + 6cp3 + 2e + lam2 (total geodesic loss from p>=2 vertices, lateral edges); 0 <= l[i] <= cp2+2cp3+e.
#  R4 N4-degree: (6 - m_c) n[c] = sum of e incident to c (loop counted twice), since N5 is empty.
#  R5 N4-N4 edge-class counts by (k,k') are the profile's E; every other class with k + k' >= 6 is 0.
#  R6 cp2 = 2: each anchor carries exactly 4 - #mode2 mode-1 vertices.
#  R7 (no C4) for each anchor a and class c: sum_{c' at a} e[c,c'] (loop twice) <= n[c].
#  R8 z one-hot per pair q; sum_{k=2 classes on q} n = sum_t t z[q,t]; and the V2(q)-V4(q-bar) bipartite graph is C4-free,
#     so its edge count is <= |V4(q-bar)| + C(a_q, 2).
#  Anchors: a mode-1 class anchored at a has the anchor pair A_a inside S; a mode>=2 class has every anchor pair inside S.
import itertools, os
R43=int(os.environ.get('R43','0') or 0)   # round 43 rows (opt-in): 1 = R9/R10, 2 = R9/R10/R12 (version is stored in certificates)
B=tuple(range(6)); Q=list(itertools.combinations(B,2)); FMAX=3
def ftuples(k,w):
    out=[]
    for S in itertools.combinations(B,k):
        for f in itertools.product(range(1,FMAX+1),repeat=k):
            if sum(f)==w: out.append((S,f))
    return out
G1_REPS={0:[(0,1)],1:[(0,1),(0,2),(2,3)]}
G1_BLOCKS={(0,(0,1)):[[0,1],[2,3,4,5]],(1,(0,1)):[[0,1],[2,3,4,5]],(1,(0,2)):[[3,4,5]],(1,(2,3)):[[0,1],[2,3],[4,5]]}

# ---- Round 41: decomposition by the FULL k=2 pair vector a = (a_q)_q (orbit representatives under H = Stab(anchors)) ----
def _H(cp2):
    import itertools as it
    if cp2==0: return list(it.permutations(B))
    return [pm for pm in it.permutations(B) if {pm[0],pm[1]}=={0,1}]
_PM={}
def _pmap(pm):
    if pm not in _PM: _PM[pm]=[Q.index(tuple(sorted((pm[x],pm[y])))) for x,y in Q]
    return _PM[pm]
def _act(a,pm):  # (pm.a)_{pm(q)} = a_q
    out=[0]*15; mp=_pmap(pm)
    for k in range(15): out[mp[k]]=a[k]
    return tuple(out)
def _vectors(n2):
    def rec(k,left):
        if k==14: yield (left,); return
        for v in range(left+1):
            for rest in rec(k+1,left-v): yield (v,)+rest
    return rec(0,n2)
_AREP={}
def avec_reps(n2,cp2):
    """All orbit representatives (lexicographic minimum image) of a-vectors with sum n2 under H. Complete by construction."""
    if (n2,cp2) not in _AREP:
        # every vector is visited; each unseen vector's whole H-orbit is generated and marked; the orbit minimum is its rep
        H=_H(cp2); seen=set(); reps=[]
        for a in _vectors(n2):
            if a in seen: continue
            orb={_act(a,pm) for pm in H}; seen|=orb; reps.append(min(orb))
        _AREP[(n2,cp2)]=sorted(reps)
    return _AREP[(n2,cp2)]
def avec_blocks(a,cp2):
    """Blocks on which Stab_H(a) is the FULL symmetric group product (else [] = no sorting rows)."""
    from math import factorial
    St=[pm for pm in _H(cp2) if _act(a,pm)==tuple(a)]
    orb=sorted({tuple(sorted({pm[i] for pm in St})) for i in B})
    prod=1
    for o in orb: prod*=factorial(len(o))
    return [list(o) for o in orb if len(o)>1] if prod==len(St) else []

# ---- Round 41: decomposition by the support-count vector b = (b_T)_T of the NON-FREE k=3 vertices (T a 3-subset) ----
T3=list(itertools.combinations(B,3))
_PM3={}
def _act3(bv,pm):
    if pm not in _PM3: _PM3[pm]=[T3.index(tuple(sorted(pm[x] for x in T))) for T in T3]
    out=[0]*20; mp=_PM3[pm]
    for k in range(20): out[mp[k]]=bv[k]
    return tuple(out)
def _vec(n,L):
    def rec(k,left):
        if k==L-1: yield (left,); return
        for v in range(left+1):
            for rest in rec(k+1,left-v): yield (v,)+rest
    return rec(0,n)
_BREP={}
def bvec_reps(n3,cp2):
    if (n3,cp2) not in _BREP:
        H=_H(cp2); seen=set(); reps=[]
        for bv in _vec(n3,20):
            if bv in seen: continue
            orb={_act3(bv,pm) for pm in H}; seen|=orb; reps.append(min(orb))
        _BREP[(n3,cp2)]=sorted(reps)
    return _BREP[(n3,cp2)]
def bvec_blocks(bv,cp2):
    from math import factorial
    St=[pm for pm in _H(cp2) if _act3(bv,pm)==tuple(bv)]
    orb=sorted({tuple(sorted({pm[i] for pm in St})) for i in B})
    prod=1
    for o in orb: prod*=factorial(len(o))
    return [list(o) for o in orb if len(o)>1] if prod==len(St) else []
def n3nf(p):
    return sum(c for t,c in p['types'] if t[0]==3 and tuple(t)!=(3,3,3,0))
def model(p,anc,sb=False):
    """Returns (vars, rows, ub). vars: list of keys. rows: list of (name, {var_index: int}, lo, hi) with lo/hi int or None."""
    T=[((1,1,1,0),p['n111']),((2,2,2,0),p['n222']),((3,3,3,0),p['n333'])]+[(tuple(t),c) for t,c in p['types']]
    T=[(t,c) for t,c in T if c]
    cp2,cp3,ee,lam2=p['cp2'],p['cp3'],p['e'],p['lam2']
    E={tuple(sorted(a)):b for a,b in p['E']}
    # Guards for the facts R3/R6/anchor rules rely on (agy ANSWER_37 Q1): enumeration never has cp2 and cp3 together,
    # cp2 = 2 forces lam2 = 0 (L3 budget at delta = 12), modes are 0..3, mode 3 only with cp3.
    assert not (cp2 and cp3) and cp2<=2 and cp3<=1 and (cp2<2 or lam2==0)
    assert all(t[3] in (0,1,2,3) and (t[3]!=3 or cp3) and (t[3] not in (1,2) or cp2) for t,c in T)
    cls=[]
    for ti,(t,c) in enumerate(T):
        md=t[3]
        if md==0: opts=[()]
        elif md==1: opts=[(a,) for a in range(cp2)]
        else: opts=[tuple(range(cp2))]
        for S,f in ftuples(t[0],t[2]):
            for an in opts:
                if all(set(anc[a])<=set(S) for a in an): cls.append((ti,t,S,f,an))
    keys=[('n',ci) for ci in range(len(cls))]
    pairs=[(i,j) for i in range(len(cls)) for j in range(i,len(cls))
           if set(cls[i][2])|set(cls[j][2])==set(B) and not set(cls[i][4])&set(cls[j][4])]
    keys+=[('e',i,j) for i,j in pairs]+[('l',i) for i in B]
    n2=sum(c for t,c in T if t[0]==2)
    keys+=[('z',qi,t) for qi in range(15) for t in range(n2+1)]
    if R43>=3: keys+=[('g',ci,i) for ci in range(len(cls)) for i in B]   # round 44: R13 auxiliaries (appended last)
    ix={k:j for j,k in enumerate(keys)}
    rows=[]
    def row(name,co,lo,hi):
        d={}
        for k,v in co:
            if v: d[ix[k]]=d.get(ix[k],0)+v
        rows.append((name,{a:b for a,b in d.items() if b},lo,hi))
    for ti,(t,c) in enumerate(T): row(('R1',ti),[(('n',ci),1) for ci,cl in enumerate(cls) if cl[0]==ti],c,c)
    for i in B: row(('R2',i),[(('n',ci),cl[3][cl[2].index(i)]) for ci,cl in enumerate(cls) if i in cl[2]]+[(('l',i),1)],125,125)
    Ls=2*cp2+6*cp3+2*ee+lam2
    row(('R3',),[(('l',i),1) for i in B],Ls,Ls)
    inc={ci:[] for ci in range(len(cls))}
    for i,j in pairs:
        if i==j: inc[i].append((('e',i,j),2))
        else: inc[i].append((('e',i,j),1)); inc[j].append((('e',i,j),1))
    for ci,cl in enumerate(cls): row(('R4',ci),[(('n',ci),6-cl[1][1])]+[(k,-v) for k,v in inc[ci]],0,0)
    kk={}
    for i,j in pairs: kk.setdefault(tuple(sorted((cls[i][1][0],cls[j][1][0]))),[]).append(('e',i,j))
    for key in sorted(kk): 
        c=E.get(key,0); row(('R5',key),[(k,1) for k in kk[key]],c,c)
    for key,c in E.items():
        if c and tuple(sorted(key)) not in kk: row(('R5',tuple(sorted(key))),[],c,c)   # unsatisfiable row, kept explicit
    if cp2==2:
        nm2=sum(c for t,c in T if t[3]==2)
        for a in range(2): row(('R6',a),[(('n',ci),1) for ci,cl in enumerate(cls) if cl[1][3]==1 and cl[4]==(a,)],4-nm2,4-nm2)
    for a in range(cp2):
        At=[ci for ci,cl in enumerate(cls) if a in cl[4]]
        for c in range(len(cls)):
            co=[]
            for c2 in At:
                k=('e',min(c,c2),max(c,c2))
                if k in ix: co.append((k,2 if c==c2 else 1))
            if co: row(('R7',a,c),co+[(('n',c),-1)],None,0)
    for qi,q in enumerate(Q):
        V2=[ci for ci,cl in enumerate(cls) if cl[1][0]==2 and cl[2]==q]
        V4=[ci for ci,cl in enumerate(cls) if cl[1][0]==4 and set(cl[2])==set(B)-set(q)]
        row(('R8z',qi),[(('z',qi,t),1) for t in range(n2+1)],1,1)
        row(('R8a',qi),[(('n',ci),1) for ci in V2]+[(('z',qi,t),-t) for t in range(n2+1)],0,0)
        es=[('e',min(i,j),max(i,j)) for i in V2 for j in V4 if ('e',min(i,j),max(i,j)) in ix]
        if es: row(('R8c',qi),[(k,1) for k in es]+[(('n',j),-1) for j in V4]+[(('z',qi,t),-(t*(t-1)//2)) for t in range(n2+1)],None,0)
    if isinstance(sb,tuple) and sb[0]=='gb':
        # Round 41: subproblem "support counts of non-free k=3 vertices = b0" for an H-orbit representative b0 (bvec_reps covers
        # every vector with the right total, so the subproblems cover all roots); then sort g inside the full-symmetric orbits
        # of Stab_H(b0).
        b0=tuple(sb[1]); assert b0 in bvec_reps(n3nf(p),cp2) and ((cp2==0 and tuple(anc)==()) or (cp2==1 and tuple(map(tuple,anc))==((0,1),)))
        FREE={(1,1,1,0),(2,2,2,0),(3,3,3,0)}
        for ti_,T_ in enumerate(T3):
            row(('SBb',ti_),[(('n',ci),1) for ci,cl in enumerate(cls) if cl[1][0]==3 and cl[1] not in FREE and tuple(cl[2])==T_],b0[ti_],b0[ti_])
        def g(i): return [(('n',ci),cl[3][cl[2].index(i)]) for ci,cl in enumerate(cls) if i in cl[2] and cl[1] not in FREE]
        for ch in bvec_blocks(b0,cp2):
            for a_,b_ in zip(ch,ch[1:]): row(('SBg',a_,b_),g(b_)+[(k,-v) for k,v in g(a_)],None,0)
    elif isinstance(sb,tuple) and sb[0]=='ga':
        # Round 41: subproblem "a-vector = a0" for an orbit representative a0 (avec_reps); every real root maps by some
        # element of H to a root whose a-vector is a representative, so the representatives cover all cases. Stab_H(a0) still
        # acts; when it is a full product of symmetric groups on its point orbits (avec_blocks), sort g inside each orbit.
        a0=tuple(sb[1]); assert a0 in avec_reps(n2,cp2) and ((cp2==0 and tuple(anc)==()) or (cp2==1 and tuple(map(tuple,anc))==((0,1),)))
        for qi_ in range(15):
            if a0[qi_]<=n2: row(('SBa',qi_),[(('z',qi_,a0[qi_]),1)],1,1)
        FREE={(1,1,1,0),(2,2,2,0),(3,3,3,0)}
        def g(i): return [(('n',ci),cl[3][cl[2].index(i)]) for ci,cl in enumerate(cls) if i in cl[2] and cl[1] not in FREE]
        for ch in avec_blocks(a0,cp2):
            for a_,b_ in zip(ch,ch[1:]): row(('SBg',a_,b_),g(b_)+[(k,-v) for k,v in g(a_)],None,0)
    elif isinstance(sb,tuple) and sb[0]=='g1':
        # Round 40: DECOMPOSITION by the k=2 pair vector + orbital step, for profiles with exactly ONE k=2 vertex (n2 = 1,
        # counting n222). Let H = stabiliser of anc (S6 if cp2 = 0; Sym{0,1} x Sym{2..5} if cp2 = 1, anc = ((0,1),)). The k=2
        # vertex has some support q; H maps q to one orbit representative (G1_REPS[cp2]), so the problem splits into one
        # subproblem per representative q0 with z[q0,1] = 1. The stabiliser of q0 in H, Stab(q0), still acts on that
        # subproblem, and is a product of symmetric groups on the blocks G1_BLOCKS[(cp2,q0)]; sort g inside each block.
        q0=tuple(sb[1]); assert n2==1 and q0 in G1_REPS[cp2] and ((cp2==0 and tuple(anc)==()) or (cp2==1 and tuple(map(tuple,anc))==((0,1),)))
        row(('SBg1',q0),[(('z',Q.index(q0),1),1)],1,1)
        FREE={(1,1,1,0),(2,2,2,0),(3,3,3,0)}
        def g(i): return [(('n',ci),cl[3][cl[2].index(i)]) for ci,cl in enumerate(cls) if i in cl[2] and cl[1] not in FREE]
        for ch in G1_BLOCKS[(cp2,q0)]:
            for a_,b_ in zip(ch,ch[1:]): row(('SBg',a_,b_),g(b_)+[(k,-v) for k,v in g(a_)],None,0)
    elif sb=='g':
        # Round 40 symmetry breaking by BRANCH SORTING (orbital-style, for profiles with no k=2 vertex, where the round-38 a_q
        # rows are vacuous). Let H = stabiliser of anc in S6: S6 for cp2 = 0 (anc = ()), Sym{0,1} x Sym{2,3,4,5} for cp2 = 1
        # (anc = ((0,1),)). Every row of this model is defined label-free (from S, f, q, i, an), so H acts on feasible integer
        # points. Put g_i = sum over NON-FREE classes c with i in S_c of f_c(i) n_c; applying the element of H that sorts g
        # inside each H-block to a feasible point gives a feasible point with g sorted. So WLOG
        #   cp2 = 0: g_0 >= g_1 >= ... >= g_5;   cp2 = 1: g_0 >= g_1 and g_2 >= g_3 >= g_4 >= g_5.
        assert ((cp2==0 and tuple(anc)==()) or (cp2==1 and tuple(map(tuple,anc))==((0,1),)))
        FREE={(1,1,1,0),(2,2,2,0),(3,3,3,0)}
        def g(i): return [(('n',ci),cl[3][cl[2].index(i)]) for ci,cl in enumerate(cls) if i in cl[2] and cl[1] not in FREE]
        chains=[[0,1,2,3,4,5]] if cp2==0 else [[0,1],[2,3,4,5]]
        for ch in chains:
            for a,b in zip(ch,ch[1:]): row(('SBg',a,b),g(b)+[(k,-v) for k,v in g(a)],None,0)     # g_b - g_a <= 0
    elif sb:
        # Symmetry breaking (round 38). The model for anchor tuple anc is invariant under every branch permutation that fixes
        # anc (each row is defined label-free from S, f, q, i). So WLOG (apply such a permutation to a real root):
        #   cp2 = 0, anc = ():        a_01 >= every a_q;  then a_02 >= a_q for the 8 pairs meeting {0,1} in one point;
        #   cp2 = 1, anc = ((0,1),):  a_02 >= a_q for those 8 pairs (the stabiliser of {0,1} is transitive on them);
        #   then (both) a_34 >= a_35, a_45 (the remaining stabiliser contains Sym{3,4,5}).
        # Each step uses only permutations fixing everything chosen before, so the conditions hold simultaneously.
        assert (cp2==0 and tuple(anc)==()) or (cp2==1 and tuple(map(tuple,anc))==((0,1),))
        qi={q:k for k,q in enumerate(Q)}
        def A(q): return [(('z',qi[q],t),t) for t in range(n2+1)]
        def ge(q1,q2): row(('SB',q1,q2),A(q2)+[(k,-v) for k,v in A(q1)],None,0)   # a_q2 - a_q1 <= 0
        if cp2==0:
            for q in Q:
                if q!=(0,1): ge((0,1),q)
        one=[q for q in Q if len(set(q)&{0,1})==1]
        for q in one:
            if q!=(0,2): ge((0,2),q)
        ge((3,4),(3,5)); ge((3,4),(4,5))
    if R43:
        # Round 43 (opt-in; appended after all other rows so old certificate row indices are unchanged).
        # R9  neighbour budget. For branch i, the neighbour u_i is itself a root, so sum_{w in N3(u_i)} (p(w) - 1) = cp2(u_i) +
        #     2 cp3(u_i) <= 2 (roster: cp2 <= 2, cp3 <= 1, never both). Each p=2 vertex y of v with i in A(y) = {i,j} gives z_j
        #     (its parent in branch j) the extra parent y at u_i (base parent u_j); each x in N4(v) has f_x(i) parents at u_i
        #     (its N3(v)-neighbours with a parent in branch i; one each, else C4). All these are distinct parent incidences at
        #     distance 3 from u_i (girth 6), so  #{a : i in A_a} + sum_c (f_c(i) - 1)^+ n_c <= 2.   (cp3 anchors are not modelled,
        #     so their contribution is omitted: weaker, still valid.)
        # R10 anchor f-floor (cp3 = 0). A class anchored at an is adjacent to y_a for a in an, and y_a contributes 1 to f on each
        #     branch of A_a, so f >= sum_{a in an} 1_{A_a} componentwise; classes violating it are empty.
        for i in B:
            na=sum(1 for a in range(cp2) if i in anc[a])
            co=[(('n',ci),cl[3][cl[2].index(i)]-1) for ci,cl in enumerate(cls) if i in cl[2] and cl[3][cl[2].index(i)]>1]
            row(('R9',i),co,None,2-na)
        if cp3==0:
            for ci,cl in enumerate(cls):
                fl={}
                for a in cl[4]:
                    for j in anc[a]: fl[j]=fl.get(j,0)+1
                if any((cl[3][cl[2].index(j)] if j in cl[2] else 0)<v for j,v in fl.items()): row(('R10',ci),[(('n',ci),1)],0,0)
        # (appended last so R9/R10-only certificates keep their row indices)
        # R12 budget at an anchor vertex y_a (A_a = {b,c}), Lemma 43.3: P(y_a) >= 1 + sum_{x ~ y_a, x in N4} sum_{t in A_a} (f_x(t) - 1)
        #     (v has parents u_b, u_c in N2(y_a); each other N3(v)-neighbour y'' of x with parent z'' in B_t gives z'' the extra
        #     parent y'' at y_a), and P(y_a) <= 2.  Classes adjacent to y_a are exactly those with a in an.
        for a in (range(cp2) if R43>=2 else []):
            co=[(('n',ci),sum(cl[3][cl[2].index(t)]-1 for t in anc[a])) for ci,cl in enumerate(cls) if a in cl[4]]
            row(('R12',a),[q for q in co if q[1]],None,1)
    if R43>=3:
        # R13 (round 44; board _39 family, budget at x in N4(v)). For x in class c: with F_i(x) = sum_{w in N(x) cap N4(v)} f_w(i),
        # the paths x-w-b-t (b in N(w) cap N3(v), t in N(b) cap B_i) are distinct 3-geodesics to targets t outside
        # Z = N(N(x) cap N3(v)) cap N2(v) (else a 5-cycle), and |B_i \ Z| = 5 - f_x(i). So x has >= (F_i + f_x(i) - 5)^+ extra
        # parents in branch-i targets, disjoint from its u_i collisions:  sum_i (f_x(i)-1)^+ + sum_i (F_i(x)+f_x(i)-5)^+ <= P(x) <= 2.
        # Summed over the class (convexity): g_{c,i} >= sum_{x in c} F_i(x) + n_c (f_c(i) - 5), g >= 0,
        #   sum_i g_{c,i} <= (2 - sum_i (f_c(i)-1)^+) n_c,   sum_{x in c} F_i(x) = sum_{c'} e[c,c'] f_{c'}(i) (loop twice).
        def fci(cl,i): return cl[3][cl[2].index(i)] if i in cl[2] else 0
        for ci,cl in enumerate(cls):
            ex=sum(max(0,f-1) for f in cl[3])
            for i in B:
                co=[(('g',ci,i),1),(('n',ci),-(fci(cl,i)-5))]
                for k_,v_ in inc[ci]:
                    oth=k_[2] if k_[1]==ci else k_[1]
                    co.append((k_,-(v_*fci(cls[oth],i)) if oth!=ci else -(2*fci(cl,i))))
                row(('R13a',ci,i),[(k_,-v_) for k_,v_ in co],None,0)   # written as <= 0 (the model's row form)
            row(('R13b',ci),[(('g',ci,i),1) for i in B]+[(('n',ci),ex-2)],None,0)
    # Finite upper bounds. n, e, z bounds are implied by R1 / R4+R1 / R8z and nonnegativity. The l bound is NOT implied by
    # the rows: it is the per-branch bound l_i <= cp2 + 2cp3 + e used by gen27 (round 27; agy ANSWER_37 Q2 calls it SOUND per
    # root under girth 6 and p <= 3). Not re-derived in round 37: listed as a trusted model fact.
    cnt={ti:c for ti,(t,c) in enumerate(T)}
    ub=[]
    for k in keys:
        if k[0]=='n': ub.append(cnt[cls[k[1]][0]])                        # R1
        elif k[0]=='e':                                                    # R4 at either end
            i,j=k[1],k[2]; ub.append(min((6-cls[i][1][1])*cnt[cls[i][0]],(6-cls[j][1][1])*cnt[cls[j][0]]))
        elif k[0]=='l': ub.append(cp2+2*cp3+ee)
        elif k[0]=='g': ub.append(2*cnt[cls[k[1]][0]])                      # R13b + R1
        else: ub.append(1)                                                 # R8z
    return keys,rows,ub,cls
def anchor_reps(cp2):
    """Representatives of anchor tuples (A_0..A_{cp2-1}) under S6, plus for every tuple a permutation mapping it to its rep."""
    perms=list(itertools.permutations(B))
    def img(anc,pm): return tuple(tuple(sorted((pm[x],pm[y]))) for x,y in anc)
    reps={}; cover={}
    for anc in itertools.product(Q,repeat=cp2):
        best=min((img(anc,pm),pm) for pm in perms)
        reps[best[0]]=1; cover[anc]=best
    return sorted(reps),cover
