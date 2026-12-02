# Native, Neon review pending.
# Generalised type-count CP-SAT relaxation for cells (|U|,T) with T <= 2 at Delta=D.
# Core = U (u vertices, G[U] = K_u - F fixed) ∪ Q (q vertices of the non-trivial components of H-U, with fixed
# C-graph CQ).  External vertices W (singleton components of H-U, C-edges only to U) are counted by type (S,T):
# S ⊆ core = G-nbrs in core, T ⊆ S ∩ U = C-nbrs, T ≠ ∅.  W.l.o.g. G = G[V(C)].
# Necessary conditions encoded (UNSAT => no configuration with |C| >= target):
#  degrees <= D on core; |C| >= target; every pair of disjoint C-edges joined by a G-edge (exact for core/core and
#  core/ext pairs; for ext/ext F-pairs only min(|A_xy|,|B_xy|) <= 2, A_xy = {a: x in T_a, y notin S_a});
#  no C8 whose external vertices are pairwise non-consecutive ("connector cycles"), via Hall on type counts.
import itertools, sys, json, time
from ortools.sat.python import cp_model
def run(u, F, q=0, CQ=(), D=10, target=None, nmin=None, timeout=600, workers=4, maxconn=8, skipk=(), skip=()):
    target = target if target is not None else 7*(D-3)+1
    U=list(range(u)); Q=list(range(u,u+q)); core=U+Q
    Fs=set(tuple(sorted(e)) for e in F); CQs=set(tuple(sorted(e)) for e in CQ)
    m=cp_model.CpModel()
    gv={}; cv={}
    TRUE=m.NewConstant(1); FALSE=m.NewConstant(0)
    for a,b in itertools.combinations(core,2):
        if a<u and b<u:
            gv[(a,b)] = TRUE if (a,b) not in Fs else FALSE
            cv[(a,b)] = m.NewBoolVar('') if (a,b) not in Fs else FALSE
        elif a<u:
            gv[(a,b)]=m.NewBoolVar(''); cv[(a,b)]=m.NewBoolVar(''); m.AddImplication(cv[(a,b)],gv[(a,b)])
        else:
            if (a,b) in CQs: gv[(a,b)]=TRUE; cv[(a,b)]=TRUE
            else: gv[(a,b)]=m.NewBoolVar(''); cv[(a,b)]=FALSE
    def G(a,b): return gv[(min(a,b),max(a,b))]
    def Cc(a,b): return cv[(min(a,b),max(a,b))]
    isT=lambda l: l is TRUE
    isF=lambda l: l is FALSE
    subsets=[frozenset(s) for r in range(1,len(core)+1) for s in itertools.combinations(core,r)]
    usub=[frozenset(s) for r in range(1,u+1) for s in itertools.combinations(U,r)]
    types=[(S,T) for S in subsets for T in usub if T<=S]
    t={ty:m.NewIntVar(0,D,'') for ty in types}
    y={S:m.NewIntVar(0,D,'') for S in subsets}
    for S in subsets: m.Add(y[S]==sum(t[(S,T)] for T in usub if T<=S))
    for v in core:
        m.Add(sum(G(v,w) for w in core if w!=v)+sum(y[S] for S in subsets if v in S)<=D)
    nx=[sum(t[ty] for ty in types if x in ty[1]) for x in U]
    if nmin:
        for x in U: m.Add(nx[x]+sum(Cc(x,p) for p in Q)>=nmin[x])
    coreC=[e for e in itertools.combinations(core,2) if not isF(cv[e])]
    m.Add(sum(cv[e] for e in coreC)+sum(len(ty[1])*t[ty] for ty in types)>=target)
    # core/core strong clique
    for e,f in (itertools.combinations(coreC,2) if 'corecore' not in skip else []):
        if set(e)&set(f): continue
        lits=[G(a,b) for a in e for b in f]
        if any(isT(l) for l in lits): continue
        m.AddBoolOr([cv[e].Not(),cv[f].Not()]+[l for l in lits if not isF(l)])
    # core/ext: C-edge e=(a,b) in core, ext C-edge (z,w), z in U \ e: need G(a,z) or G(b,z) or w~a or w~b
    for e in (coreC if 'coreext' not in skip else []):
        a,b=e
        for z in U:
            if z in e: continue
            la,lb=G(a,z),G(b,z)
            if isT(la) or isT(lb): continue
            bad=[t[ty] for ty in types if z in ty[1] and a not in ty[0] and b not in ty[0]]
            enf=[cv[e]]+[l.Not() for l in (la,lb) if not isF(l)]
            enf=[x for x in enf if not isT(x)]
            m.Add(sum(bad)==0).OnlyEnforceIf(enf)
    # ext/ext sharp for F-pairs
    for x,z in (itertools.combinations(U,2) if 'sharp' not in skip else []):
        if not isF(G(x,z)): continue
        A=sum(t[ty] for ty in types if x in ty[1] and z not in ty[0])
        B=sum(t[ty] for ty in types if z in ty[1] and x not in ty[0])
        bb=m.NewBoolVar(''); m.Add(A<=2).OnlyEnforceIf(bb); m.Add(B<=2).OnlyEnforceIf(bb.Not())
    # connector cycles
    serve={}
    for a,b in itertools.combinations(core,2): serve[(a,b)]=[S for S in subsets if a in S and b in S]
    ucache={}
    def ulit(M):
        if M in ucache: return ucache[M]
        Ss=set()
        for p in set(M): Ss.update(serve[p])
        bl=m.NewBoolVar(''); m.Add(sum(y[S] for S in Ss)<=len(M)-1).OnlyEnforceIf(bl); ucache[M]=bl; return bl
    npat=0
    for k in range(4,9):
        j=8-k
        if k>len(core): break
        if j>maxconn: continue
        if k in skipk: continue
        for verts in itertools.permutations(core,k):
            if verts[0]!=min(verts) or verts[1]>verts[-1]: continue
            es=[tuple(sorted((verts[i],verts[(i+1)%k]))) for i in range(k)]
            for conn in itertools.combinations(range(k),j):
                direct=[gv[es[i]] for i in range(k) if i not in conn]
                if any(isF(l) for l in direct): continue
                cl=[l.Not() for l in direct if not isT(l)]
                L=[es[i] for i in conn]
                lits=set()
                for r in range(1,j+1):
                    for I in itertools.combinations(range(j),r):
                        lits.add(ulit(tuple(sorted(L[i] for i in I))))
                cl+=list(lits)
                if not cl: return {'status':'CORE_HAS_C8'}
                m.AddBoolOr(cl); npat+=1
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=timeout; s.parameters.num_workers=workers
    t0=time.time(); st=s.Solve(m)
    res={'status':s.StatusName(st),'patterns':npat,'time':round(time.time()-t0,1)}
    if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        res['coreC']=[e for e in coreC if s.Value(cv[e])]
        res['coreG']=[e for e in gv if s.Value(gv[e])]
        res['types']=[[sorted(S),sorted(T),s.Value(t[(S,T)])] for (S,T) in types if s.Value(t[(S,T)])>0]
    return res
