# Type-count CP-SAT relaxation of cell (7,0): U = 7 vertices, F = non-edges of G[U] fixed.
# External vertices are counted by type (S,T): S = G-nbrs in U, T ⊆ S = C-nbrs in U (T nonempty).
# Necessary conditions encoded (sound relaxation; UNSAT => no counterexample with this F):
#  deg_G(x) <= D for x in U; |C| >= target; strong clique: inside/inside, cover (inside/ext),
#  ext/ext F-pairs: min(|A_xy|,|B_xy|) <= 2 (K_{3,3}+x,y gives C8) with A_xy={a: x in T_a, y notin S_a};
#  no "connector" C8 (cycle through U where consecutive U-vertices are G-adjacent or joined by a distinct
#  external vertex), via Hall's condition on type counts.
import itertools, sys, json, time
from ortools.sat.python import cp_model
def run(F, D=10, target=None, nmin=None, timeout=600, workers=4, verbose=False):
    target = target if target is not None else 7*(D-3)+1
    U=range(7); Fs=set(tuple(sorted(e)) for e in F)
    G=lambda a,b: (min(a,b),max(a,b)) not in Fs
    Gedges=[e for e in itertools.combinations(U,2) if G(*e)]
    degU=[sum(1 for y in U if y!=x and G(x,y)) for x in U]
    m=cp_model.CpModel()
    cin={e:m.NewBoolVar(f"c{e}") for e in Gedges}
    subsets=[frozenset(s) for r in range(1,8) for s in itertools.combinations(U,r)]
    types=[(S,T) for S in subsets for T in subsets if T<=S]
    t={ty:m.NewIntVar(0,D,f"t{sorted(ty[0])}{sorted(ty[1])}") for ty in types}
    y={S:m.NewIntVar(0,D,f"y{sorted(S)}") for S in subsets}
    for S in subsets: m.Add(y[S]==sum(t[(S,T)] for T in subsets if T<=S))
    for x in U: m.Add(degU[x]+sum(y[S] for S in subsets if x in S)<=D)
    nx=[sum(t[ty] for ty in types if x in ty[1]) for x in U]
    if nmin:
        for x in U: m.Add(nx[x]>=nmin[x])
    m.Add(sum(cin.values())+sum(len(ty[1])*t[ty] for ty in types)>=target)
    # inside/inside
    for e,f in itertools.combinations(Gedges,2):
        if set(e)&set(f): continue
        if not any(G(a,b) for a in e for b in f): m.AddBoolOr([cin[e].Not(),cin[f].Not()])
    # cover
    for e in Gedges:
        x,yy=e
        for z in U:
            if z in e or G(z,x) or G(z,yy): continue
            bad=[t[ty] for ty in types if z in ty[1] and x not in ty[0] and yy not in ty[0]]
            for v in bad: m.Add(v==0).OnlyEnforceIf(cin[e])
    # ext/ext sharp
    for x,yy in itertools.permutations(U,2):
        if x>yy or G(x,yy): continue
        A=sum(t[ty] for ty in types if x in ty[1] and yy not in ty[0])
        B=sum(t[ty] for ty in types if yy in ty[1] and x not in ty[0])
        b=m.NewBoolVar(""); m.Add(A<=2).OnlyEnforceIf(b); m.Add(B<=2).OnlyEnforceIf(b.Not())
    # connector cycles
    pairs=list(itertools.combinations(U,2))
    serve={p:[S for S in subsets if p[0] in S and p[1] in S] for p in pairs}
    ucache={}
    def ulit(M):  # M: sorted tuple of pairs (multiset) ; literal meaning union(set(M)) <= len(M)-1
        if M in ucache: return ucache[M]
        Ss=set()
        for p in set(M): Ss.update(serve[p])
        b=m.NewBoolVar("")
        m.Add(sum(y[S] for S in Ss)<=len(M)-1).OnlyEnforceIf(b)
        ucache[M]=b; return b
    npat=0
    for k in range(4,8):
        j=8-k
        for verts in itertools.permutations(U,k):
            if verts[0]!=min(verts) or verts[1]>verts[-1]: continue
            es=[tuple(sorted((verts[i],verts[(i+1)%k]))) for i in range(k)]
            for conn in itertools.combinations(range(k),j):
                if any(not G(*es[i]) for i in range(k) if i not in conn): continue
                L=[es[i] for i in conn]
                lits=set()
                for r in range(1,j+1):
                    for I in itertools.combinations(range(j),r):
                        lits.add(ulit(tuple(sorted(L[i] for i in I))))
                m.AddBoolOr(list(lits)); npat+=1
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=timeout; s.parameters.num_workers=workers
    t0=time.time(); st=s.Solve(m)
    res={'status':s.StatusName(st),'patterns':npat,'time':round(time.time()-t0,1)}
    if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        res['cin']=[e for e in Gedges if s.Value(cin[e])]
        res['types']=[[sorted(S),sorted(T),s.Value(t[(S,T)])] for (S,T) in types if s.Value(t[(S,T)])>0]
    return res
if __name__=='__main__':
    F=[tuple(e) for e in json.loads(sys.argv[1])]; D=int(sys.argv[2])
    tg=int(sys.argv[3]) if len(sys.argv)>3 else None
    print(json.dumps(run(F,D,tg)))
