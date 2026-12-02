# typecp (cell (7,0)) with one assumption literal per constraint instance; extracts and shrinks an infeasibility core.
# Used only as a SEARCH tool for hand lemmas (native, Neon review pending).
import itertools, sys, json, time
from ortools.sat.python import cp_model
def build(F, D=10, target=50, nmin=None, drop=frozenset()):
    U=range(7); Fs=set(tuple(sorted(e)) for e in F)
    G=lambda a,b: (min(a,b),max(a,b)) not in Fs
    Gedges=[e for e in itertools.combinations(U,2) if G(*e)]
    degU=[sum(1 for y in U if y!=x and G(x,y)) for x in U]
    m=cp_model.CpModel(); A={}
    def grp(name):
        if name in drop: return None
        if name not in A: A[name]=m.NewBoolVar(str(name))
        return A[name]
    cin={e:m.NewBoolVar(f"c{e}") for e in Gedges}
    subsets=[frozenset(s) for r in range(1,8) for s in itertools.combinations(U,r)]
    types=[(S,T) for S in subsets for T in subsets if T<=S]
    t={ty:m.NewIntVar(0,D,"") for ty in types}
    y={S:m.NewIntVar(0,D,"") for S in subsets}
    for S in subsets: m.Add(y[S]==sum(t[(S,T)] for T in subsets if T<=S))
    def enf(c,name,extra=()):
        g=grp(name)
        if g is None: m.Proto().constraints.pop(); return
        c.OnlyEnforceIf([g]+list(extra))
    for x in U: enf(m.Add(degU[x]+sum(y[S] for S in subsets if x in S)<=D),('deg',x))
    nx=[sum(t[ty] for ty in types if x in ty[1]) for x in U]
    if nmin:
        for x in U: enf(m.Add(nx[x]>=nmin[x]),('nmin',x))
    enf(m.Add(sum(cin.values())+sum(len(ty[1])*t[ty] for ty in types)>=target),('target',))
    for e,f in itertools.combinations(Gedges,2):
        if set(e)&set(f): continue
        if not any(G(a,b) for a in e for b in f):
            g=grp(('inside',e,f))
            if g is not None: m.AddBoolOr([cin[e].Not(),cin[f].Not(),g.Not()])
    for e in Gedges:
        x,yy=e
        for z in U:
            if z in e or G(z,x) or G(z,yy): continue
            for ty in types:
                if z in ty[1] and x not in ty[0] and yy not in ty[0]:
                    enf(m.Add(t[ty]==0),('cover',e,z),[cin[e]])
    for x,yy in itertools.combinations(U,2):
        if G(x,yy): continue
        Ax=sum(t[ty] for ty in types if x in ty[1] and yy not in ty[0])
        Bx=sum(t[ty] for ty in types if yy in ty[1] and x not in ty[0])
        b=m.NewBoolVar(""); enf(m.Add(Ax<=2),('sharp',x,yy),[b]); enf(m.Add(Bx<=2),('sharp',x,yy),[b.Not()])
    pairs=list(itertools.combinations(U,2))
    serve={p:[S for S in subsets if p[0] in S and p[1] in S] for p in pairs}
    ucache={}
    def ulit(M):
        if M in ucache: return ucache[M]
        Ss=set()
        for p in set(M): Ss.update(serve[p])
        b=m.NewBoolVar(""); m.Add(sum(y[S] for S in Ss)<=len(M)-1).OnlyEnforceIf(b); ucache[M]=b; return b
    for k in range(4,8):
        j=8-k
        for verts in itertools.permutations(U,k):
            if verts[0]!=min(verts) or verts[1]>verts[-1]: continue
            es=[tuple(sorted((verts[i],verts[(i+1)%k]))) for i in range(k)]
            for conn in itertools.combinations(range(k),j):
                if any(not G(*es[i]) for i in range(k) if i not in conn): continue
                g=grp(('conn',verts,conn))
                if g is None: continue
                L=[es[i] for i in conn]; lits=set()
                for r in range(1,j+1):
                    for I in itertools.combinations(range(j),r): lits.add(ulit(tuple(sorted(L[i] for i in I))))
                m.AddBoolOr(list(lits)+[g.Not()])
    return m,A
def solve(m,A,assume,tl=600,workers=4):
    m.ClearAssumptions(); m.AddAssumptions([A[a] for a in assume])
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=workers
    st=s.Solve(m); core=None
    if st==cp_model.INFEASIBLE:
        idx={A[a].Index():a for a in assume}
        core=[idx[i] for i in s.SufficientAssumptionsForInfeasibility() if i in idx]
    return s.StatusName(st),core
def shrink(F,nmin,log):
    m,A=build(F,nmin=nmin); names=list(A)
    st,core=solve(m,A,names,tl=900); log(f'full {st} core {len(core) if core else None}')
    if st!='INFEASIBLE': return st,None
    # re-solve on the core repeatedly until stable, then deletion-minimize the connector part
    while True:
        st2,c2=solve(m,A,core,tl=900)
        if st2!='INFEASIBLE' or len(c2)>=len(core): break
        core=c2; log(f'core {len(core)}')
    keep=list(core)
    for a in sorted(core,key=lambda a:(a[0]!='conn',str(a)),reverse=False):
        trial=[b for b in keep if b!=a]
        st3,c3=solve(m,A,trial,tl=120)
        if st3=='INFEASIBLE': keep=[b for b in c3] if c3 else trial; log(f'drop {a} -> {len(keep)}')
    return 'INFEASIBLE',keep
if __name__=='__main__':
    i=int(sys.argv[1]); B=json.load(open('bad13.json')); F,n=B[i]
    out=open(f'core70_{i}.log','w')
    def log(s): out.write(time.strftime('%H:%M:%S ')+s+'\n'); out.flush()
    st,keep=shrink([tuple(e) for e in F],n,log)
    json.dump({'i':i,'F':F,'n':n,'status':st,'core':[list(map(lambda z: list(z) if isinstance(z,tuple) else z,a)) for a in keep] if keep else None},open(f'core70_{i}.json','w'))
    log('DONE')
