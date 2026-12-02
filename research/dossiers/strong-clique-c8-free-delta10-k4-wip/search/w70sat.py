# Exact SAT model for cell (7,0) at Delta=D with fixed F (non-edges of G[U]) and minimal n vector nmin.
# Vertices: U=0..6, pool W=7..7+R-1 (unused pool vertices allowed). G restricted to V(C) w.l.o.g.
# C: strong clique, every C-edge meets U (T=0 <=> U is a vertex cover of C), deg_G<=D, G C8-free (lazy),
# n_x := #C-nbrs of x in W >= nmin[x], and |C| >= target. SAT => verified counterexample candidate.
# UNSAT is exact for |W|<=R (only relaxation: pool size).
import itertools, sys, time, json
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical153
def run(F, nmin, D=10, R=20, target=None, maxit=200000, verbose=False, symbreak=True, connector_only=False):
    target = target if target is not None else 7*(D-3)+1
    U=list(range(7)); W=list(range(7,7+R)); V=U+W
    pool=IDPool(); cl=[]
    Fs=set(tuple(sorted(e)) for e in F)
    def g(a,b):
        e=(min(a,b),max(a,b))
        if e[0]<7 and e[1]<7: return e not in Fs
        return pool.id(('g',e))
    def c(a,b):
        e=(min(a,b),max(a,b))
        return pool.id(('c',e))
    Cand=[]  # candidate C-edges
    for a,b in itertools.combinations(U,2):
        if (a,b) not in Fs: Cand.append((a,b))
    for x in U:
        for w in W: Cand.append((x,w))
    for e in Cand:
        ge=g(*e)
        if ge is not True: cl.append([-c(*e), ge])
    # n_x lower bounds
    for x in U:
        if nmin[x]>0:
            cl+=CardEnc.atleast([c(x,w) for w in W],bound=nmin[x],vpool=pool,encoding=EncType.seqcounter).clauses
    # |C| >= target
    cl+=CardEnc.atleast([c(*e) for e in Cand],bound=target,vpool=pool,encoding=EncType.totalizer).clauses
    # degrees
    for v in V:
        lits=[]; const=0
        for w in V:
            if w==v: continue
            l=g(v,w)
            if l is True: const+=1
            elif l is False: pass
            else: lits.append(l)
        if const>D: return ('degfail',)
        if len(lits)>D-const:
            cl+=CardEnc.atmost(lits,bound=D-const,vpool=pool,encoding=EncType.seqcounter).clauses
    # strong clique
    for e,f in itertools.combinations(Cand,2):
        if set(e)&set(f): continue
        conn=[]; sat=False
        for a in e:
            for b in f:
                l=g(a,b)
                if l is True: sat=True; break
                elif l is False: pass
                else: conn.append(l)
            if sat: break
        if sat: continue
        cl.append(conn+[-c(*e),-c(*f)])
    # pool vertices used only if they have a C-edge; unused have no G-edges (wlog) ; symmetry: used vertices first
    for w in W:
        u=pool.id(('u',w))
        cl.append([-u]+[c(x,w) for x in U])
        for v in V:
            if v!=w:
                l=g(v,w); cl.append([-l,u])
    if symbreak:
        for i in range(len(W)-1):
            cl.append([-pool.id(('u',W[i+1])), pool.id(('u',W[i]))])
    s=Cadical153(bootstrap_with=cl)
    def graph(ms):
        adj={v:set() for v in V}
        for a,b in itertools.combinations(V,2):
            l=g(a,b)
            if l is True or (l is not False and l in ms): adj[a].add(b); adj[b].add(a)
        return adj
    def cycles8(adj,limit=400):
        out=[]
        def dfs(p,seen):
            if len(out)>=limit: return
            u=p[-1]
            if len(p)==8:
                if p[0] in adj[u] and p[1]<p[-1]: out.append(list(p))
                return
            for w in adj[u]:
                if connector_only and u>=7 and w>=7: continue
                if w not in seen and w>p[0]:
                    seen.add(w); p.append(w); dfs(p,seen); p.pop(); seen.discard(w)
        for s0 in V: dfs([s0],{s0})
        return out
    it=0; t0=time.time(); ncl=0
    while it<maxit:
        it+=1
        if not s.solve(): return ('UNSAT',it,ncl,round(time.time()-t0,1))
        ms=set(l for l in s.get_model() if l>0)
        adj=graph(ms)
        cyc=cycles8(adj)
        if not cyc:
            if connector_only:
                connector_only_saved=True
            C=[e for e in Cand if c(*e) in ms]
            return ('SAT',it,{'adj':{k:sorted(v) for k,v in adj.items() if v},'C':C})
        for cy in cyc:
            s.add_clause([-g(cy[i],cy[(i+1)%8]) for i in range(8) if g(cy[i],cy[(i+1)%8]) is not True]); ncl+=1
        if verbose and it%100==0: print('it',it,len(cyc),ncl,round(time.time()-t0,1),flush=True)
    return ('MAXIT',it)
if __name__=='__main__':
    F=json.loads(sys.argv[1]); n=json.loads(sys.argv[2]); D=int(sys.argv[3]); R=int(sys.argv[4])
    co=len(sys.argv)>5 and sys.argv[5]=='co'
    r=run([tuple(e) for e in F],n,D,R,verbose=True,connector_only=co)
    print(json.dumps(r))
