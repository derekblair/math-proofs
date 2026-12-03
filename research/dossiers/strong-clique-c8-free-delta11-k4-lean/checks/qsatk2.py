# Q-case model for cell (5,2): U(5) with G[U]=K5-F, Q(5) with C-edges D (G[Q] >= D), pool P of R W-vertices.
# Sound relaxation of a real configuration (see PROOF §9). UNSAT => no C8-free configuration.
import itertools, sys, time
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical153
def run(F, n, D, m=2, R=None, maxit=100000, verbose=False, deg=True, onlyD=False, cq=True):
    R = R if R is not None else 5*m
    K=len(n); U=list(range(K)); Q=list(range(K,K+5)); P=list(range(K+5,K+5+R)); V=U+Q+P
    pool=IDPool(); cl=[]
    Fs=set(tuple(sorted(e)) for e in F); Ds=set(tuple(sorted((a+K,b+K))) for a,b in D)
    fixed={}
    for a,b in itertools.combinations(U,2): fixed[(a,b)] = (a,b) not in Fs
    for e in Ds: fixed[e]=True
    def g(a,b):
        e=(min(a,b),max(a,b))
        if e in fixed: return fixed[e]
        return pool.id(('g',e))
    def c(x,v): return pool.id(('c',x,v))
    for x in U:
        for v in Q+P:
            cl.append([-c(x,v), g(x,v)])
    for x in U:
        z=pool.id(('z',x))
        cqs=[c(x,q) for q in Q] if cq else []; cp=[c(x,a) for a in P]
        e1=CardEnc.atleast(cp,bound=m,vpool=pool,encoding=EncType.seqcounter)
        cl+=[[-z]+cc for cc in e1.clauses]
        e2=CardEnc.atleast(cqs+cp,bound=n[x],vpool=pool,encoding=EncType.seqcounter)
        cl+=[[z]+cc for cc in e2.clauses]
    for v in (V if deg else []):
        lits=[]; const=0
        for w in V:
            if w==v: continue
            l=g(v,w)
            if l is True: const+=1
            elif l is False: pass
            else: lits.append(l)
        if const>11: return ('degfail',)
        if len(lits)>11-const:
            cl+=CardEnc.atmost(lits,bound=11-const,vpool=pool,encoding=EncType.seqcounter).clauses
    Cedges=[((a,b),None) for (a,b) in Ds]+[((x,v),c(x,v)) for x in U for v in (Q+P if cq else P)]
    for (e,ce),(f,cf) in itertools.combinations(Cedges,2):
        if set(e)&set(f): continue
        if onlyD and ce is not None and cf is not None: continue
        conn=[]; sat=False
        for a in e:
            for b in f:
                l=g(a,b)
                if l is True: sat=True
                elif l is False: pass
                else: conn.append(l)
        if sat: continue
        cl.append(conn+[-l for l in (ce,cf) if l is not None])
    s=Cadical153(bootstrap_with=cl)
    def graph(model):
        ms=set(l for l in model if l>0)
        adj={v:set() for v in V}
        for a,b in itertools.combinations(V,2):
            l=g(a,b)
            if l is True or (l is not False and l in ms): adj[a].add(b); adj[b].add(a)
        return adj
    def cycles8(adj,limit=300):
        out=[]
        def dfs(p,seen):
            if len(out)>=limit: return
            u=p[-1]
            if len(p)==8:
                if p[0] in adj[u] and p[1]<p[-1]: out.append(list(p))
                return
            for w in adj[u]:
                if w not in seen and w>p[0]:
                    seen.add(w); p.append(w); dfs(p,seen); p.pop(); seen.discard(w)
        for s0 in V: dfs([s0],{s0})
        return out
    it=0; t0=time.time()
    while it<maxit:
        it+=1
        if not s.solve(): return ('UNSAT',it,round(time.time()-t0,1))
        adj=graph(s.get_model())
        cyc=cycles8(adj)
        if not cyc: return ('SAT',it,{k:sorted(v) for k,v in adj.items()})
        for cy in cyc:
            s.add_clause([-g(cy[i],cy[(i+1)%8]) for i in range(8) if g(cy[i],cy[(i+1)%8]) is not True])
        if verbose and it%50==0: print('it',it,len(cyc),round(time.time()-t0,1),flush=True)
    return ('MAXIT',it)
if __name__=='__main__':
    F=[(0,4),(1,4),(2,4),(3,4)]; n=(8,8,8,8,11)
    D=[e for e in itertools.combinations(range(5),2) if e not in [(0,1),(2,3)]]
    print(run(F,n,D,m=2,verbose=True))
