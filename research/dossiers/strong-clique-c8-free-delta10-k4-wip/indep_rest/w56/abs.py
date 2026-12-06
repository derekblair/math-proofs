import itertools, sys, collections
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
def graphs_on(u):
    return [g for g in graph_atlas_g() if g.number_of_nodes()==u]
def cycles(u,Fset):
    """all cycles (as vertex tuples) in K_u of weight exactly 8; return list of F-edge lists"""
    out=[]
    for k in range(3,u+1):
        for vs in itertools.combinations(range(u),k):
            first=vs[0]
            for perm in itertools.permutations(vs[1:]):
                if perm[0]>perm[-1]: continue
                cyc=(first,)+perm
                es=[tuple(sorted((cyc[i],cyc[(i+1)%k]))) for i in range(k)]
                f=[e for e in es if e in Fset]
                if k+len(f)==8: out.append(f)
    return out
def closed(n,cyc_list):
    for f in cyc_list:
        r=sorted(max(0,min(n[a],n[b])-2) for a,b in f)
        if all(r[i]>=i+1 for i in range(len(r))): return True
    return False
def bad_vectors(G,u,eout):
    e=G.number_of_edges(); need=50-e-eout
    cap=[10-G.degree(v) for v in range(u)]
    if need>sum(cap): return cap,need,None
    Fset={p for p in itertools.combinations(range(u),2) if not G.has_edge(*p)}
    cl=cycles(u,Fset)
    out=[]
    def rec(i,left,cur):
        if i==u-1:
            if 0<=left<=cap[i]:
                n=cur+[left]
                if not closed(n,cl): out.append(tuple(n))
            return
        rest=sum(cap[i+1:])
        for x in range(max(0,left-rest),min(cap[i],left)+1):
            rec(i+1,left-x,cur+[x])
    rec(0,need,[])
    return cap,need,out
def orbits(G,u,vecs):
    auts=[p for p in itertools.permutations(range(u)) if all(G.has_edge(p[a],p[b])==G.has_edge(a,b) for a,b in itertools.combinations(range(u),2))]
    seen=set(); reps=[]
    for v in vecs:
        if v in seen: continue
        reps.append(v)
        for p in auts: seen.add(tuple(v[p[i]] for i in range(u)))
    return reps
if __name__=="__main__":
    u=int(sys.argv[1]); emax=int(sys.argv[2])
    gs=graphs_on(u)
    print("graphs on",u,len(gs))
    for eo in range(0,emax+1):
        tot=0; orb=0; lst=[]
        for G in gs:
            cap,need,bad=bad_vectors(G,u,eo)
            if bad:
                tot+=len(bad); r=orbits(G,u,bad); orb+=len(r)
                for v in r: lst.append((sorted(G.edges()),v))
        print("u=%d e_out=%d: bad vectors %d, up to Aut(G[U]) %d"%(u,eo,tot,orb))
        if 0<orb<=12:
            for l in lst: print("   ",l)
