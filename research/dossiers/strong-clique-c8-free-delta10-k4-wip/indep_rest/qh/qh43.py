import itertools, json, sys
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
# ---- abstraction for |U|=4 ----
V4=range(4)
pairs4=list(itertools.combinations(V4,2))
def canon4(edges):
    best=None
    for p in itertools.permutations(V4):
        s=tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in edges))
        if best is None or s<best: best=s
    return best
graphs4=sorted({canon4(c) for k in range(7) for c in itertools.combinations(pairs4,k)})
assert len(graphs4)==11
cycles4=[(0,1,2,3),(0,1,3,2),(0,2,1,3)]
def closed(n,Fset):
    for c in cycles4:
        es=[tuple(sorted((c[i],c[(i+1)%4]))) for i in range(4)]
        if all(e in Fset for e in es):
            r=sorted(max(0,min(n[a],n[b])-2) for a,b in es)
            if all(r[i]>=i+1 for i in range(4)): return True
    return False
def bad_vectors(G,eout):
    e=len(G); need=50-eout-e
    deg=[sum(1 for ed in G if v in ed) for v in V4]
    cap=[10-d for d in deg]
    Fset={p for p in pairs4 if p not in set(G)}
    out=[]
    if need>sum(cap): return cap,need,None   # no vector at all
    def rec(i,left,cur):
        if i==3:
            if 0<=left<=cap[3]:
                n=cur+[left]
                if not closed(n,Fset): out.append(tuple(n))
            return
        for x in range(0,min(cap[i],left)+1):
            rec(i+1,left-x,cur+[x])
    rec(0,need,[])
    return cap,need,out
# ---- Q side ----
def paths_tables(adj,N):
    P7=[[False]*N for _ in range(N)]; P6=[[False]*N for _ in range(N)]
    def dfs(path,mask):
        u=path[-1]
        L=len(path)
        if L==6: P6[path[0]][u]=P6[u][path[0]]=True
        if L==7: P7[path[0]][u]=P7[u][path[0]]=True; return
        for w in adj[u]:
            if not mask>>w&1: dfs(path+[w],mask|1<<w)
    for s in range(N): dfs([s],1<<s)
    return P7,P6
def Qinfo(G):
    N=G.number_of_nodes(); adj=[list(G[v]) for v in range(N)]
    P7,P6=paths_tables(adj,N)
    edges=list(G.edges())
    free=[]
    for m in range(1<<N):
        vs=[v for v in range(N) if m>>v&1]
        if all(not P7[a][b] for a,b in itertools.combinations(vs,2)): free.append(m)
    A=max(bin(m).count('1') for m in free)
    cover=lambda m:all((m>>a&1) or (m>>b&1) for a,b in edges)
    adm=[]
    for S in free:
        for T in free:
            if S>T: continue
            if not cover(S|T): continue
            sv=[v for v in range(N) if S>>v&1]; tv=[v for v in range(N) if T>>v&1]
            if any(P6[p][q] for p in sv for q in tv if p!=q): continue
            adm.append((S,T))
    return A,adm
if __name__=="__main__":
    import re
    gs=[nx.from_graph6_bytes(l.strip().encode()) for l in open(sys.argv[1])]
    tot=0; closedq=0; res={}
    Mreq={}
    badcache={}
    for G in gs:
        N=G.number_of_nodes(); e=G.number_of_edges()
        A,adm=Qinfo(G)
        for g4 in graphs4:
            key=(g4,e)
            if key not in badcache: badcache[key]=bad_vectors(list(g4),e)
            cap,need,bad=badcache[key]
            if bad is None or not bad: continue   # no job / closed by abstraction alone
            tot+=1
            qhclosed = (not adm) and all(max(m)>A for m in bad)
            closedq+=qhclosed
            res.setdefault(e,[0,0]); res[e][0]+=1; res[e][1]+=qhclosed
    print("jobs (with >=1 abstraction-bad vector):",tot,"QH-closed:",closedq,"open:",tot-closedq)
    print("by e:",res)
    for e in range(12,18):
        mm=[min(max(m) for m in badcache[(g,e)][2]) for g in graphs4 if (g,e) in badcache and badcache[(g,e)][2]]
        print("e",e,"Mreq",min(mm) if mm else None)
