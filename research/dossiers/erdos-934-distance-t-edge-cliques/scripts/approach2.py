# Approach 2 (Neon multi-root sketch) exact checks.
# (1) C4 lemma at root a (t=3): 2*sum_{z in A_2} C(w(z),2) + sum_z w(z)latG(z) <= j*D'^2 - W_3   (asserted below; factor 1 vs Def, see APPROACH2_T3.md)
# (2) Witt 7-factor: |E| = 1771 = 0.5247 D^3, Delta(H')=7, clique in L(W)^3.
# (3) symbolic intersection numbers of {D,D-1,D-1;1,1,D/2}.
import random, sys, itertools, sympy as sp
import graphs as g
def rand_graph(n,Delta,p,rng):
    adj=[set() for _ in range(n)]
    pairs=[(a,b) for a in range(n) for b in range(a+1,n)]; rng.shuffle(pairs)
    for a,b in pairs:
        if rng.random()<p and len(adj[a])<Delta and len(adj[b])<Delta: adj[a].add(b); adj[b].add(a)
    return adj
def greedy_clique(adj,t,rng):
    E=list(g.edges_of(adj)); rng.shuffle(E)
    D={x:g.bfs(adj,[x]) for x in range(len(adj))}
    H=[]
    for (a,b) in E:
        if all(min(D[a][c],D[a][d],D[b][c],D[b][d])<=t-1 for (c,d) in H): H.append((a,b))
    return H
def c4_root(adj,E,a,Delta):
    Dp=Delta-1
    U={b for (x,b) in E if x==a}|{x for (x,b) in E if b==a}; j=len(U)
    D=g.bfs(adj,[a]); INF=10**9
    du={u:g.bfs(adj,[u]) for u in U}
    A={x for x in range(len(adj)) if D[x]<INF and (x==a or any(du[u][x]==D[x]-1 for u in U))}
    w={}
    for x in sorted(A,key=lambda y:D[y]):
        if x==a: continue
        w[x]=1 if D[x]==1 else sum(w[y] for y in adj[x] if y in A and D[y]==D[x]-1)
    A2=[z for z in A if D[z]==2]
    W3=sum(w[x] for x in A if D[x]==3)
    c4=sum(w[z]*(w[z]-1)//2 for z in A2)
    lat=sum(w[z]*sum(1 for y in adj[z] if y in A and D[y]==2) for z in A2)
    lhs=2*c4+lat  # lat counted from both ends: sum_z w(z)lat(z)
    rhs=j*Dp*Dp-W3
    assert lhs<=rhs,(lhs,rhs,j)
    return c4,lhs,rhs
def run_inst(name,adj,E,allroots=False):
    Delta=max(len(x) for x in adj); deg={}
    for x,y in E: deg[x]=deg.get(x,0)+1; deg[y]=deg.get(y,0)+1
    J=max(deg.values()); roots=[v for v in deg if allroots or deg[v]==J]
    res=[c4_root(adj,E,v,Delta) for v in roots]
    return len(roots),max(r[0] for r in res),min(r[2]-r[1] for r in res)
if __name__=="__main__":
    O=g.kneser(7,3); print('O4',run_inst('O4',O,g.edges_of(O),True))
    for q in (2,3,5):
        P=g.pg2_incidence(q); print('PG',q,run_inst('PG',P,g.edges_of(P),True))
    W=g.witt_truncated(); EW=g.edges_of(W); print('Witt',run_inst('W',W,EW))
    # Witt 7-factor: perfect matching + 3 two-factors via networkx (Petersen)
    import networkx as nx
    Gw=nx.Graph(list(EW)); M=nx.max_weight_matching(Gw,maxcardinality=True); assert len(M)==253
    R=Gw.copy(); R.remove_edges_from(M); assert all(d==14 for _,d in R.degree())
    # 2-factor of an even-regular graph: Euler orientation + bipartite matching
    def two_factor(Gr):
        circ=list(nx.eulerian_circuit(Gr)) if nx.is_connected(Gr) else [e for c in nx.connected_components(Gr) for e in nx.eulerian_circuit(Gr.subgraph(c))]
        B=nx.Graph(); B.add_nodes_from([('o',v) for v in Gr]+[('i',v) for v in Gr])
        B.add_edges_from((('o',x),('i',y)) for x,y in circ)
        mm=nx.bipartite.maximum_matching(B,top_nodes=[('o',v) for v in Gr])
        F=[(x[1],y[1]) for x,y in mm.items() if x[0]=='o']; assert len(F)==Gr.number_of_nodes(); return F
    F=list(M)
    for _ in range(3):
        T=two_factor(R); F+=T; R.remove_edges_from(T)
    H7={tuple(sorted(e)) for e in F}; dg={}
    for x,y in H7: dg[x]=dg.get(x,0)+1; dg[y]=dg.get(y,0)+1
    assert len(H7)==1771 and set(dg.values())=={7}
    assert g.is_tclique(W,list(H7),3)
    print('Witt 7-factor: |E|=1771 =',1771/15**3,'Delta^3; 253/450=',253/450,'(Neon used Delta/2=7.5)')
    rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1); n_inst=0; mx=0
    for it in range(400):
        adj=rand_graph(rng.randint(10,24),rng.randint(3,6),rng.uniform(.3,.9),rng)
        H=greedy_clique(adj,3,rng)
        if not H: continue
        n_inst+=1; r=run_inst('r',adj,set(H),True); mx=max(mx,r[1])
    print('random t=3 instances',n_inst,'all roots OK; max #C4 at a root',mx)
