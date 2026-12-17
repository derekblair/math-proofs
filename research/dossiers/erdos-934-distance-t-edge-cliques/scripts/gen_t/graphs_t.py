# extra instances for general-t audits: generalized quadrangles (incidence graphs), cycle blow-ups C_{2t+1}[s], odd graphs.
import itertools, networkx as nx, sys
sys.path.insert(0,'..')
import graphs as g
def from_nx(G):
    G=nx.convert_node_labels_to_integers(G); adj=[set() for _ in range(G.number_of_nodes())]
    for a,b in G.edges(): adj[a].add(b); adj[b].add(a)
    return adj
def tutte_coxeter():  # GQ(2,2) incidence graph, 30 vertices, cubic, girth 8
    return from_nx(nx.LCF_graph(30,[-13,-9,7,-7,9,13],5))
def gq_w(q):  # symplectic GQ W(q), q prime: incidence graph of points/lines of PG(3,q) totally isotropic
    vecs=[]
    for v in itertools.product(range(q),repeat=4):
        if any(v):
            f=next(x for x in v if x); inv=pow(f,q-2,q)
            if tuple((x*inv)%q for x in v)==v: vecs.append(v)
    idx={v:i for i,v in enumerate(vecs)}
    def norm(v):
        f=next(x for x in v if x); inv=pow(f,q-2,q); return tuple((x*inv)%q for x in v)
    om=lambda x,y:(x[0]*y[1]-x[1]*y[0]+x[2]*y[3]-x[3]*y[2])%q
    lines=set()
    for a in range(len(vecs)):
        for b in range(a+1,len(vecs)):
            x,y=vecs[a],vecs[b]
            if om(x,y)==0:
                pts=frozenset(idx[norm(tuple((s*x[i]+u*y[i])%q for i in range(4)))] for s in range(q) for u in range(q) if (s,u)!=(0,0))
                lines.add(pts)
    lines=sorted(lines,key=sorted); P=len(vecs)
    adj=[set() for _ in range(P+len(lines))]
    for k,L in enumerate(lines):
        for p in L: adj[p].add(P+k); adj[P+k].add(p)
    return adj
def cycle_blowup(L,s):
    adj=[set() for _ in range(L*s)]
    for i in range(L):
        for a in range(s):
            for b in range(s):
                x=i*s+a; y=((i+1)%L)*s+b; adj[x].add(y); adj[y].add(x)
    return adj
if __name__=='__main__':
    for name,adj,t in [('TutteCoxeter',tutte_coxeter(),4),('W(3)',gq_w(3),4),('C9[1]',cycle_blowup(9,1),4),('C9[3]',cycle_blowup(9,3),4),('O5',g.kneser(9,4),4),('O4',g.kneser(7,3),4),('C11[2]',cycle_blowup(11,2),5)]:
        E=g.edges_of(adj); D=max(len(a) for a in adj)
        print(name,'n',len(adj),'Delta',D,'edges',len(E),'tclique(t=%d)'%t,g.is_tclique(adj,E,t),'(3/2)D^t',1.5*D**t)
