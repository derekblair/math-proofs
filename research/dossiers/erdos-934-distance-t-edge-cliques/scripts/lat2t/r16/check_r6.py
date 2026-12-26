# Independent exact checks of agy R6: Thm R6.1 (single-root F2 bound) and R6.2 (LP certificates, t=4, Delta=5)
from fractions import Fraction as F
import itertools, random, networkx as nx
random.seed(6)
ok_all=True
def bound61(j,D,t): return F(j)+D*sum(F(D-1)**r for r in range(1,t))+F(j,2)*(D-1)**(t-1)
# (A) table
for D in range(2,8):
    b=max(bound61(j,D,4) for j in range(1,D+1)); print("t=4 Delta",D,"R6.1 cap",b,"Delta^4",D**4,"ratio",float(b/D**4))
# (B) R6.2 certificates at t=4, Delta=5
cert={1:([0,1],F(0),F(1)),2:([0,F(1,2),1],F(1,2),F(1,2)),3:([0,F(1,5),F(4,5),1],F(2,5),F(4,5)),
      4:([0,F(1,6),F(1,2),F(5,6),1],F(1,2),F(11,18)),5:([0,F(3,26),F(4,13),F(9,13),F(23,26),1],F(6,13),F(9,13))}
for j,(y,al,ga) in cert.items():
    y=[F(v) for v in y]
    c1= y[0]==0 and all(y[k]<=y[k+1] for k in range(j)) and all(y[k]+y[j-k]==1 for k in range(j+1)) and ga<=1 and all(0<=v<=1 for v in y)
    c2= all(y[k]*(j-m) <= al*k+ga*max(0,k-m) for k in range(1,j+1) for m in range(0,j+1))
    val=j+420+64*j*al
    print("j",j,"cert ok",c1 and c2,"bound",val,int(val))
    ok_all &= c1 and c2
# (C) R6.1 weights y_k: properties (1)-(3) for j=1..40
for j in range(1,41):
    y=[F(k,2*(j-k)) if k<=j//2 else 1-F(j-k,2*k) for k in range(j+1)]
    c=(y[0]==0 and y[j]==1 and all(y[k]<=y[k+1] for k in range(j)) and all(y[k]+y[j-k]==1 for k in range(j+1))
       and all(y[k]*(j-k)<=F(k,2) for k in range(1,j+1))
       and all(y[k]*(j-m)<=F(k,2)+max(0,k-m) for k in range(1,j+1) for m in range(j+1)))
    ok_all&=c
print("weights ok j<=40:",ok_all)
# (D) brute force: random small graphs, all maximal cliques of L(G)^t, check |E| <= bound61(Delta(H), Delta(G), t)
viol=0; ncl=0; tight=0
def check(G,t):
    global viol,ncl,tight
    if G.number_of_edges()==0: return
    D=max(d for _,d in G.degree())
    L=nx.line_graph(G); Lt=nx.power(L,t) if L.number_of_nodes()>1 else L
    for C in nx.find_cliques(Lt):
        H=nx.Graph(); H.add_edges_from(C); j=max(d for _,d in H.degree())
        b=bound61(j,D,t); ncl+=1
        if len(C)>b: viol+=1; print("VIOL",t,D,j,len(C),b,sorted(G.edges()))
        if len(C)==b: tight+=1
for trial in range(600):
    n=random.randint(4,13); D=random.randint(2,4); t=random.choice([2,3,4])
    G=nx.Graph(); G.add_nodes_from(range(n))
    pairs=list(itertools.combinations(range(n),2)); random.shuffle(pairs)
    for a,b in pairs:
        if G.degree(a)<D and G.degree(b)<D and random.random()<0.7: G.add_edge(a,b)
    check(G,t)
for t,G in [(2,nx.cycle_graph(5)),(4,nx.cycle_graph(9)),(3,nx.cycle_graph(7)),(2,nx.petersen_graph()),(3,nx.petersen_graph()),(2,nx.heawood_graph()),(3,nx.heawood_graph())]:
    check(G,t)
print("cliques checked",ncl,"violations",viol,"tight",tight,"all-ok",ok_all and viol==0)
