# Round 45 (c): G24 (the cube-dual H of board _51) vertex-by-vertex test of the cross-forced structure of _49/_55/_57.
# For a vertex v with M-edge v-u0 and hexagons C1 = v,u0,a1,y1,b1,u1 and C2 = v,u0,a2,y2,b2,u2: cross at v (forced when
# C1, C2 are perfect, _57) gives x1 ~ y1 with C4 (the hexagon on y1x1) sharing a1y1 with C1 and x1z2 with C3 (u2's other
# hexagon, sharing u2b2 with C2), z2 ~ b2 on C3; and symmetrically x2 ~ y2, C4' shares a2y2 / x2z1 with C3', z1 ~ b1.
# Uses networkx (system python3; not used in any certificate). Builds G24 exactly as /workspace/research/dual-check/build.py.
import itertools, networkx as nx
import os; _d=os.getcwd(); os.chdir('/workspace/research/dual-check'); src=open('build.py').read()
exec(src.split("G=nx.convert_node_labels_to_integers(nx.hypercube_graph(3))")[0])
os.chdir(_d)
K=nx.convert_node_labels_to_integers(nx.hypercube_graph(3))
E=[frozenset(e) for e in K.edges()]; idx={e:i for i,e in enumerate(E)}; pair={}
for e in E:
    A,B=sorted(e); pair[e]=(A,sorted(set(K[A])-{B}),sorted(set(K[B])-{A}))
sols=[]
for bits in itertools.product([0,1],repeat=len(E)):
    H=build(K,bits,E,idx,pair)
    if nx.girth(H)<6: continue
    hexes=[c for c in cycles(H) if len(c)==6]
    cnt={}
    for c in hexes:
        for v in c: cnt[v]=cnt.get(v,0)+1
    if all(cnt.get(v,0)==2 for v in H): sols.append((bits,H,hexes))
print('G24 assignments:',len(sols))
bits,H,hexes=sols[0]
print('H: vertices',H.number_of_nodes(),'edges',H.number_of_edges(),'girth',nx.girth(H),'hexagons',len(hexes))
HX=[frozenset(frozenset((c[i],c[(i+1)%6])) for i in range(6)) for c in hexes]
M={frozenset(e) for e in H.edges() if H.edges[e].get('shared')}
def hexes_at(v): return [k for k,h in enumerate(HX) if any(v in e for e in h)]
def order(k,v,first):   # hexagon k as a vertex list starting v, first
    c=hexes[k]; i=c.index(v); L=c[i:]+c[:i]
    return L if L[1]==first else [L[0]]+L[1:][::-1]
def other_hex(k,e): 
    r=[j for j,h in enumerate(HX) if j!=k and e in h]; return r[0] if r else None
ok=0; fail=[]
for v in H:
    u0=[w for w in H[v] if frozenset((v,w)) in M][0]
    k1,k2=hexes_at(v)
    res=[]
    for (ka,kb) in ((k1,k2),(k2,k1)):
        C1=order(ka,v,u0); C2=order(kb,v,u0)          # C = v,u0,a,y,b,u
        y1,b1=C1[3],C1[4]; b2,u2=C2[4],C2[5]
        C4=other_hex(ka,frozenset((C1[2],y1)))        # shares a1y1 with C1
        C3=other_hex(kb,frozenset((b2,u2)))           # shares u2b2 with C2
        good=False
        if C4 is not None and C3 is not None and C3!=C4:
            sh=HX[C3]&HX[C4]
            for e in sh:
                if e in M:
                    p,q=tuple(e)
                    for x1,z2 in ((p,q),(q,p)):
                        if H.has_edge(x1,y1) and frozenset((x1,y1)) in HX[C4] and H.has_edge(z2,b2) and frozenset((z2,b2)) in HX[C3]: good=True
        res.append(good)
    if all(res): ok+=1
    else: fail.append((v,res))
print('vertices passing the cross-forced structure on both sides:',ok,'of',H.number_of_nodes())
uncrossed=0
for e in M:
    p,q=tuple(e); passp=[r for (w,r) in fail if w==p]; passq=[r for (w,r) in fail if w==q]
print('failing vertices:',len(fail))
for v,r in fail[:30]: print('   ',v,'sides',r)
