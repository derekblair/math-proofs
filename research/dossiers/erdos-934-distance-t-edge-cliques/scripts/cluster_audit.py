# Exact finite audit of the cluster-lemma iteration step (E934-3 repair), on actual instances.
# Root v (max H-degree, t=3). A' = level-3 vertices with w<j. Types S(x). For centre c and radii r_prev<=r:
#   Y = {x in A': |S(x)^S(c)| <= r},  Y' = {x in A' : |S(x)^S(c)| <= r_prev}.
# Finite inequalities checked exactly:
#   (I1) |Y'|*(|Y|-1) >= Σ_{a in Y'} [inl(a) + up(a)] - Σ_{a in Y'} [coinc(a) + tri(a)]
#   (I2) Σ_{a in Y'} Σ_{u in up_H(a)} (d_Y(u)-1) >= (Σ_{a in Y'} m(a))^2/|U| - Σ m(a)
# inl(a) = # H-2-walks a-b-a'' (b in A' in-layer H-nbr, a'' in Y, a''!=a); up(a) = Σ_{u in up_H(a)} (d_Y(u)-1);
# coinc(a) = Σ_{y: d(a,y)=2} (c(y)-1)^+, c(y) = # common nbrs of a,y inside N_H(a); tri(a) = # H-2-walks a-u-y with y ~ a.
import graphs as g, random, sys
def run(adj,E,v,radii,centres=None):
    Hadj=[set() for _ in adj]
    for a,b in E: Hadj[a].add(b); Hadj[b].add(a)
    U0=sorted(Hadj[v]); j=len(U0); D=g.bfs(adj,[v]); du=[g.bfs(adj,[u]) for u in U0]
    INF=10**9
    A={x for x in range(len(adj)) if D[x]<INF and (x==v or any(du[i][x]==D[x]-1 for i in range(j)))}
    w={}
    for x in sorted(A,key=lambda y:D[y]):
        if x!=v: w[x]=1 if D[x]==1 else sum(w[y] for y in adj[x] if y in A and D[y]==D[x]-1)
    Ap=[x for x in A if D[x]==3 and w[x]<j]
    if not Ap: return 0
    S={x:frozenset(i for i in range(j) if du[i][x]==2) for x in Ap}
    Apset=set(Ap); checks=0; Dc={}
    for c in (Ap if centres is None else Ap[:centres]):
        for rp,r in radii:
            Y={x for x in Ap if len(S[x]^S[c])<=r}; Yp=[x for x in Ap if len(S[x]^S[c])<=rp]
            if not Yp: continue
            tot_walk=0; tot_bad=0; up_total=0; msum=0; Uset=set(); dY={}
            for a in Yp:
                Na=Hadj[a]
                inl=sum(1 for b in Na if b in Apset for a2 in Hadj[b] if a2!=a and a2 in Y)
                ups=[u for u in Na if D[u]==2 and u in A]
                msum+=len(ups); Uset|=set(ups); up=0
                for u in ups:
                    if u not in dY: dY[u]=sum(1 for x in Hadj[u] if x in Y)
                    up+=dY[u]-1
                up_total+=up
                cnt={}
                for b in Na:
                    for y in adj[b]:
                        if y!=a: cnt[y]=cnt.get(y,0)+1
                if a not in Dc: Dc[a]=g.bfs(adj,[a])
                Da=Dc[a]
                coinc=sum(cc-1 for y,cc in cnt.items() if Da[y]==2 and cc>=2)
                tri=sum(cc for y,cc in cnt.items() if Da[y]==1)
                tot_walk+=inl+up; tot_bad+=coinc+tri
            if Uset: assert up_total*len(Uset)>=msum*msum-msum*len(Uset), 'I2'
            assert len(Yp)*(len(Y)-1)>=tot_walk-tot_bad, ('I1',len(Yp),len(Y),tot_walk,tot_bad)
            checks+=1
    return checks
if __name__=='__main__':
    from approach2 import rand_graph, greedy_clique
    radii=[(0,0),(0,2),(2,4),(4,6)]; tot=0
    O=g.kneser(7,3); EO=g.edges_of(O)
    for v in range(0,35,7): tot+=run(O,EO,v,radii)
    print('O4 checks',tot)
    for q in (2,3):
        P=g.pg2_incidence(q); n=run(P,g.edges_of(P),0,radii); tot+=n; print('PG',q,n)
    W=g.witt_truncated(); n=run(W,g.edges_of(W),0,[(0,0),(0,3),(3,6)],centres=40); tot+=n; print('Witt',n)
    rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1); nr=0
    for it in range(200):
        adj=rand_graph(rng.randint(10,22),rng.randint(3,6),rng.uniform(.3,.9),rng); H=greedy_clique(adj,3,rng)
        if not H: continue
        deg={}
        for a,b in H: deg[a]=deg.get(a,0)+1; deg[b]=deg.get(b,0)+1
        J=max(deg.values()); v=[x for x in deg if deg[x]==J][0]
        nr+=run(adj,set(H),v,radii)
    print('random checks',nr,'TOTAL',tot+nr,'NO VIOLATION')
