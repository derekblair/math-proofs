# CANDIDATE audit for notes/LATERAL_2T.md (lateral-bipartition route; route due to Neon E934-14, repairs re-derived).
# Exact integer/Fraction checks of every deterministic inequality of Lemmas 2.1, 4.1-4.4 (numbering of LATERAL_2T.md)
# at every root of true t-strong cliques H (sampled roots on large graphs), theta = 1/5, eta1 in {1/20, 1/10, 1/6},
# trimming eta in {0.2/t, 0.4/t, 0.8/t, 0.25} and alpha in {1/2, 7/10}. Graph families as in scripts/sqf3/sqf3_audit.py.
import sys, random
sys.path.insert(0,'/workspace/research/HIGHPROFILE/theory/e934'); sys.path.insert(0,'/workspace/research/HIGHPROFILE/theory/e934/gen_t')
import graphs as g, graphs_t as gt
from fractions import Fraction as Fr
from approach2 import rand_graph, greedy_clique
INF=10**9; cnt={}; TH=Fr(1,5); ETAS=(Fr(1,20),Fr(1,10),Fr(1,6))
def ok(n,c,info=''):
    cnt[n]=cnt.get(n,0)+1
    if not c: raise AssertionError(f'{n} VIOLATED {info}')
def frame(adj,Hadj,dist,v,t,J):
    """framework at root v (paper Def. 2.1): levels, A/R, w, m, q, s, lat, p."""
    n=len(adj); D=dist[v]; U=sorted(Hadj[v]); j=len(U)
    A=set(); 
    for x in range(n):
        if D[x]<INF and (x==v or any(dist[u][x]==D[x]-1 for u in U)): A.add(x)
    order=sorted([x for x in range(n) if D[x]<INF],key=lambda y:D[y]); w={}
    for x in order:
        if x!=v and x in A: w[x]=1 if D[x]==1 else sum(w[y] for y in adj[x] if y in A and D[y]==D[x]-1)
    lev=lambda k:[x for x in range(n) if D[x]==k and x in A]
    At=lev(t); At1=set(lev(t-1)); Rt1=[x for x in range(n) if D[x]==t-1 and x not in A]
    Ast={x for x in At if w[x]>=(1-TH)*j}; Ap=[x for x in At if x not in Ast]; Aps=set(Ap)
    m={a:sum(1 for y in Hadj[a] if y in At1) for a in At}
    q={a:sum(1 for y in Hadj[a] if y in Aps) for a in Ap}; s={a:J-m[a]-q[a] for a in Ap}
    p={x:sum(1 for y in adj[x] if D[y]==D[x]-1) for x in A if x!=v}
    lat={x:sum(1 for y in adj[x] if D[y]==D[x]) for x in A if x!=v}
    r={x:sum(1 for y in adj[x] if y in Rt1) for x in At}
    return dict(D=D,U=U,j=j,A=A,w=w,lev=lev,At=At,At1=At1,Rt1=Rt1,Ap=Ap,Aps=Aps,m=m,q=q,s=s,p=p,lat=lat,r=r)
def nb_walks(nodes,Ladj,k):
    """N[x][y] = number of non-backtracking walks of length k in the graph (nodes,Ladj)."""
    N={}
    for x in nodes:
        st={(None,x):1}
        for _ in range(k):
            nx={}
            for (pv,c),cn in st.items():
                for y in Ladj[c]:
                    if y!=pv: nx[(c,y)]=nx.get((c,y),0)+cn
            st=nx
        row={}
        for (pv,c),cn in st.items(): row[c]=row.get(c,0)+cn
        N[x]=row
    return N
def tot_walks(nodes,Ladj,k):
    vec={x:1 for x in nodes}
    for _ in range(k): vec={x:sum(vec[y] for y in Ladj[x]) for x in nodes}
    return sum(vec.values())
def audit(adj,E,t,roots=None,seed=0):
    E=[tuple(e) for e in E]; n=len(adj); Delta=max(len(a) for a in adj); Dp=Delta-1; P1=Delta**(t-1)
    Hadj=[set() for _ in adj]
    for a,b in E: Hadj[a].add(b); Hadj[b].add(a)
    S=[x for x in range(n) if Hadj[x]]; Ss=set(S)
    if len(S)<3: return 0
    J=max(len(Hadj[x]) for x in S)
    dist={x:g.bfs(adj,[x]) for x in range(n)}
    Nt1={x:frozenset(y for y in range(n) if dist[x][y]==t-1) for x in range(n)}
    NN=lambda u,u2: len(Nt1[u]&Nt1[u2])
    kap={x:Fr(P1-len(Nt1[x]),P1) for x in range(n)}
    for x in range(n): ok('kappa>=0',kap[x]>=0)
    full=roots is None
    RS=S if full else random.Random(seed).sample(S,min(roots,len(S)))
    Bsets={e1:{} for e1 in ETAS}; mmap={}
    for v in RS:
        F=frame(adj,Hadj,dist,v,t,J); j=F['j']; D=F['D']; w=F['w']; m=F['m']; q=F['q']; s=F['s']; A=F['A']
        At=F['At']; At1=F['At1']; Ap=F['Ap']; Aps=F['Aps']; U=F['U']; mmap[v]=m
        Ep=[(a,b) for a,b in E if a in Aps and b in Aps]
        Qf=lambda a,b:(2*J-w[a]-w[b])*(w[a]+w[b]-j)+(w[a]-w[b])**2+w[b]*(w[a]-m[a])+w[a]*(w[b]-m[b])+2*(w[a]-m[a])*(w[b]-m[b])
        Wt=sum(w[x] for x in At)
        Sx={x:frozenset(u for u in U if dist[u][x]==t-1) for x in At}
        # refined (F3) telescope (Lemma 4.4(1) input): sum_k Dp^{t-1-k} X_k <= j Dp^{t-1} - W_t
        X={k:sum(w[y]*(F['p'][y]-1+F['lat'][y]) for y in F['lev'](k)) for k in range(1,t)}
        ok('F3_refined',sum(Dp**(t-1-k)*X[k] for k in range(1,t))<=j*Dp**(t-1)-Wt)
        for e1 in ETAS:
            lo,hi=(Fr(1,2)-e1)*j,(Fr(1,2)+e1)*j
            inwin=lambda a: lo<=w[a]<=hi and lo<=m[a]<=hi
            bal=[(a,b) for a,b in Ep if inwin(a) and inwin(b)]
            B=set(x for e in bal for x in e); Bsets[e1][v]=B
            unbE=[(a,b) for a,b in Ep if (a,b) not in set(bal)]
            if not B: continue
            ok('BsubS',B<=Ss)
            sQ=sum(Qf(a,b) for a,b in Ep); sQbal=sum(Qf(a,b) for a,b in bal)
            sxyj=sum(w[a]+w[b]-j for a,b in bal)
            ok('L4.1_xyj',2*TH*j*sxyj<=sQbal); ok('L4.1_Qsub',sQbal<=sQ)
            f={x:{u:(1 if u in Sx[x] else -1) for u in U} for x in B}
            Eflip=0
            for a,b in bal:
                ff=sum((f[a][u]+f[b][u])**2 for u in U); ok('L4.1_id',ff==4*len(Sx[a]&Sx[b]))
                ok('L4.1_cup',(Sx[a]|Sx[b])==frozenset(U)); ok('L4.1_edge',len(Sx[a]&Sx[b])<=w[a]+w[b]-j); Eflip+=ff
            ok('L4.1_sum',Eflip<=4*sxyj)
            # Lemma 2.1 (def = w-|S|)
            df={x:w[x]-len(Sx[x]) for x in B}
            for x in B: ok('L2.1_def>=0',df[x]>=0)
            for a,b in bal: ok('L2.1_edge',df[a]+df[b]<=w[a]+w[b]-j)
            unb={x:sum(1 for y in Hadj[x] if y in Aps and y not in B) for x in B}
            balx={x:sum(1 for y in Hadj[x] if y in B) for x in B}
            for x in B:
                ok('L2.1_balx',balx[x]==q[x]-unb[x]); ok('L2.1_balx_lo',balx[x]>=(Fr(1,2)-e1)*j-s[x]-unb[x])
            ok('L2.1_unb',sum(unb.values())<=len(unbE))
            ok('L2.1_chain',(Fr(1,2)-e1)*j*sum(df.values())<=sxyj+(Fr(1,2)+e1)*j*(sum(s[x] for x in B)+sum(unb.values())))
            # Lemma 4.4(2): C_B vs 2a-1
            nB=len(B); b=Fr(nB,P1)
            M={u:sum(1 for x in B if u in Sx[x]) for u in U}
            ok('L4.4b_SumM',sum(M.values())==sum(len(Sx[x]) for x in B))
            Du={u:P1-M[u] for u in U}
            for u in U: ok('L4.4b_D>=0',Du[u]>=0)
            WB=sum(w[x] for x in B)
            ok('L4.4b_Dsum',sum(Du.values())==j*P1-WB+sum(df.values()))
            ok('L4.4b_Dchain',sum(Du.values())<=j*(P1-Dp**(t-1))+(j*Dp**(t-1)-Wt)+(Wt-WB)+sum(df.values()))
            C={}
            for u in U:
                for u2 in U:
                    C[(u,u2)]=Fr(sum(f[x][u]*f[x][u2] for x in B),nB)
            sdev2=Fr(0)
            for u in U:
                ok('C_diag',C[(u,u)]==1)
                for u2 in U:
                    if u2==u: continue
                    a=Fr(NN(u,u2),P1); du=Fr(Du[u],P1); du2=Fr(Du[u2],P1)
                    e=Fr(len((Nt1[u]&Nt1[u2])-frozenset(B)),P1)
                    ok('L4.4b_e',0<=e<=min(du,du2))
                    ok('L4.4b_id',C[(u,u2)]-(2*a-1)==(2*a-2)*(2/b-1)+(2*du+2*du2-4*e)/b)
                    ok('L4.4b_pt',abs(C[(u,u2)]-(2*a-1))<=2*abs(2-b)/b+2*(du+du2)/b)
                    sdev2+=(C[(u,u2)]-(2*a-1))**2
            dbar=Fr(sum(Du.values()),j*P1)
            ok('L4.4b_avg',sdev2/j**2<=4*abs(2-b)/b+8*dbar/b)
            # Lemmas 4.2-4.3 on the lateral graph L = H[B]
            Ladj={x:set(y for y in Hadj[x] if y in B) for x in B}
            ok('L_edges=bal',sum(len(Ladj[x]) for x in B)==2*len(bal))
            zeta=Fr(Delta-j,Delta)
            Cf2=sum(c*c for c in C.values())
            for eta in sorted({Fr(1,5*t),Fr(2,5*t),Fr(4,5*t),Fr(1,4)}):
                Z0={x for x in B if m[x]<(Fr(1,2)-eta)*Delta}; V1=[x for x in B if x not in Z0]
                for x in V1: ok('L4.2_degcap',len(Ladj[x]-Z0)<=(Fr(1,2)+eta)*Delta)
                for x in B: ok('L4.2_deg<=D-m',len(Ladj[x])<=Delta-m[x])
                etap=eta-zeta/2
                if etap>0:
                    for al in (Fr(1,2),Fr(7,10)):
                        for x in Z0: ok('L4.2_Z0mem',abs(w[x]-Fr(j,2))>al*etap*Delta or (w[x]-m[x])>(1-al)*etap*Delta)
                        ok('L4.2_Z0cnt',len(Z0)<=sum((w[x]-Fr(j,2))**2 for x in B)/(al*etap*Delta)**2+Fr(sum(w[x]-m[x] for x in B),(1-al)*etap*Delta))
                L1={x:Ladj[x]-Z0 for x in V1}
                E1=sum(len(L1[x]) for x in V1)//2
                ok('L4.2_E1',E1>=len(bal)-Delta*len(Z0))
                if not V1: continue
                Dm=max(len(L1[x]) for x in V1)
                TW=tot_walks(V1,L1,t-1)
                ok('L4.2_BR',TW*len(V1)**(t-2)>=(2*E1)**(t-1))
                N=nb_walks(V1,L1,t-1); W1=sum(sum(r.values()) for r in N.values())
                ok('L4.2_NB',W1>=TW-(t-2)*len(V1)*Dm**(t-2))
                Tt={x:{y:1 for y,c in N[x].items() if c>0} for x in V1}; ST=sum(len(r) for r in Tt.values())
                for x in V1: ok('L4.3_coll_x',sum(N[x].values())-len(Tt[x])<=P1*kap[x])
                ok('L4.3_coll',W1-ST<=P1*sum(kap[x] for x in V1))
                Ef1=sum(sum((f[x][u]+f[y][u])**2 for u in U) for x in V1 for y in L1[x] if x<y)
                Lam=(t-1)**2*max(Dm-1,0)**(t-2)*Ef1
                sg=(-1)**(t-1)
                tr=sum(sg*sum(f[x][u]*f[y][u] for u in U) for x in V1 for y in Tt[x])
                ok('L4.3_sign',tr>=j*ST-Lam)
                ok('L4.3_Eflip_mono',Ef1<=Eflip)
                ok('L4.3_CS',Cf2/j**2>=Fr(ST,nB**2)-Fr(2*Lam,j*nB**2))
        # Lemma 4.4(1) with v as the pivot u: u' in A_2(v)
        A2=F['lev'](2); Bv=Bsets[Fr(1,6)].get(v,set())
        Pm={}
        for u2 in A2:
            P={u2:1}
            for k in range(3,t+1):
                for y in F['lev'](k): P[y]=sum(P.get(z,0) for z in adj[y] if z in A and D[z]==k-1)
            Pm[u2]=P
        for k in range(2,t+1):
            for y in F['lev'](k): ok('L4.4a_wid',sum(w[u2]*Pm[u2].get(y,0) for u2 in A2)==w[y])
        for u2 in A2: ok('L4.4a_sumP',sum(Pm[u2].get(y,0) for y in At)<=Dp**(t-2))
        e1=Fr(1,6); dl={y:w[y]-Fr(j,2) for y in Bv}
        sb=Fr(0); ss=Fr(0); ss2=Fr(0)
        for u2 in A2:
            P=Pm[u2]; Nuu=NN(v,u2)
            good=sum(P.get(y,0)*F['p'][y] for y in At)
            bad=(F['p'][u2]+F['lat'][u2])*Dp**(t-2)+sum(P.get(y,0)*(F['p'][y]-1+F['lat'][y])*Dp**(t-k) for k in range(3,t) for y in F['lev'](k))
            ok('L4.4a_class',Nuu<=good+bad)
            for y in At: ok('L4.4a_p<=w+r',F['p'][y]<=w[y]+F['r'][y]); ok('L4.4a_p<=D',F['p'][y]<=Delta)
            if Bv:
                ok('L4.4a_good',good<=sum(P.get(y,0)*(Fr(j,2)+dl[y]+F['r'][y]) for y in Bv)+Delta*sum(P.get(y,0) for y in At if y not in Bv))
                sig=Fr(sum(P.get(y,0)*dl[y] for y in Bv),P1)
                beta=Fr(sum(P.get(y,0)*F['r'][y] for y in Bv)+Delta*sum(P.get(y,0) for y in At if y not in Bv)+bad,P1)
                ok('L4.4a_pt',Fr(Nuu,P1)-Fr(1,2)<=sig+beta); ok('L4.4a_sig_inf',abs(sig)<=e1)
                sb+=w[u2]*beta; ss+=w[u2]*sig; ss2+=w[u2]*sig**2
        if Bv and A2:
            WAtB=sum(w[y] for y in At if y not in Bv)
            ok('L4.4a_wr',sum(w[y]*F['r'][y] for y in Bv)<=(Fr(1,2)+e1)*j*Delta*len(F['Rt1']))
            ok('L4.4a_Rt1',len(F['Rt1'])<=(Delta-j)*Dp**(t-2))
            ok('L4.4a_beta',sb*P1<=(Fr(1,2)+e1)*j*Delta*len(F['Rt1'])+Delta*WAtB+j*Dp**(t-1)+Dp*(j*Dp**(t-1)-Wt))
            ok('L4.4a_sig_id',ss*P1==sum(w[y]*dl[y] for y in Bv))
            ok('L4.4a_sig2',ss2*P1**2<=Dp**(t-2)*sum(w[y]*dl[y]**2 for y in Bv))
        # triangles and w - m at pivot v
        tri=sum(1 for v0 in U for u2 in Hadj[v0] if u2!=v and dist[v][u2]==1)
        ok('L4.4a_tri',tri<=X[1])
        wm=0
        for u2 in A2:
            wu=sum(1 for z in adj[u2] if z in set(U)); mm=len(Hadj[v]&Hadj[u2]); ok('L4.4a_m<=w',mm<=wu); wm+=wu-mm
        ok('L4.4a_wm',wm<=sum(Delta-len(Hadj[v0]) for v0 in U))
    if full:
        # global lower count (Lemma 4.4(1), reverse double counting), every eta1
        lhs=sum(NN(u,u2) for v0 in S for u in Hadj[v0] for u2 in Hadj[v0] if u!=u2)
        for e1 in ETAS:
            rhs=0
            for x in S:
                Bx=Bsets[e1].get(x,set()); mx=mmap[x]
                rhs+=sum(mx[y]*(mx[y]-1) for y in Bx)
                if Bx: ok('L4.4a_CS_x',sum(mx[y]*(mx[y]-1) for y in Bx)>=Fr(sum(mx[y] for y in Bx)**2,len(Bx))-sum(mx[y] for y in Bx))
            ok('L4.4a_lower',lhs>=rhs)
        ok('L4.4a_ntrip',sum(len(Hadj[v0])*(len(Hadj[v0])-1) for v0 in S)<=Delta**2*len(S))
    return 1
def fams(t):
    if t==3: return [('O4',g.kneser(7,3)),('PG2_2',g.pg2_incidence(2)),('PG2_3',g.pg2_incidence(3)),('C7[1]',gt.cycle_blowup(7,1)),('C7[2]',gt.cycle_blowup(7,2)),('Pet',g.kneser(5,2))]
    if t==4: return [('TC',gt.tutte_coxeter()),('W3',gt.gq_w(3)),('O4',g.kneser(7,3)),('C9[1]',gt.cycle_blowup(9,1)),('C9[2]',gt.cycle_blowup(9,2))]
    return [('C11[1]',gt.cycle_blowup(11,1)),('C11[2]',gt.cycle_blowup(11,2))]
def run(seed,Nrand,t):
    rng=random.Random(seed); inst=0; fam=fams(t)
    for nm,adj in fam: inst+=audit(adj,list(g.edges_of(adj)),t,roots=(10 if len(adj)>45 else None),seed=seed)
    for it in range(Nrand):
        k_=rng.random()
        if k_<0.45:
            nm,adj=rng.choice(fam); H=[ed for ed in g.edges_of(adj) if rng.random()<rng.choice([0.6,0.8,0.95])]
        elif k_<0.65:
            nm,adj0=rng.choice(fam); adj=[set(a) for a in adj0]; D0=max(len(a) for a in adj)
            for _ in range(rng.randint(1,4)):
                a,b=rng.sample(range(len(adj)),2)
                if b not in adj[a] and len(adj[a])<D0 and len(adj[b])<D0: adj[a].add(b); adj[b].add(a)
            H=greedy_clique(adj,t,rng)
        else:
            adj=rand_graph(rng.randint(10,24),rng.randint(3,5),rng.uniform(.3,.9),rng); H=max((greedy_clique(adj,t,rng) for _ in range(4)),key=len)
        if len(H)<3: continue
        inst+=audit(adj,H,t,roots=(8 if len(adj)>45 else None),seed=seed+it)
    return inst
if __name__=='__main__':
    seed=int(sys.argv[1]); Nr=int(sys.argv[2]); t=int(sys.argv[3]) if len(sys.argv)>3 else 3
    inst=run(seed,Nr,t)
    print('t',t,'seed',seed,'instances',inst,'checks',sum(cnt.values()),'NO VIOLATION'); print(sorted(cnt.items()))
