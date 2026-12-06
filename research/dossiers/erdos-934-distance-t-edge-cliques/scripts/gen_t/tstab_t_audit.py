# Exact audit of every DETERMINISTIC inequality used in T_GEN.md (general t; run mainly at t = 4).
# Q1 G-approx; Q2 good-walk 2-state bound (+ per-step facts); Q3 N' <= good+bad, Σbad <= (t-1)Δ^{t-2}E_bad and the E_bad decomposition;
# Q4 class total; Q5 D-set recursion bound; Q6 C-geodesic lower bound at B; Q7 A^{t+1} lower bound; Q8 A^t <= w + r, Σr;
# Q9 B / A_{t-1} size facts; Q10 edge lemma_t + lateral telescoping; Q11 M_{t-1} set S; Q12 K>=0 (even t: u^t(1-u); all t: h_t);
# Q13 n_B per-vertex bounds; Q14 n_B sums; Q15 x range and kappa_{t-1}<=1.  All exact (ints / Fractions) except Q12 (float PSD check).
import sys, random, math, numpy as np
sys.path.insert(0,'..')
import graphs as g, graphs_t as gt
from fractions import Fraction as Fr
from approach2 import rand_graph, greedy_clique
INF=10**9; cnt={}
def ok(name,cond,info=''):
    cnt[name]=cnt.get(name,0)+1
    if not cond: raise AssertionError(f'{name} VIOLATED {info}')
def matpow_vec(M,vec,k):
    out=vec.copy()
    for _ in range(k): out=M@out
    return out
def audit(adj,E,t,zeta,eta,theta=None,roots=None,label=''):
    n=len(adj); Delta=max(len(a) for a in adj); Dp=Delta-1
    Hadj=[set() for _ in adj]
    for a,b in E: Hadj[a].add(b); Hadj[b].add(a)
    VH=[x for x in range(n) if Hadj[x]]; VHs=set(VH); J=max(len(Hadj[x]) for x in VH)
    zeta=Fr(zeta).limit_denominator(10**6); eta=Fr(eta).limit_denominator(10**6)
    C=[x for x in VH if len(Hadj[x])>=(1-zeta)*Delta]; Cs=set(C)
    if len(C)<2: return 0
    Bad=VHs-Cs
    dist=np.array([g.bfs(adj,[x]) for x in range(n)],dtype=np.int64)
    ci=np.array(C); idx={x:i for i,x in enumerate(C)}; m_=len(C)
    # psi_int(d)=(-2)^(t-d) = 2^t psi(d);  G_int = 4^t G_psi ;  g = G_int / Δ^(t-1)
    dC=dist[np.ix_(ci,ci)]
    Fi=np.zeros((m_,m_),dtype=object)
    for d in range(t+1): Fi[dC==d]=(-2)**(t-d)
    Gint=(Fi.dot(Fi.T))
    Xden=Delta**(t-1)
    k=lambda x,d: int(np.sum(dist[x,ci]==d))
    kge=lambda x: int(np.sum((dist[x,ci]>=t+1)&(dist[x,ci]<INF))) + int(np.sum(dist[x,ci]>=INF))
    It1=(dC==t-1).astype(np.int64); Np=It1@It1.T   # N'(v,w) over C
    Ac=np.zeros((m_,m_),dtype=np.int64)
    for x in C:
        for y in adj[x]:
            if y in Cs: Ac[idx[x],idx[y]]=1
    Apow=[np.eye(m_,dtype=np.int64)]
    for _ in range(t+1): Apow.append(Apow[-1]@Ac)
    # Q12: K >= 0
    Gf=Gint.astype(float)/4.0**t; Bm=Ac/Delta; I=np.eye(m_)
    tests=[]
    if t%2==0: tests.append(('u^t(1-u)',np.linalg.matrix_power(Bm,t)@(I-Bm)))
    Mh=(I-Bm)@np.linalg.matrix_power(I+Bm,t-2)@(Bm-I/4)@(Bm-I/4); tests.append(('h_t',Mh))
    for nm,M in tests:
        K=float(((Gf*Gf)*M).sum()); ok('Q12_K>=0_'+nm,K>=-1e-9*max(1.0,float(np.abs(Gf*Gf).sum())),K)
    Gall=None
    rlist=C if roots is None else random.Random(11).sample(C,min(roots,len(C)))
    # whole-G adjacency for walk counts
    AG=np.zeros((n,n),dtype=np.int64)
    for x in range(n):
        for y in adj[x]: AG[x,y]=1
    for v in rlist:
        iv=idx[v]; j=len(Hadj[v]); U=sorted(Hadj[v]); D=dist[v]; du=[dist[u] for u in U]
        th=Fr(math.sqrt(float(zeta))).limit_denominator(10**6) if theta is None else Fr(theta)
        A=set(); R=set()
        for x in range(n):
            if D[x]>=INF: continue
            if x==v or any(du[i][x]==D[x]-1 for i in range(j)): A.add(x)
            else: R.add(x)
        order=sorted([x for x in range(n) if D[x]<INF],key=lambda y:D[y])
        w={}; gg={v:1}
        for x in order:
            if x==v: continue
            gg[x]=sum(gg[y] for y in adj[x] if D[y]==D[x]-1)
            if x in A: w[x]=1 if D[x]==1 else sum(w[y] for y in adj[x] if y in A and D[y]==D[x]-1)
        wf=lambda x: w.get(x,0)
        N=lambda d:[x for x in range(n) if D[x]==d]
        Nl={d:N(d) for d in range(0,t+2)}; Ns={d:set(Nl[d]) for d in Nl}
        At={x for x in Nl[t] if x in A}; At1={x for x in Nl[t-1] if x in A}
        R1=[x for x in Nl[1] if x in R]; Rt1={x for x in Nl[t-1] if x in R}
        Astar={x for x in At if w[x]>=(1-th)*j}; Ap=At-Astar
        mA={a:sum(1 for y in Hadj[a] if y in At1) for a in At}
        lo,hi=(Fr(1,2)-eta)*j,(Fr(1,2)+eta)*j
        HA=[(a,b) for a,b in E if a in Ap and b in Ap]
        bal=[(a,b) for a,b in HA if all(lo<=z<=hi for z in (w[a],w[b],mA[a],mA[b]))]
        unbal=len(HA)-len(bal)
        B=set(x for e in bal for x in e); L=At1|B
        Wt=sum(w[x] for x in At); WB=sum(w[x] for x in B); WAtmB=sum(w[x] for x in At-B)
        # ---- Q8: geodesic counts
        r={x:gg[x]-wf(x) for x in gg}
        ok('Q8_r>=0',all(r[x]>=0 for x in r))
        ok('Q8_rsum',sum(r[x] for x in Nl[t])<=len(R1)*Dp**(t-1))
        for x in Nl[t]:
            if x in Cs: ok('Q8_At<=w+r',Apow[t][iv,idx[x]]<=wf(x)+r[x])
        # ---- Q15
        ok('Q15_kappa',k(v,t-1)<=Delta**(t-1))
        # ---- Q1 G-approx at all w in C
        for wv in C:
            iw=idx[wv]
            x9=Fr(9*int(Np[iv,iw])-3*k(v,t-1)-2*k(wv,t-1)+k(wv,t),Xden)
            gval=Fr(int(Gint[iv,iw]),Xden)
            s0=Fr(4**t,Xden)*(sum(Fr(k(v,i),2**i) for i in range(t-1))+sum(Fr(k(wv,i),2**i) for i in range(t-1)))
            rr=Fr(3*(sum(k(wv,d) for d in range(t-1))+kge(wv))+3*(sum(k(v,d) for d in range(t-1))+kge(v)),Xden)
            ok('Q1_Gapprox_exact',abs(gval-x9)<=s0+rr)
            ok('Q1_Gapprox_final',abs(gval-x9)<=Fr(4**t*2,Xden)*sum(Fr(Delta**i,2**i) for i in range(t-1))+rr)
            ok('Q15_xrange',-5<=x9<=9+Fr(m_,Xden))
        ok('Q1_gvv',Fr(int(Gint[iv,iv]),Xden)==sum(Fr(k(v,d)*4**(t-d),Xden) for d in range(t+1)))
        # ---- Q9 sizes
        if B:
            ok('Q9_Bup',Fr(len(B))<=Fr(Wt)/lo); ok('Q9_Blo',Fr(len(B))>=Fr(WB)/hi)
            SBm=sum(mA[y] for y in B)
            ok('Q9_Bm',SBm*hi>=lo*WB)
            ok('Q9_At1VH',Fr(len([z for z in At1 if z in VHs]))>=Fr(SBm,Dp))
        # ---- Q2 / Q3 good and bad walks (in G), start in L
        Lst=sorted(L); li={x:i for i,x in enumerate(Lst)}
        if Lst:
            Tg=np.zeros((len(Lst),len(Lst)),dtype=np.int64)
            for z in Lst:
                for y in adj[z]:
                    if (z in At1 and y in B) or (z in B and (y in At1 or y in B)): Tg[li[z],li[y]]=1
            endA=np.array([1 if z in At1 else 0 for z in Lst],dtype=np.int64)
            good=matpow_vec(Tg,endA,t-1)
            endN=np.array([1 if D[x]==t-1 else 0 for x in range(n)],dtype=np.int64)
            tot=matpow_vec(AG,endN,t-1)
            u=hi/Delta; l=Fr(Delta-lo,Delta)
            P=[[Fr(0),Fr(1)],[u,l]]; Pk=[[Fr(1),Fr(0)],[Fr(0),Fr(1)]]
            for _ in range(t-1): Pk=[[sum(Pk[a][c]*P[c][b] for c in range(2)) for b in range(2)] for a in range(2)]
            for z in B:
                ok('Q2_step_up',sum(1 for y in adj[z] if y in At1)<=w[z]<=hi)
                ok('Q2_step_lat',sum(1 for y in adj[z] if y in B)<=Delta-mA[z])
            sumbad=0
            for z in Lst:
                s=0 if z in At1 else 1
                ok('Q2_good',good[li[z]]<=Delta**(t-1)*Pk[s][0],(good[li[z]],float(Delta**(t-1)*Pk[s][0])))
                bad=int(tot[z])-int(good[li[z]]); ok('Q3_bad>=0',bad>=0); sumbad+=bad
                if z in Cs: ok('Q3_Np',int(Np[iv,idx[z]])<=int(tot[z]))
            e_up=sum(1 for z in At1 for y in adj[z] if D[y]==t-2)
            e_lat=sum(1 for z in At1 for y in adj[z] if D[y]==t-1)
            e_down=sum(1 for z in At1 for y in adj[z] if D[y]==t and y not in B)
            e_esc=sum(1 for z in B for y in adj[z] if not (y in At1 or y in B))
            ok('Q3_sumbad',sumbad<=(t-1)*Delta**(t-2)*(e_up+e_lat+e_down+e_esc))
            ok('Q3_eup',e_up<=Delta*len(Nl[t-2]))
            latA=sum(1 for z in At1 for y in adj[z] if y in At1)//2
            ok('Q3_elat',e_lat<=2*latA+Delta*len(Rt1))
            ok('Q3_edown',e_down<=WAtmB)
            Hesc_toAp=sum(1 for z in B for y in Hadj[z] if y in Ap and y not in B)
            Hesc_toAs=sum(1 for z in B for y in Hadj[z] if y in Astar)
            Hesc_other=sum(1 for z in B for y in Hadj[z] if not (y in At1 or y in B or y in Ap or y in Astar or y in Rt1))
            ok('Q3_F4_noHesc_other',Hesc_other==0)
            ok('Q3_unbal',Hesc_toAp<=unbal); ok('Q3_Astar',Hesc_toAs<=J*len(Astar))
            ok('Q3_eesc',e_esc<=Delta*len(Rt1)+sum(Delta-len(Hadj[z]) for z in B)+unbal+J*len(Astar))
        # ---- Q4 class total
        cls=[x for x in C if x in At1 or x in B]
        totN=sum(int(Np[iv,idx[x]]) for x in cls)
        ok('Q4_identity',int(Np[iv].sum())==sum(k(x,t-1) for x in C if D[x]==t-1))
        ok('Q4_class',totN>=int(Np[iv].sum())-k(v,t-1)*(len(C)-len(cls)))
        # ---- Q5 D-set
        goodC={}
        Dm={}
        for mm in range(1,t):
            Am=[x for x in Nl[mm] if x in A]
            for x in Am:
                goodC[x]=(x in Cs) and (mm==1 or any(goodC.get(y,False) for y in adj[x] if y in A and D[y]==mm-1))
            Dm[mm]={x for x in Am if not goodC[x]}
        Dt=Dm[t-1]
        bound=sum(len([x for x in Bad if D[x]==i and x in A])*Delta**(t-1-i) for i in range(1,t))
        bound+=sum(Delta**(t-1-mm)*sum(Delta-len(Hadj[y]) for y in Nl[mm-1] if y in A and y in Cs) for mm in range(2,t-1))
        ok('Q5_Dset',len([x for x in Dt if x in VHs])<=bound)
        # ---- Q6 / Q7
        dy={y:sum(1 for z in Hadj[y] if z in Dt) for y in B}
        for y in B:
            if y in Cs: ok('Q6_geoB',Apow[t][iv,idx[y]]>=mA[y]-dy[y])
        for wv in C:
            L7=sum(max(Fr(0),lo-dy[y]) for y in adj[wv] if y in B and y in Cs)
            ok('Q7_At+1',Apow[t+1][iv,idx[wv]]>=L7)
        # ---- Q10 edge lemma_t
        lat={y:sum(1 for z in adj[y] if D[z]==D[y]) for y in gg if 1<=D[y]<=t-1}
        lhs=sum(int(Np[iv,idx[x]]) for x in adj[v] if x in Cs)
        rhs=sum(gg[y]*lat[y]*Dp**(t-1-D[y]) for y in lat)
        ok('Q10_edge',lhs<=rhs)
        ok('Q10_tele',sum(w[y]*lat[y]*Dp**(t-1-D[y]) for y in lat if y in A)<=j*Dp**(t-1)-Wt)
        for ell in range(1,t):
            ok('Q10_rlat',sum(r[y]*lat[y] for y in lat if D[y]==ell)<=len(R1)*Dp**(ell-1)*Delta)
        # ---- Q11
        S=[x for x in At1 if x in Cs and x not in Dt]
        for x in S: ok('Q11_S',Apow[t-1][iv,idx[x]]>=1)
        ok('Q11_Ssize',len(S)>=len([x for x in Cs if D[x]==t-1])-len(Rt1)-len([x for x in Dt if x in VHs]))
        # ---- Q13 / Q14
        nB={x:sum(1 for y in adj[x] if y in B and y in Cs) for x in C}
        for x in B:
            if x in Cs: ok('Q13_nB_B',nB[x]<=Delta-mA[x])
        SBCm=sum(mA[y] for y in B if y in Cs)
        ok('Q14_NB',sum(nB[x] for x in At1 if x in Cs)>=SBCm-Delta*len([x for x in Bad if x in At1]))
        balC=sum(1 for a,b in bal if a in Cs and b in Cs)
        ok('Q14_BB',sum(nB[x] for x in B if x in Cs)>=2*balC)
        ok('Q14_balC',balC>=len(bal)-Delta*len([x for x in B if x not in Cs]))
    return 1
def run(seed,Nrand,t):
    rng=random.Random(seed); inst=0
    fam=[]
    if t==4:
        fam=[('TC',gt.tutte_coxeter()),('W3',gt.gq_w(3)),('O4',g.kneser(7,3)),('C9[1]',gt.cycle_blowup(9,1)),('C9[2]',gt.cycle_blowup(9,2)),('C9[3]',gt.cycle_blowup(9,3))]
    elif t==3:
        fam=[('O4',g.kneser(7,3)),('PG2',g.pg2_incidence(2)),('PG3',g.pg2_incidence(3)),('C7[2]',gt.cycle_blowup(7,2))]
    elif t==5:
        fam=[('C11[1]',gt.cycle_blowup(11,1)),('C11[2]',gt.cycle_blowup(11,2))]
    for nm,adj in fam:
        E=list(g.edges_of(adj))
        for z,e,th in [(0.25,0.25,0.2),(0.5,0.4,0.0),(0.34,0.3,0.1)]:
            inst+=audit(adj,E,t,z,e,th,label=nm)
    O5=g.kneser(9,4) if t==4 else None
    for it in range(Nrand):
        k_=rng.random()
        if k_<0.25 and fam:   # perturbed: delete H-edges
            nm,adj=rng.choice(fam); H=[ed for ed in g.edges_of(adj) if rng.random()<rng.choice([0.7,0.85,0.95])]
        elif k_<0.35 and fam:  # perturbed G: add random edges (Δ may grow by 1), greedy t-clique
            nm,adj0=rng.choice(fam); adj=[set(a) for a in adj0]; D0=max(len(a) for a in adj)
            for _ in range(rng.randint(1,4)):
                a,b=rng.sample(range(len(adj)),2)
                if b not in adj[a] and len(adj[a])<=D0 and len(adj[b])<=D0: adj[a].add(b); adj[b].add(a)
            H=greedy_clique(adj,t,rng)
        elif k_<0.45 and O5 is not None:
            adj=O5; H=greedy_clique(adj,t,rng)
        elif k_<0.55:  # random regular (locally tree-like => balanced B at most roots)
            import networkx as nx
            d=rng.choice([3,3,4]); nn=rng.choice([40,50,60]) if d==3 else rng.choice([30,40])
            adj=gt.from_nx(nx.random_regular_graph(d,nn,seed=rng.randint(0,10**9))); H=greedy_clique(adj,t,rng)
        else:
            adj=rand_graph(rng.randint(10,26),rng.randint(3,6),rng.uniform(.3,.9),rng); H=max((greedy_clique(adj,t,rng) for _ in range(5)),key=len)
        if len(H)<3: continue
        inst+=audit(adj,H,t,rng.choice([0.25,0.4,0.5]),rng.choice([0.25,0.4]),rng.choice([0.0,0.1,0.2,0.3]),roots=(8 if len(adj)>45 else None))
    return inst
if __name__=='__main__':
    seed=int(sys.argv[1]); Nrand=int(sys.argv[2]); t=int(sys.argv[3]) if len(sys.argv)>3 else 4
    inst=run(seed,Nrand,t)
    print('t',t,'seed',seed,'instances',inst,'checks',sum(cnt.values()),'NO VIOLATION'); print(sorted(cnt.items()))
