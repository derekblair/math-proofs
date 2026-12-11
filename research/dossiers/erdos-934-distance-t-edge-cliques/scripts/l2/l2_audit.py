# CANDIDATE audit for notes/L2.md (t=3, S=V(H), fixed theta=1/5, B at fixed width eta1). Exact Fractions/integers.
# Checks every NEW deterministic inequality of L2.md at EVERY root of H (all degrees), eta1 in {1/20,1/10,1/6}:
#  L1a per-edge |x-j/2|+|y-j/2| <= |x-y|+(x+y-j), x+y>=j     L1b sum(x-y)^2 + 2 theta j sum(x+y-j) <= sumQ+ <= 2J^2 de'
#  L1c sum s w <= 2J dq'                                      L1d per edge (x-m)+(y-n) <= 8Q+/j ; q+s >= theta j on A'; sum_{A'}(w-m) bound
#  L1e |E_H(A')| <= |E(H)| - sum_{A'} m                       L1f Q+ <= eta1^2 j^2 => balanced ; #unbal <= sumQ+/(eta1^2 j^2)
#  L1g sum_B|w-j/2| bound ; sum_B s bound                     L1h sum_B (j/2-m)^+ <= sum_B|w-j/2| + sum_B(w-m) ; sum_B(w-m) bound
#  L2.1 W(B) >= [j #bal - (1/2+eta1) j sum_B(j/2-m)^+]/(J-j/2)    L2.2 |B| two-sided, A2-cover
#  L2.3 kappa_2, kappa_3, k>=4+|S cap N3 \ B|, sum(p-1) facts   L2.4 |{a in A': w>=j/4}| <= |B| + 4 W(A3\B)/j
#  L3.1 Lemma P with cap j/2 (pointwise, class bounds, E-sum)  L4.4 (A^4)_{vw} >= sum_{y in N(w) cap B} m(y); n_B sums; aggregated M4 lower bound
import sys, random
sys.path.insert(0,'/workspace/research/HIGHPROFILE/theory/e934')
from fractions import Fraction as Fr
import numpy as np, graphs as g
from approach2 import rand_graph, greedy_clique
INF=10**9; cnt={}
def ok(n,c,info=''):
    cnt[n]=cnt.get(n,0)+1
    if not c: raise AssertionError(f'{n} VIOLATED {info}')
TH=Fr(1,5); ETAS=(Fr(1,20),Fr(1,10),Fr(1,6))
def audit(adj,E,label='',roots=None,seed=0):
    E=[tuple(e) for e in E]; n=len(adj); Delta=max(len(a) for a in adj); Dp=Delta-1
    Hadj=[set() for _ in adj]
    for a,b in E: Hadj[a].add(b); Hadj[b].add(a)
    S=[x for x in range(n) if Hadj[x]]; Ss=set(S); J=max(len(Hadj[x]) for x in S)
    dist={x:g.bfs(adj,[x]) for x in S}
    idx={x:i for i,x in enumerate(S)}; A=np.zeros((len(S),len(S)),dtype=np.int64)
    for x in S:
        for y in adj[x]:
            if y in Ss: A[idx[x],idx[y]]=1
    A4=np.linalg.matrix_power(A,4)
    k={x:{d:sum(1 for y in S if dist[x][y]==d) for d in range(4)} for x in S}
    RS=S if roots is None else random.Random(seed).sample(S,min(roots,len(S)))
    for v in RS:
        j=len(Hadj[v]); D=dist[v]; U_=sorted(Hadj[v]); du=[g.bfs(adj,[u]) for u in U_]
        Aset=set(); R=set()
        for x in range(n):
            if D[x]==INF: continue
            if x==v or any(du[i][x]==D[x]-1 for i in range(j)): Aset.add(x)
            else: R.add(x)
        w={}
        for x in sorted(Aset,key=lambda y:D[y]):
            if x==v: continue
            w[x]=1 if D[x]==1 else sum(w[y] for y in adj[x] if y in Aset and D[y]==D[x]-1)
        N=lambda d:[x for x in range(n) if D[x]==d]
        N1,N2,N3=N(1),N(2),N(3); N1s,N2s=set(N1),set(N2)
        A3=[x for x in N3 if x in Aset]; A2=[x for x in N2 if x in Aset]; R2=[x for x in N2 if x in R]; R2s=set(R2)
        Ast={x for x in A3 if w[x]>=(1-TH)*j}; Ap=[x for x in A3 if x not in Ast]; Aps=set(Ap)
        m={a:sum(1 for y in Hadj[a] if y in Aset and D[y]==2) for a in A3}
        q={a:sum(1 for y in Hadj[a] if y in Aps) for a in Ap}
        s={a:J-m[a]-q[a] for a in Ap}
        for a in Ap: ok('s>=0',s[a]>=0)
        fp={a:(Fr(3,2)*w[a]-m[a])/(J-m[a]) for a in Ap}
        dq=sum(s[a]*fp[a] for a in Ap)
        Ep=[(a,b) for a,b in E if a in Aps and b in Aps]
        Qp={}; de=Fr(0)
        for a,b in Ep:
            x,y,mm,nn=w[a],w[b],m[a],m[b]
            Q=(2*J-x-y)*(x+y-j)+(x-y)**2+y*(x-mm)+x*(y-nn)+2*(x-mm)*(y-nn); Qp[(a,b)]=Q
            de+=Fr(Q,2*(J-mm)*(J-nn))
            ok('L1a_xy>=j',x+y>=j); ok('L1a_edge',abs(Fr(x)-Fr(j,2))+abs(Fr(y)-Fr(j,2))<=abs(x-y)+(x+y-j))
            ok('L1d_edge',j*((x-mm)+(y-nn))<=8*Q)
        sQ=sum(Qp.values()); sxy2=sum((w[a]-w[b])**2 for a,b in Ep); sxyj=sum(w[a]+w[b]-j for a,b in Ep)
        ok('L1b',sxy2+2*TH*j*sxyj<=sQ); ok('L1b_S3',sQ<=2*J*J*de)
        ssw=sum(s[a]*w[a] for a in Ap); ok('L1c_S2',ssw<=2*J*dq)
        for a in Ap: ok('L1d_q+s>=theta j',q[a]+s[a]>=TH*j)
        swm=sum(w[a]-m[a] for a in Ap)
        if j: ok('L1d_sum',swm<=(Fr(8,j)*sQ+ssw)/(TH*j))
        ok('L1e',len(Ep)<=len(E)-sum(m[a] for a in Ap))
        sabs=sum(abs(w[a]-w[b]) for a,b in Ep)
        W3=sum(w[x] for x in A3)
        for e1 in ETAS:
            lo,hi=(Fr(1,2)-e1)*j,(Fr(1,2)+e1)*j
            inwin=lambda a: lo<=w[a]<=hi and lo<=m[a]<=hi
            bal=[(a,b) for a,b in Ep if inwin(a) and inwin(b)]
            for e in Ep:
                if Qp[e]<=e1*e1*j*j and e1<=2*TH: ok('L1f_branch1',e in bal)
            unb=len(Ep)-len(bal)
            if j: ok('L1f_count',unb*e1*e1*j*j<=sQ)
            B=set(x for e in bal for x in e)
            if not B or j==0: continue
            dev=sum(abs(Fr(w[a])-Fr(j,2)) for a in B); devp=sum(max(Fr(0),w[a]-Fr(j,2)) for a in B); devm=sum(max(Fr(0),Fr(j,2)-w[a]) for a in B)
            sBs=sum(s[a] for a in B)
            ok('L1g_sB',sBs*(Fr(1,2)-e1)*j<=ssw)
            ok('L1g_dev',dev*(Fr(1,2)-e1)*j<=sabs+sxyj+e1*j*sBs)
            Lmn=sum(max(Fr(0),Fr(j,2)-m[a]) for a in B); sBwm=sum(w[a]-m[a] for a in B)
            ok('L1h_Lm',Lmn<=dev+sBwm); ok('L1h_sBwm',sBwm*(Fr(1,2)-e1)*j<=Fr(8,j)*sQ+ssw)
            WB=sum(w[a] for a in B)
            if 2*J>j: ok('L2.1_WB',WB*(J-Fr(j,2))>=j*len(bal)-(Fr(1,2)+e1)*j*Lmn)
            ok('L2.2_Blo',len(B)>=Fr(2,j)*(WB-devp)); ok('L2.2_Bhi',len(B)<=Fr(2,j)*(W3+devm)); ok('L2.2_W3',W3<=j*Dp*Dp)
            cover=sum(1 for x in A2 if any(y in B for y in Hadj[x]))
            ok('L2.2_cover',cover*Dp>=sum(m[a] for a in B))
            ok('L2.3_k2',k[v][2]>=cover); ok('L2.3_k3',k[v][3]>=len(B)); ok('L2.3_BsubS',B<=Ss)
            k4=sum(1 for y in S if dist[v][y]>=4); nonB=sum(1 for y in S if dist[v][y]==3 and y not in B)
            ok('L2.3_k4nonB',k4+nonB==len(S)-1-k[v][1]-k[v][2]-len(B))
            p={z:sum(1 for u in adj[z] if u in N1s) for z in N2}
            ok('L2.3_p',sum(p[z]-1 for z in N2)<=Delta*Dp-k[v][2])
            if j==J:
                big=sum(1 for a in A3 if 4*w[a]>=j); WnB=sum(w[x] for x in A3 if x not in B)
                ok('L2.4_count',big<=len(B)+Fr(4,j)*WnB); ok('L2.4_Ale2',1+len(N1)+len(N2)<=1+Delta*Delta)   # big over all of A3 (contains A'_DS), Neon E934-9 2.4
            # L3.1 Lemma P with cap j/2
            cap=Fr(j,2); latdeg={z:sum(1 for y in adj[z] if y in N2s) for z in N2}; Esum=0
            def N22(x1,x2): return sum(1 for y in S if dist[x1][y]==2 and dist[x2][y]==2)
            for w2 in range(n):
                if D[w2] not in (2,3): continue
                e=Delta*sum(1 for z in adj[w2] if z in N1s)+sum(latdeg[z] for z in adj[w2] if z in N2s)
                e+=sum(sum(1 for y in adj[z] if y in R2s) for z in adj[w2] if D[z]==3)
                e+=sum(max(Fr(0),w[z]-cap) for z in adj[w2] if z in Aset and D[z]==3); Esum+=e
                if w2 in Ss:
                    main=sum(min(Fr(w[z]),cap) for z in adj[w2] if z in Aset and D[z]==3); nn=N22(v,w2)
                    ok('L3.1_pointwise',nn<=main+e)
                    if D[w2]==2: ok('L3.1_N2class',nn<=cap*(Delta-1)+e)
                    if w2 in B: ok('L3.1_Bclass',nn<=cap*(Delta-m[w2])+e)
            latGN2=sum(latdeg.values())//2
            ok('L3.1_Esum',Esum<=Delta*sum(len(adj[u]) for u in N1)+Delta*2*latGN2+Delta*Delta*len(R2)+Delta*sum(max(Fr(0),w[z]-cap) for z in A3))
            # L4.4
            Bl=list(B); xv={}
            for w2 in S:
                xv[w2]=Fr(9*N22(v,w2)-3*k[v][2]-2*k[w2][2]+k[w2][3],Delta**2)
            nB={w2:sum(1 for y in adj[w2] if y in B) for w2 in S}
            for w2 in S:
                ok('L4.4_A4',int(A4[idx[v],idx[w2]])>=sum(m[y] for y in adj[w2] if y in B))
            ok('L4.4_nB_N2',sum(nB[w2] for w2 in S if D[w2]==2)>=sum(m[a] for a in B))
            ok('L4.4_nB_B',sum(nB[w2] for w2 in B)>=2*len(bal))
            lhs=sum(int(A4[idx[v],idx[w2]])*xv[w2]**2 for w2 in S)
            g1=lambda X: Fr(9,4)-3*abs(X-Fr(3,2)); g2=lambda X: Fr(9,16)-Fr(3,2)*abs(X+Fr(3,4))
            rhs=cap*sum(nB[w2]*g1(xv[w2]) for w2 in S if D[w2]==2)+cap*sum(nB[w2]*g2(xv[w2]) for w2 in B) \
                -Fr(9,4)*Delta*sum(max(Fr(0),cap-m[y]) for y in B)
            ok('L4.4_M4agg',lhs>=rhs)
            rhs2=cap*(Fr(9,4)*sum(nB[w2] for w2 in S if D[w2]==2)-3*Delta*sum(abs(xv[w2]-Fr(3,2)) for w2 in S if D[w2]==2)) \
                +cap*(Fr(9,16)*sum(nB[w2] for w2 in B)-Fr(3,2)*Delta*sum(abs(xv[w2]+Fr(3,4)) for w2 in B))-Fr(9,4)*Delta*Lmn
            ok('L4.4_M4agg_nB<=Delta',lhs>=rhs2)
            # L4.3 M3 split
            ok('L4.3_split',sum(w[a]*xv[a]**2 for a in B)<=cap*sum(xv[a]**2 for a in B)+sum(max(Fr(0),w[a]-cap)*xv[a]**2 for a in B))
    return 1
if __name__=='__main__':
    seed=int(sys.argv[1]) if len(sys.argv)>1 else 1; N=int(sys.argv[2]) if len(sys.argv)>2 else 30
    rng=random.Random(seed); inst=0
    O=g.kneser(7,3); inst+=audit(O,g.edges_of(O),'O4')
    for q_ in (2,3): P=g.pg2_incidence(q_); inst+=audit(P,g.edges_of(P),f'PG{q_}')
    for it in range(N):
        kk=rng.random()
        if kk<0.5:
            adj=rng.choice([O,g.pg2_incidence(2),g.pg2_incidence(3)]); H=[e for e in g.edges_of(adj) if rng.random()<rng.choice([0.6,0.8,0.95])]
        else:
            adj=rand_graph(rng.randint(10,20),rng.randint(3,6),rng.uniform(.3,.9),rng); H=greedy_clique(adj,3,rng)
        if len(H)<3: continue
        inst+=audit(adj,H)
    if '--witt' in sys.argv:
        W=g.witt_truncated(); EW=[e for e in g.edges_of(W) if rng.random()<0.97]; inst+=audit(W,EW,'Witt',roots=2,seed=seed)
    print('seed',seed,'instances',inst,'checks',sum(cnt.values()),'NO VIOLATION'); print(sorted(cnt.items()))
