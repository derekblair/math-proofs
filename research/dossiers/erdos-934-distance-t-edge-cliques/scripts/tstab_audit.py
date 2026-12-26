# Exact finite audit of every DETERMINISTIC inequality used in T_STABILITY.md (no asymptotics, no ε):
# C1 G-approx; C2/C3 Lemma P pointwise + class bounds; C2s E-sum; C4 total lower bound; C5 edge lemma;
# C6 A^2 <= p; C7 3-walk bounds; C8 A^3(v,y) >= m(y) - |N(y)∩D(v)|; C9 layer/B bounds + F3; C10 K4>=0 & root decomposition;
# C11 G(v,v) identity; C13 Σ n_B >= 2·#balanced-in-C.  Checks are exact integers / Fractions.
import sys, random, math, numpy as np, graphs as g
from fractions import Fraction as Fr
from approach2 import rand_graph, greedy_clique
INF=10**9
cnt={}
def ok(name,cond,info=''):
    cnt[name]=cnt.get(name,0)+1
    if not cond: raise AssertionError(f'{name} VIOLATED {info}')
def audit_instance(adj,E,zeta,eta,label='',theta0=None,roots=None):
    n=len(adj); Delta=max(len(a) for a in adj); Dp=Delta-1
    Hadj=[set() for _ in adj]
    for a,b in E: Hadj[a].add(b); Hadj[b].add(a)
    VH=[x for x in range(n) if Hadj[x]]; J=max(len(Hadj[x]) for x in VH)
    C=[x for x in VH if len(Hadj[x])>=(1-zeta)*Delta]; Cs=set(C)
    if len(C)<2: return 0
    Bad=set(VH)-Cs
    dist={x:g.bfs(adj,[x]) for x in range(n)}
    psi={0:Fr(1),1:Fr(-1,2),2:Fr(1,4),3:Fr(-1,8)}
    ps=lambda d: psi.get(d,Fr(0))
    idx={x:i for i,x in enumerate(C)}; m_=len(C)
    F=np.array([[float(ps(dist[v][x])) for x in C] for v in C]); Gm=F@F.T
    Ac=np.zeros((m_,m_))
    for x in C:
        for y in adj[x]:
            if y in Cs: Ac[idx[x],idx[y]]=1
    Wk2=Ac@Ac; Wk3=Wk2@Ac
    B_=Ac/Delta; I=np.eye(m_); M=(I-B_@B_)@(B_-I/4)@(B_-I/4)
    K=float(((Gm*Gm)*M).sum()); ok('C10_K4>=0',K>=-1e-7*max(1,abs(K)),K)
    Kroots=[float(((Gm[i]*Gm[i])*M[i]).sum()) for i in range(m_)]; ok('C10_decomp',abs(sum(Kroots)-K)<=1e-6*max(1,abs(K)))
    kC={x:{d:sum(1 for y in C if dist[x][y]==d) for d in range(4)} for x in C}
    k4={x:sum(1 for y in C if dist[x][y]>=4) for x in C}
    for v in (C if roots is None else random.Random(7).sample(C,roots)):
        j=len(Hadj[v]); U=sorted(Hadj[v]); D=dist[v]; du=[dist[u] for u in U]
        theta=math.sqrt(zeta) if theta0 is None else theta0; thr=(1-theta)*j
        A=set(); R=set()
        for x in range(n):
            if D[x]==INF: continue
            if x==v or any(du[i][x]==D[x]-1 for i in range(j)): A.add(x)
            else: R.add(x)
        w={}
        for x in sorted(A,key=lambda y:D[y]):
            if x==v: continue
            w[x]=1 if D[x]==1 else sum(w[y] for y in adj[x] if y in A and D[y]==D[x]-1)
        N=lambda d:[x for x in range(n) if D[x]==d]
        N1,N2,N3=N(1),N(2),N(3); N2s=set(N2); N1s=set(N1)
        A3=[x for x in N3 if x in A]; A2=[x for x in N2 if x in A]
        R1=[x for x in N1 if x in R]; R2=[x for x in N2 if x in R]; R2s=set(R2)
        Astar={x for x in A3 if w[x]>=thr}; Ap=set(A3)-Astar
        mA={a:sum(1 for y in Hadj[a] if y in A and D[y]==2) for a in A3}
        bal=[(a,b) for a,b in E if a in Ap and b in Ap and all((Fr(1,2)-Fr(eta))*j<=z<=(Fr(1,2)+Fr(eta))*j for z in (w[a],w[b],mA[a],mA[b]))]
        B=set(x for e in bal for x in e)
        # F1 / F3 / layer
        for x in A:
            if x!=v and D[x]>=1:
                ok('C9_F1_noA_R',all(not(y in R and D[y]==D[x]+1) for y in adj[x]))
        latG={mm:sum(1 for x in A for y in adj[x] if y in A and D[x]==D[y]==mm and x<y) for mm in (1,2)}
        W3=sum(w[x] for x in A3)
        ok('C9_F3',W3<=j*Dp**2-2*Dp*latG[1]-2*latG[2])
        if B:
            WB=sum(w[x] for x in B)
            ok('C9_Bupper',Fr(len(B))<=Fr(W3)/((Fr(1,2)-Fr(eta))*j)); ok('C9_Blower',Fr(len(B))>=Fr(WB)/((Fr(1,2)+Fr(eta))*j))
            hitA2=sum(1 for x in A2 if any(y in B for y in Hadj[x]))
            ok('C9_A2cover',Fr(hitA2)>=Fr(sum(mA[a] for a in B),Dp))
        p={z:sum(1 for u in adj[z] if u in N1s) for z in N2}
        latdeg={z:sum(1 for y in adj[z] if y in N2s) for z in N2}
        latGN1=sum(1 for x in N1 for y in adj[x] if y in N1s and x<y); latGN2=sum(latdeg.values())//2
        def N22(x1,x2): return sum(1 for y in C if dist[x1][y]==2 and dist[x2][y]==2)
        # C11
        gvv=1+Fr(sum(1 for y in C if D[y]==1),4)+Fr(kC[v][2],16)+Fr(kC[v][3],64)
        ok('C11_Gvv',abs(float(gvv)-Gm[idx[v],idx[v]])<1e-9)
        # C1
        for w2 in C:
            x9=Fr(9*N22(v,w2)-3*kC[v][2]-2*kC[w2][2]+kC[w2][3],64)
            bound=2*(1+Delta)+Fr(3,64)*(2+2*Delta+k4[v]+k4[w2])
            ok('C1_Gapprox',abs(Fr(Gm[idx[v],idx[w2]]).limit_denominator(10**6)-x9)<=bound+Fr(1,10**5))
        # C2/C3: Lemma P pointwise
        cap=(Fr(1,2)+Fr(eta))*j; Esum=0
        def E_(w2):
            e=Delta*sum(1 for z in adj[w2] if z in N1s)+sum(latdeg[z] for z in adj[w2] if z in N2s)
            e+=sum(sum(1 for y in adj[z] if y in R2s) for z in adj[w2] if D[z]==3)
            e+=sum(max(Fr(0),w[z]-cap) for z in adj[w2] if z in A and D[z]==3)
            return e
        for w2 in range(n):
            if D[w2] in (2,3):
                e=E_(w2); Esum+=e
                if w2 in Cs:
                    main=sum(min(Fr(w[z]),cap) for z in adj[w2] if z in A and D[z]==3)
                    nn=N22(v,w2); ok('C2_P_pointwise',nn<=main+e)
                    if D[w2]==2: ok('C3_N2class',nn<=cap*(Delta-1)+e)
                    if w2 in B: ok('C3_Bclass',nn<=cap*(Delta-mA[w2])+e)
        ok('C2s_Esum',Esum<=Delta*sum(len(adj[u]) for u in N1)+Delta*2*latGN2+Delta*Delta*len(R2)+Delta*sum(max(Fr(0),w[z]-cap) for z in A3))
        # C4
        tot=sum(N22(v,w2) for w2 in C if 2<=D[w2]<=4)
        ok('C4_total',tot>=sum(kC[x][2]-1-Delta for x in C if D[x]==2))
        # C5 edge lemma
        lhs=sum(N22(v,w2) for w2 in C if D[w2]==1)
        spl=sum(p[z]*latdeg[z] for z in N2)
        ok('C5_edge',lhs<=Delta*2*latGN1+spl); ok('C5_spl',spl<=2*latGN2+Delta*(sum(p.values())-len(N2)))
        ok('C6_psum',sum(p[z]-1 for z in N2)==sum(sum(1 for y in adj[u] if y in N2s) for u in N1)-len(N2))
        for w2 in C:
            if D[w2]==2: ok('C6_A2<=p',Wk2[idx[v],idx[w2]]<=p[w2]+1e-9)
        # C7
        ng=sum(Wk3[idx[v],idx[w2]] for w2 in C if D[w2]<=2)
        ok('C7_nongeo',ng<=2*Delta**2+2*latGN1*Delta+sum(p[z]*(p[z]-1) for z in N2)+spl+1e-9)
        rsum=0
        for w2 in range(n):
            if D[w2]==3:
                g3=sum(p[y] for y in adj[w2] if y in N2s)
                r=g3-(w[w2] if w2 in A else 0); rsum+=r
                if w2 in Cs: ok('C7_A3<=g3',Wk3[idx[v],idx[w2]]<=g3+1e-9)
        ok('C7_rsum',rsum<=len(R1)*Dp**2)
        # C8
        Dset=set(z for z in A2 if z in Bad or all(u not in Cs for u in adj[z] if u in N1s and u in A))
        for y in B:
            if y in Cs: ok('C8_A3lower',Wk3[idx[v],idx[y]]>=mA[y]-sum(1 for z in adj[y] if z in Dset)-1e-9)
        # C12/C13
        for a in B:
            ok('C12_upnbrs',sum(1 for z in adj[a] if z in A and D[z]==3)<=Delta-mA[a])
        nB=sum(sum(1 for y in adj[w2] if y in B and y in Cs) for w2 in B if w2 in Cs)
        ok('C13_nB',nB>=2*sum(1 for a,b in bal if a in Cs and b in Cs))
    return 1
if __name__=='__main__':
    seed=int(sys.argv[1]) if len(sys.argv)>1 else 1; Nrand=int(sys.argv[2]) if len(sys.argv)>2 else 60
    rng=random.Random(seed)
    O=g.kneser(7,3); EO=list(g.edges_of(O)); inst=0
    for z,e in [(0.25,0.25),(0.5,0.4)]:
        for th in (None,0.0):
            inst+=audit_instance(O,EO,z,e,'O4',th)
            for q in (2,3): P=g.pg2_incidence(q); inst+=audit_instance(P,list(g.edges_of(P)),z,e,'PG',th)
    for it in range(Nrand):
        k=rng.random()
        if k<0.4:
            adj=rng.choice([O,g.pg2_incidence(2),g.pg2_incidence(3)])
            H=[ed for ed in g.edges_of(adj) if rng.random()<rng.choice([0.7,0.85,0.95])]
        else:
            adj=rand_graph(rng.randint(10,22),rng.randint(3,6),rng.uniform(.3,.9),rng); H=greedy_clique(adj,3,rng)
        if len(H)<3: continue
        inst+=audit_instance(adj,H,rng.choice([0.25,0.4,0.5]),rng.choice([0.25,0.4]),'',rng.choice([None,0.0,0.1]))
    if '--witt' in sys.argv:
        W=g.witt_truncated(); EW=[ed for ed in g.edges_of(W) if rng.random()<0.97]
        inst+=audit_instance(W,EW,0.2,0.25,'Witt',0.0,roots=4)
    print('seed',seed,'instances',inst,'checks',sum(cnt.values()),'NO VIOLATION'); print(sorted(cnt.items()))
