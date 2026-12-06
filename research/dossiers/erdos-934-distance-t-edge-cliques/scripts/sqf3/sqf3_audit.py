# Round 8: t=3 port of the SQRT_FREE audit (adds t=3 graph families). CANDIDATE audit for notes/SQRT_FREE.md (Lemmas A-C, exact; plus all TGEN_L2 checks). Base: audit for notes/TGEN_L2.md (general t, run at t=4 and t=5; S=V(H), fixed theta=1/5, B at fixed width eta1).
# Exact Fractions/integers. Checks every NEW deterministic inequality at every root of H (sampled on big graphs):
#  T1 x+y>=j on E'=E_H(A'), |E_H(A')| <= J Δ'^{t-1}           T2 L1a-L1h at level t (as l2_audit), L1f branch-1 => balanced
#  T3 W(B) bound (L2.1), |B| two-sided, W_t <= jΔ'^{t-1}, A_{t-1}-cover, kappa_{t-1} >= cover, k_t >= |B|, rho identity
#  T4 Lemma P_t soft: fractional normal/excess decomposition of good walks; all-normal count <= Δ^{t-1} tau; Σ(good-normal) <= (t-1)Δ^{t-2}E_exc;
#     E_exc <= Σ_B[(w-j/2)^+ + (j/2-m)^+ + (Δ-j)/2]; bad-step part as T_GEN Q3 (kept: Σbad <= (t-1)Δ^{t-2}E_bad, E_bad pieces)
#  T5 D-set with S=V(H): |D_{t-1} ∩ V(H)| <= Σ_{m=1}^{t-3} Δ^{t-2-m} X_m(v); aggregate Σ_v Σ_m Δ^{t-2-m}X_m(v) <= (t-3)Δ^{t-2}Σ_y(Δ-deg_H y)
#  T6 (A^t)_{vy} >= m(y)-|N_H(y)∩D| on B, (A^t)_{vw} <= w+r, (A^{t+1})_{vw} >= Σ_{y∈N(w)∩B}(m(y)-d_y)^+, n_B sums, tangent split
#  T7 max root: |{a in A_t: w>=j/4}| <= |B| + 4W(A_t\B)/j ; |A_{<=t-1}| <= 1 + jΣ_{i<t-1}Δ'^i
import sys, random, math
sys.path.insert(0,'/workspace/research/HIGHPROFILE/theory/e934'); sys.path.insert(0,'/workspace/research/HIGHPROFILE/theory/e934/gen_t')
import numpy as np, graphs as g, graphs_t as gt
from fractions import Fraction as Fr
from approach2 import rand_graph, greedy_clique
INF=10**9; cnt={}
def sqf_checks(t,j,J,Delta,e1,Ep,bal,B,Ap,Aps,w,m,s,q,ssw,sQ,unb,At,At1,Hadj,adj):
    # Lemma A
    nonB=[a for a in Ap if a not in B]
    ok('A_qsum',sum(q[a] for a in nonB)<=2*unb)
    ok('A_W',TH*j*sum(w[a] for a in nonB)<=(1-TH)*j*2*unb+ssw)
    # Lemma B
    d={a:Fr(w[a])-Fr(j,2) for a in B}
    for a in B: ok('B_win',abs(d[a])<=e1*j)
    Sd=sum(d.values()); sq=sum((q[a]*d[a] for a in B),Fr(0)); s2=sum((d[a]**2 for a in B),Fr(0))
    swm=sum(((w[a]-m[a])*d[a] for a in B),Fr(0)); ssd=sum((s[a]*d[a] for a in B),Fr(0))
    ok('B_identity',(J-Fr(j,2))*Sd==sq+s2-swm+ssd)
    sxyj_bal=sum(w[a]+w[b]-j for a,b in bal)
    ok('B_qdelta',abs(sq)<=sxyj_bal+e1*j*unb)
    cc=max(Fr(1,2),e1/(2*TH))
    Q=lambda a,b,x,y,mm,nn:(2*J-x-y)*(x+y-j)+(x-y)**2+y*(x-mm)+x*(y-nn)+2*(x-mm)*(y-nn)
    for a,b in bal: ok('B_edge_d2',d[a]**2+d[b]**2<=cc*Q(a,b,w[a],w[b],m[a],m[b]))
    unbat={a:sum(1 for y in Hadj[a] if y in Aps and y not in B) for a in B}
    sBs=sum(s[a] for a in B)
    ok('B_L2',(Fr(1,2)-e1)*j*s2<=cc*sQ+e1*e1*j*j*(sBs+sum(unbat.values())))
    if not ((Fr(1,2)-e1)*j*s2<=cc*sQ+e1*e1*j*j*sBs): cnt['info_NeonL2form_fails']=cnt.get('info_NeonL2form_fails',0)+1
    Dp=Delta-1
    ok('B_Bhi',len(B)*j<=2*j*Dp**(t-1)-2*Sd if True else True)
    # Lemma C (E934-13 fix): exact recursion on L = A_{t-1} u B with G-edges A_{t-1}-B and B-B
    L=list(At1)+list(B); Bs=set(B)
    nb={z:sum(1 for y in adj[z] if y in Bs) for z in L}
    dA={z:sum(1 for y in adj[z] if y in At1) for z in B}
    for z in B: ok('C_m<=dBA<=w',m[z]<=dA[z]<=w[z])
    a_=lambda k: Fr(1,3)+Fr(2,3)*Fr(-1,2)**k
    cA=lambda k:a_(k); cB=lambda k:a_(k+1)
    g0={z:(1 if z in At1 else 0) for z in L}; h={z:Fr(0) for z in L}; hd={z:Fr(0) for z in L}
    gprev=g0; bsum_bound=Fr(Delta*len(At1)-sum(m[a] for a in B))+sum((w[a]-m[a])+Fr(Delta-j,2)+(Delta-J)+s[a]+unbat[a] for a in B)
    for k in range(1,t):
        gk={}
        for z in L:
            nbrs=[y for y in adj[z] if y in Bs] + ([y for y in adj[z] if y in At1] if z in Bs else [])
            gk[z]=sum(gprev[y] for y in nbrs)
        hk={z:Fr(gk[z],Delta**k)-(cB(k) if z in Bs else cA(k)) for z in L}
        bk={}
        for z in L:
            if z in Bs: bk[z]=Fr(-1,2)**(k-1)*(Fr(dA[z]-w[z],Delta)-Fr(Delta-j,2*Delta))+cB(k-1)*(Fr(dA[z]+nb[z],Delta)-1)
            else: bk[z]=-cB(k-1)*Fr(Delta-nb[z],Delta)
        uk={z:(Fr(-1,2)**(k-1)*d[z]/Delta if z in Bs else Fr(0)) for z in L}
        Ph=lambda f,z: Fr(sum(f[y] for y in ([y for y in adj[z] if y in Bs] + ([y for y in adj[z] if y in At1] if z in Bs else []))),Delta)
        for z in L: ok('C_recursion',hk[z]==Ph(h,z)+uk[z]+bk[z])
        ok('C_b1',sum(abs(x) for x in bk.values())*Delta<=bsum_bound)
        hd={z:Ph(hd,z)+uk[z] for z in L}
        h,gprev=hk,gk
    l1=sum(abs(x) for x in hd.values()); l2=sum(x*x for x in hd.values())
    ok('C_hd_l1',l1<=2*sum(abs(d[a]) for a in B)/Delta); ok('C_hd_l2',l2<=4*s2/Delta**2); ok('C_hd_inf',all(abs(x)<=2*e1*j/Delta for x in hd.values()))
    # |sum h_{t-1}| <= |sum h^delta| + ||h^b||_1 and |sum h^delta| <= 2|Sd|/Δ + 2 e1 (t-1) ||1-P1||_1
    defic=sum(Fr(Delta-nb[z]-(dA[z] if z in Bs else 0),Delta) for z in L)
    ok('C_sumhd',abs(sum(hd.values()))<=2*abs(Sd)/Delta+2*e1*j*(t-1)*defic/Delta)

def ok(n,c,info=''):
    cnt[n]=cnt.get(n,0)+1
    if not c: raise AssertionError(f'{n} VIOLATED {info}')
TH=Fr(1,5); ETAS=(Fr(1,20),Fr(1,10),Fr(1,6))
def audit(adj,E,t,roots=None,seed=0):
    E=[tuple(e) for e in E]; n=len(adj); Delta=max(len(a) for a in adj); Dp=Delta-1
    Hadj=[set() for _ in adj]
    for a,b in E: Hadj[a].add(b); Hadj[b].add(a)
    S=[x for x in range(n) if Hadj[x]]; Ss=set(S); J=max(len(Hadj[x]) for x in S)
    if len(S)<3: return 0
    dist={x:g.bfs(adj,[x]) for x in range(n)}
    idx={x:i for i,x in enumerate(S)}; As=np.zeros((len(S),len(S)),dtype=object)
    for x in S:
        for y in adj[x]:
            if y in Ss: As[idx[x],idx[y]]=1
    Apow=[np.identity(len(S),dtype=object)]
    for _ in range(t+1): Apow.append(Apow[-1].dot(As))
    AG=np.zeros((n,n),dtype=object)
    for x in range(n):
        for y in adj[x]: AG[x,y]=1
    k=lambda x,d: sum(1 for y in S if dist[x][y]==d)
    full=roots is None
    RS=S if full else random.Random(seed).sample(S,min(roots,len(S)))
    aggD=0
    xN=6*Fr(-1,2)**(t-1); xB=6*Fr(-1,2)**t; tauN=Fr(1,3)+Fr(2,3)*Fr(-1,2)**(t-1); tauB=Fr(1,3)+Fr(2,3)*Fr(-1,2)**t
    for v in RS:
        j=len(Hadj[v]); D=dist[v]; U_=sorted(Hadj[v])
        Aset=set(); R=set()
        for x in range(n):
            if D[x]>=INF: continue
            if x==v or any(dist[u][x]==D[x]-1 for u in U_): Aset.add(x)
            else: R.add(x)
        order=sorted([x for x in range(n) if D[x]<INF],key=lambda y:D[y])
        w={}; gg={v:1}
        for x in order:
            if x==v: continue
            gg[x]=sum(gg[y] for y in adj[x] if D[y]==D[x]-1)
            if x in Aset: w[x]=1 if D[x]==1 else sum(w[y] for y in adj[x] if y in Aset and D[y]==D[x]-1)
        Nl={d:[x for x in range(n) if D[x]==d] for d in range(t+2)}
        At=[x for x in Nl[t] if x in Aset]; At1=set(x for x in Nl[t-1] if x in Aset); Rt1=set(x for x in Nl[t-1] if x in R)
        R1=[x for x in Nl[1] if x in R]
        Ast={x for x in At if w[x]>=(1-TH)*j}; Ap=[x for x in At if x not in Ast]; Aps=set(Ap)
        m={a:sum(1 for y in Hadj[a] if y in At1) for a in At}
        q={a:sum(1 for y in Hadj[a] if y in Aps) for a in Ap}
        s={a:J-m[a]-q[a] for a in Ap}
        for a in Ap: ok('s>=0',s[a]>=0)
        fp={a:(Fr(3,2)*w[a]-m[a])/(J-m[a]) for a in Ap}
        dq=sum((s[a]*fp[a] for a in Ap),Fr(0))
        Ep=[(a,b) for a,b in E if a in Aps and b in Aps]
        ok('T1_EAp',len(Ep)<=J*Dp**(t-1))
        Qp={}; de=Fr(0)
        for a,b in Ep:
            x,y,mm,nn=w[a],w[b],m[a],m[b]
            Q=(2*J-x-y)*(x+y-j)+(x-y)**2+y*(x-mm)+x*(y-nn)+2*(x-mm)*(y-nn); Qp[(a,b)]=Q
            de+=Fr(Q,2*(J-mm)*(J-nn))
            ok('T1_xy>=j',x+y>=j); ok('L1a_edge',abs(Fr(x)-Fr(j,2))+abs(Fr(y)-Fr(j,2))<=abs(x-y)+(x+y-j))
            ok('L1d_edge',j*((x-mm)+(y-nn))<=8*Q)
        sQ=sum(Qp.values()); sxy2=sum((w[a]-w[b])**2 for a,b in Ep); sxyj=sum(w[a]+w[b]-j for a,b in Ep)
        ok('L1b',sxy2+2*TH*j*sxyj<=sQ); ok('L1b_S3',sQ<=2*J*J*de)
        ok('L1b_CS',sum(abs(w[a]-w[b]) for a,b in Ep)**2<=len(Ep)*sQ)
        ssw=sum(s[a]*w[a] for a in Ap); ok('L1c_S2',ssw<=2*J*dq)
        for a in Ap: ok('L1d_q+s',q[a]+s[a]>=TH*j)
        swm=sum(w[a]-m[a] for a in Ap)
        ok('L1d_sum',swm*TH*j<=Fr(8,j)*sQ+ssw)
        ok('L1e',len(Ep)<=len(E)-sum(m[a] for a in Ap))
        sabs=sum(abs(w[a]-w[b]) for a,b in Ep)
        Wt=sum(w[x] for x in At); ok('T3_Wt',Wt<=j*Dp**(t-1))
        # universal |x| bound (Neon E934-10): x = 9a - 3k_{t-1}(v) - 2k_{t-1}(w) + k_t(w) (over Δ^{t-1}) <= 3 + |S|/Δ^{t-1}, >= -5
        ktv=k(v,t-1)
        for wv in S:
            Np_=sum(1 for y in S if dist[v][y]==t-1 and dist[wv][y]==t-1)
            xx=Fr(9*Np_-3*ktv-2*k(wv,t-1)+k(wv,t),Delta**(t-1))
            ok('X_upper',xx<=3+Fr(len(S),Delta**(t-1))); ok('X_lower',xx>=-5)
        # D-set (S = V(H))
        goodc={}; Dm={}
        for mm in range(1,t):
            Am=[x for x in Nl[mm] if x in Aset]
            for x in Am: goodc[x]=(x in Ss) and (mm==1 or any(goodc.get(y,False) for y in adj[x] if y in Aset and D[y]==mm-1))
            Dm[mm]={x for x in Am if not goodc[x]}
        Dt=Dm[t-1]; DtH={x for x in Dt if x in Ss}
        Xm={mm:sum(Delta-len(Hadj[y]) for y in Nl[mm] if y in Aset and y in Ss) for mm in range(1,t)}
        bnd=sum(Delta**(t-2-mm)*Xm[mm] for mm in range(1,t-2))
        ok('T5_Dset',len(DtH)<=bnd); aggD+=bnd
        if DtH: ok('T5_Dnonempty',True)
        # geodesic / walk facts
        r={x:gg[x]-w.get(x,0) for x in gg}
        iv=idx[v]
        for x in Nl[t]:
            if x in Ss: ok('T6_At<=w+r',Apow[t][iv,idx[x]]<=w.get(x,0)+r[x])
        ok('T6_rsum',sum(r[x] for x in Nl[t])<=len(R1)*Dp**(t-1))
        for e1 in ETAS:
            lo,hi=(Fr(1,2)-e1)*j,(Fr(1,2)+e1)*j
            inwin=lambda a: lo<=w[a]<=hi and lo<=m[a]<=hi
            bal=[(a,b) for a,b in Ep if inwin(a) and inwin(b)]
            for e in Ep:
                if Qp[e]<=e1*e1*j*j and e1<=2*TH: ok('L1f_branch1',e in bal)
            unb=len(Ep)-len(bal); ok('L1f_count',unb*e1*e1*j*j<=sQ)
            B=set(x for e in bal for x in e)
            if not B: continue
            dev=sum(abs(Fr(w[a])-Fr(j,2)) for a in B); devp=sum(max(Fr(0),w[a]-Fr(j,2)) for a in B); devm=sum(max(Fr(0),Fr(j,2)-w[a]) for a in B)
            sBs=sum(s[a] for a in B)
            ok('L1g_sB',sBs*(Fr(1,2)-e1)*j<=ssw); ok('L1g_dev',dev*(Fr(1,2)-e1)*j<=sabs+sxyj+e1*j*sBs)
            Lmn=sum(max(Fr(0),Fr(j,2)-m[a]) for a in B); sBwm=sum(w[a]-m[a] for a in B)
            ok('L1h_Lm',Lmn<=dev+sBwm); ok('L1h_sBwm',sBwm*(Fr(1,2)-e1)*j<=Fr(8,j)*sQ+ssw)
            WB=sum(w[a] for a in B)
            if 2*J>j: ok('L2.1_WB',WB*(J-Fr(j,2))>=j*len(bal)-(Fr(1,2)+e1)*j*Lmn)
            ok('L2.2_Blo',len(B)>=Fr(2,j)*(WB-devp)); ok('L2.2_Bhi',len(B)<=Fr(2,j)*(Wt+devm))
            cover=sum(1 for x in At1 if x in Ss and any(y in B for y in Hadj[x]))
            ok('L2.2_cover',cover*Dp>=sum(m[a] for a in B))
            ok('L2.3_k_t-1',k(v,t-1)>=cover); ok('L2.3_k_t',k(v,t)>=len(B)); ok('L2.3_BsubS',B<=Ss)
            sqf_checks(t,j,J,Delta,e1,Ep,bal,B,Ap,Aps,w,m,s,q,ssw,sQ,unb,At,At1,Hadj,adj)
            kge=sum(1 for y in S if t+1<=dist[v][y]); nonB=sum(1 for y in S if dist[v][y]==t and y not in B)
            ok('L2.3_rho_id',kge+nonB==len(S)-sum(k(v,d) for d in range(t))-len(B))
            # ---- T4 Lemma P_t soft
            L=sorted(At1|B); li={x:i for i,x in enumerate(L)}; nL=len(L)
            Tg=np.zeros((nL,nL),dtype=object); Tn=np.zeros((nL,nL),dtype=object); Eexc=Fr(0)
            for z in L:
                if z in At1:
                    for y in adj[z]:
                        if y in B: Tg[li[z],li[y]]=1; Tn[li[z],li[y]]=Fr(1)
                else:
                    toA=[y for y in adj[z] if y in At1]; toB=[y for y in adj[z] if y in B]
                    nuA=min(Fr(1),Fr(Delta,2)/len(toA)) if toA else Fr(1); nuB=min(Fr(1),Fr(Delta,2)/len(toB)) if toB else Fr(1)
                    for y in toA: Tg[li[z],li[y]]=1; Tn[li[z],li[y]]=nuA
                    for y in toB: Tg[li[z],li[y]]=1; Tn[li[z],li[y]]=nuB
                    ex=max(Fr(0),len(toA)-Fr(Delta,2))+max(Fr(0),len(toB)-Fr(Delta,2)); Eexc+=ex
                    ok('T4_excess_vertex',ex<=max(Fr(0),w[z]-Fr(j,2))+max(Fr(0),Fr(j,2)-m[z])+Fr(Delta-j,2))
                    ok('T4_toA<=w',len(toA)<=w[z]); ok('T4_toB<=D-m',len(toB)<=Delta-m[z])
            endA=np.array([1 if z in At1 else 0 for z in L],dtype=object)
            good=endA.copy(); norm=np.array([Fr(x) for x in endA],dtype=object)
            for _ in range(t-1): good=Tg.dot(good); norm=Tn.dot(norm)
            tot_gn=Fr(0)
            for z in L:
                tz=tauN if z in At1 else tauB
                ok('T4_normal<=tau',norm[li[z]]<=Delta**(t-1)*tz)
                ok('T4_good>=normal',good[li[z]]>=norm[li[z]])
                tot_gn+=good[li[z]]-norm[li[z]]
            ok('T4_excess_total',tot_gn<=(t-1)*Delta**(t-2)*Eexc)
            # exact-M induction: g_k(z) <= Δ^k c_k^{s(z)} + e_k(z)
            aa=lambda r_: Fr(1,3)+Fr(2,3)*Fr(-1,2)**r_
            exBA={z:max(Fr(0),w[z]-Fr(j,2)) for z in B}; exBB={z:max(Fr(0),Fr(j,2)-m[z])+Fr(Delta-j,2) for z in B}
            gk={z:(1 if z in At1 else 0) for z in L}; ek={z:Fr(0) for z in L}
            for kk in range(1,t):
                gn={}; en={}
                for z in L:
                    if z in At1:
                        nb=[y for y in adj[z] if y in B]; gn[z]=sum(gk[y] for y in nb); en[z]=sum(ek[y] for y in nb)
                    else:
                        nb=[y for y in adj[z] if y in L]; gn[z]=sum(gk[y] for y in nb)
                        en[z]=Delta**(kk-1)*(aa(kk-1)*exBA[z]+aa(kk)*exBB[z])+sum(ek[y] for y in nb)
                    ck=aa(kk) if z in At1 else aa(kk+1)
                    ok('T4_exactM_pointwise',gn[z]<=Delta**kk*ck+en[z])
                gk,ek=gn,en
            CA=sum(aa(r_) for r_ in range(t-1)); CBc=sum(aa(r_+1) for r_ in range(t-1))
            ok('T4_exactM_total',sum(ek.values())<=Delta**(t-2)*(CA*sum(exBA.values())+CBc*sum(exBB.values())))
            # M_t cap split: W_exc := sum_B (A^t - j/2)^+ <= sum_B (w-j/2)^+ + r
            ok('T6_Mt_cap',sum(max(Fr(0),Apow[t][iv,idx[y]]-Fr(j,2)) for y in B)<=sum(exBA.values())+sum(r[y] for y in B))
            ok('T6_SBm_id',sum(m[y] for y in B)==WB-sBwm)
            # bad part, unchanged pieces (B fixed width)
            endN=np.array([1 if D[x]==t-1 else 0 for x in range(n)],dtype=object)
            totw=endN.copy()
            for _ in range(t-1): totw=AG.dot(totw)
            sumbad=sum(int(totw[z])-int(good[li[z]]) for z in L)
            e_up=sum(1 for z in At1 for y in adj[z] if D[y]==t-2); e_lat=sum(1 for z in At1 for y in adj[z] if D[y]==t-1)
            e_down=sum(1 for z in At1 for y in adj[z] if D[y]==t and y not in B)
            e_esc=sum(1 for z in B for y in adj[z] if not (y in At1 or y in B))
            ok('T4_sumbad',sumbad<=(t-1)*Delta**(t-2)*(e_up+e_lat+e_down+e_esc))
            ok('T4_edown',e_down<=sum(w[x] for x in At if x not in B))
            ok('T4_eesc',e_esc<=Delta*len(Rt1)+sum(Delta-len(Hadj[z]) for z in B)+unb+J*len(Ast))
            ok('T4_nonH',sum(Delta-len(Hadj[z]) for z in B)<=len(B)*(Delta-J)+sum(s[z] for z in B))
            # ---- T6
            dy={y:sum(1 for z in Hadj[y] if z in DtH) for y in B}
            for y in B: ok('T6_geoB',Apow[t][iv,idx[y]]>=m[y]-dy[y])
            nB={x:sum(1 for y in adj[x] if y in B) for x in S}
            for wv in S:
                Lw_=sum(max(0,m[y]-dy[y]) for y in adj[wv] if y in B)
                ok('T6_At+1',Apow[t+1][iv,idx[wv]]>=Lw_)
            ok('T6_SN',sum(nB[x] for x in At1 if x in Ss)>=sum(m[y] for y in B))
            ok('T6_SB',sum(nB[x] for x in B)>=2*len(bal))
            ok('T6_Dloss',sum(dy.values())<=Delta*len(DtH))
            if j==J:
                big=sum(1 for a in At if 4*w[a]>=j)
                ok('T7_big',big<=len(B)+Fr(4,j)*sum(w[x] for x in At if x not in B))
        if j==J: ok('T7_Ale',sum(1 for x in Aset if D[x]<=t-1)<=1+j*sum(Dp**i for i in range(t-1)))
    if full: ok('T5_aggregate',aggD<=(t-3)*Delta**(t-2)*sum(Delta-len(Hadj[y]) for y in S))
    return 1
def run(seed,Nrand,t):
    rng=random.Random(seed); inst=0
    if t==3: fam=[('O4',g.kneser(7,3)),('PG2_2',g.pg2_incidence(2)),('PG2_3',g.pg2_incidence(3)),('C7[1]',gt.cycle_blowup(7,1)),('C7[2]',gt.cycle_blowup(7,2)),('Pet',g.kneser(5,2))]
    elif t==4: fam=[('TC',gt.tutte_coxeter()),('W3',gt.gq_w(3)),('O4',g.kneser(7,3)),('C9[1]',gt.cycle_blowup(9,1)),('C9[2]',gt.cycle_blowup(9,2))]
    else: fam=[('C11[1]',gt.cycle_blowup(11,1)),('C11[2]',gt.cycle_blowup(11,2))]
    for nm,adj in fam: inst+=audit(adj,list(g.edges_of(adj)),t,roots=(10 if len(adj)>45 else None),seed=seed)
    for it in range(Nrand):
        k_=rng.random()
        if k_<0.4:
            nm,adj=rng.choice(fam); H=[ed for ed in g.edges_of(adj) if rng.random()<rng.choice([0.6,0.8,0.95])]
        elif k_<0.55:
            nm,adj0=rng.choice(fam); adj=[set(a) for a in adj0]; D0=max(len(a) for a in adj)
            for _ in range(rng.randint(1,4)):
                a,b=rng.sample(range(len(adj)),2)
                if b not in adj[a] and len(adj[a])<=D0 and len(adj[b])<=D0: adj[a].add(b); adj[b].add(a)
            H=greedy_clique(adj,t,rng)
        elif k_<0.8:
            import networkx as nx
            d=rng.choice([3,3,4]); nn=rng.choice([30,40,50]) if d==3 else rng.choice([24,30])
            adj=gt.from_nx(nx.random_regular_graph(d,nn,seed=rng.randint(0,10**9))); H=greedy_clique(adj,t,rng)
        else:
            adj=rand_graph(rng.randint(10,24),rng.randint(3,5),rng.uniform(.3,.9),rng); H=max((greedy_clique(adj,t,rng) for _ in range(4)),key=len)
        if len(H)<3: continue
        inst+=audit(adj,H,t,roots=(8 if len(adj)>45 else None),seed=seed+it)
    return inst
if __name__=='__main__':
    seed=int(sys.argv[1]); Nr=int(sys.argv[2]); t=int(sys.argv[3]) if len(sys.argv)>3 else 3
    inst=run(seed,Nr,t)
    print('t',t,'seed',seed,'instances',inst,'checks',sum(cnt.values()),'NO VIOLATION'); print(sorted(cnt.items()))
