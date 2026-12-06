# [VER934-9] Independent exact audit of LATERAL_2T (lateral graph L=H[B(v0)], Lemmas 2.1, 2.2, 4.1-4.4) on true t-cliques.
# Own code; graph helpers from my round-7/8 audit. Exact ints/Fractions. theta=1/5. Checks the RAW (pre-constant) form of
# every new deterministic step, the per-root lower chain, per-walk sign telescoping, pointwise/aggregated Lemma 4.4(1),
# the exact Lemma 4.4(2) identity and averaging. The inherited K-constant inputs (S1'-S4', Lemmas A, B) were audited in rounds 5-8.
import sys, random, itertools
import numpy as np
from fractions import Fraction as Fr
sys.path.insert(0,'/var/tmp/ver934-9'); sys.path.insert(0,'/workspace/research/HIGHPROFILE/theory/e934/verify')
from v_t3_audit import bfs_all, greedy, is_clique, blowup, tutte_coxeter, kneser, pg_inc, cycplus, edges_of, star_del
ST={}; STAT={}
TH=Fr(1,5); ETAS=(Fr(1,20),Fr(1,10),Fr(1,6)); MUS=(Fr(1,2),Fr(1),Fr(2))
def ok(name,c,info=""):
    s=ST.setdefault(name,[0,0]); s[0]+=1
    if not c:
        s[1]+=1
        if s[1]<=5: print("VIOLATION",name,info,file=sys.stderr,flush=True)
def st(k,v=1): STAT[k]=STAT.get(k,0)+v
MINR={}
def nbmats(Adj,L):   # non-backtracking walk count matrices N_1..N_L (exact int64)
    Adj=Adj.astype(np.int64); dg=np.diag(Adj.sum(1)); I=np.eye(len(Adj),dtype=np.int64)
    M=[I,Adj.copy()]
    if L>=2: M.append(Adj@Adj-dg)
    for k in range(3,L+1): M.append(M[-1]@Adj-M[-2]@(dg-I))
    return M
def instance(t,name,adj,Hedges,rng,maxroots=40):
    n=len(adj); D=bfs_all(adj); Delta=max(len(a) for a in adj); Dp=Delta-1; DT=Delta**(t-1)
    if D.max()>=99: return
    Hadj=[set() for _ in range(n)]
    for a,b in Hedges: Hadj[a].add(b); Hadj[b].add(a)
    EH=sorted({(min(a,b),max(a,b)) for a,b in Hedges})
    if len(EH)<2: return
    ok("H is a t-clique",is_clique(EH,D,t),name)
    S=[x for x in range(n) if Hadj[x]]; J=max(len(Hadj[x]) for x in S); deg=[len(h) for h in Hadj]
    Nt1=(D==t-1).astype(np.int64); Acom=Nt1@Nt1.T; nt1=Nt1.sum(1)
    AG=np.zeros((n,n),dtype=np.int64)
    for x in range(n):
        for y in adj[x]: AG[x,y]=1
    NG=nbmats(AG,t-1)[t-1]
    LV={}; BD={}
    def lv(v):
        if v in LV: return LV[v]
        lev=D[v]; U=sorted(Hadj[v]); j=len(U)
        N={d:[x for x in range(n) if lev[x]==d] for d in range(t+2)}
        A={0:{v},1:set(U)}
        for d in range(2,t+2): A[d]={x for x in N[d] if any(y in A[d-1] for y in adj[x])}
        R={d:set(N[d])-A[d] for d in range(1,t+2)}
        w={v:1}
        for u in U: w[u]=1
        for d in range(2,t+1):
            for x in A[d]: w[x]=sum(w[y] for y in adj[x] if y in A[d-1])
        r={x:1 for x in R[1]}
        for d in range(2,t+1):
            for x in N[d]: r[x]=sum(r.get(y,0) for y in adj[x] if lev[y]==d-1)
        p={x:sum(1 for y in adj[x] if lev[y]==lev[x]-1) for x in range(n)}
        lat={x:sum(1 for y in adj[x] if lev[y]==lev[x]) for x in range(n)}
        W={d:sum(w[x] for x in A[d]) for d in range(1,t+1)}
        X={d:sum(w[x]*(p[x]-1+lat[x]) for x in A[d]) for d in range(1,t)}
        LV[v]=dict(lev=lev,U=U,j=j,N=N,A=A,R=R,w=w,r=r,p=p,lat=lat,W=W,X=X); return LV[v]
    def bd(v,e1):
        if (v,e1) in BD: return BD[(v,e1)]
        L=lv(v); j=L['j']; w=L['w']; At=L['A'][t]; At1=L['A'][t-1]
        m={a:len(Hadj[a]&At1) for a in At}
        Ap={a for a in At if w[a]<(1-TH)*j}
        q={a:len(Hadj[a]&Ap) for a in Ap}; s={a:J-m[a]-q[a] for a in Ap}
        Ep=[(a,b) for a,b in EH if a in Ap and b in Ap]; Q={}
        for a,b in Ep:
            x,y,mm,nn=w[a],w[b],m[a],m[b]
            Q[(a,b)]=(2*J-x-y)*(x+y-j)+(x-y)**2+y*(x-mm)+x*(y-nn)+2*(x-mm)*(y-nn)
        lo,hi=(Fr(1,2)-e1)*j,(Fr(1,2)+e1)*j
        win=lambda a: lo<=w[a]<=hi and lo<=m[a]<=hi
        bal=[e for e in Ep if win(e[0]) and win(e[1])]; B=sorted(set(x for e in bal for x in e))
        dl={a:w[a]-Fr(j,2) for a in B}
        Sx={x:frozenset(u for u in L['U'] if D[u,x]==t-1) for x in B}
        BD[(v,e1)]=dict(m=m,Ap=Ap,q=q,s=s,Ep=Ep,Q=Q,bal=bal,B=B,Bs=set(B),dl=dl,Sx=Sx,lo=lo,hi=hi); return BD[(v,e1)]
    roots=S if len(S)<=maxroots else rng.sample(S,maxroots)
    st("instances")
    # ================= lower side at roots v0 =================
    for v in roots:
        L=lv(v); j=L['j']; U=L['U']; w=L['w']; At=L['A'][t]; ui={u:i for i,u in enumerate(U)}
        zeta=Fr(Delta-j,Delta)
        ok("L2.2 W_{k+1}<=Δ'W_k-X_k",all(L['W'][k+1]<=Dp*L['W'][k]-L['X'][k] for k in range(1,t)))
        ok("L2.2 ΣΔ'^{t-1-k}X_k<=jΔ'^{t-1}-W_t",sum(Dp**(t-1-k)*L['X'][k] for k in range(1,t))<=j*Dp**(t-1)-L['W'][t])
        ok("L2.2 X1=Σ_{N_H(v)}lat",L['X'][1]==sum(L['lat'][u] for u in U))
        for e1 in ETAS:
            b_=bd(v,e1); B=b_['B']; Bs=b_['Bs']; st("roots(v0,eta1)")
            if not B: continue
            st("B nonempty"); m=b_['m']; dl=b_['dl']; Sx=b_['Sx']; q=b_['q']; s=b_['s']
            balset=set(b_['bal']); EL=[(a,b) for a,b in EH if a in Bs and b in Bs]
            ok("E(L)=balanced edges",set(EL)==balset)
            if EL: st("L has edges")
            for x in B: ok("F2 w>=|S(x)|",w[x]>=len(Sx[x]))
            dfx={x:w[x]-len(Sx[x]) for x in B}
            for a,b in EL:
                ok("F2 S(x)∪S(y)=U",Sx[a]|Sx[b]==set(U))
                ok("L4.1 ||fx+fy||²=4|S∩S|<=4(w+w-j)",4*len(Sx[a]&Sx[b])<=4*(w[a]+w[b]-j))
                ok("L2.1 def(x)+def(y)<=w+w-j",dfx[a]+dfx[b]<=w[a]+w[b]-j)
            unb={a:len(Hadj[a]&(b_['Ap']-Bs)) for a in B}
            balsum=sum(w[a]+w[b]-j for a,b in EL)
            ok("L2.1 raw (1/2-η1)jΣdef<=Σ_bal(w+w-j)+(1/2+η1)j(Σs+Σunb)",b_['lo']*sum(dfx.values())<=balsum+b_['hi']*(sum(s[a] for a in B)+sum(unb.values())))
            ok("L2.1 2θjΣ_bal(w+w-j)<=ΣQ+",2*TH*j*balsum<=sum(b_['Q'].values()))
            ok("L2.1 Σ_B unb<=#unbal",sum(unb.values())<=len(b_['Ep'])-len(b_['bal']))
            if sum(dfx.values())>0: st("Σdef>0 (4.4(2) repair exercised)")
            # sign vectors and C
            F=np.array([[1 if u in Sx[x] else -1 for u in U] for x in B],dtype=np.int64); G=F.T@F; nB=len(B)
            Cfro=Fr(int((G*G).sum()),nB*nB); offC=Cfro-j
            for eta in (Fr(1,5*t),Fr(2,5*t),Fr(4,5*t),Fr(6,5*t),Fr(1,4)):
                Z0=[x for x in B if m[x]<(Fr(1,2)-eta)*Delta]; V1=[x for x in B if x not in set(Z0)]; Vs=set(V1)
                Dcap=(Fr(1,2)+eta)*Delta
                degL={x:sum(1 for y in Hadj[x] if y in Bs) for x in B}
                ok("L4.2(1) deg_L<=q<=Δ-m",all(degL[x]<=q[x]<=Delta-m[x] for x in B))
                ok("L4.2(1) Δ(L1)<=(1/2+η)Δ",all(sum(1 for y in Hadj[x] if y in Vs)<=Dcap for x in V1))
                etap=eta-zeta/2
                if etap>0:
                    for al in (Fr(1,2),Fr(7,10)):
                        ok("L4.2(2) x∈Z0 ⇒ -δ>αη'Δ or w-m>(1-α)η'Δ",all((-dl[x]>al*etap*Delta) or (w[x]-m[x]>(1-al)*etap*Delta) for x in Z0))
                        ok("L4.2(2) Markov |Z0|",len(Z0)<=sum(dl[x]**2 for x in B)/(al*etap*Delta)**2+Fr(sum(w[x]-m[x] for x in B))/((1-al)*etap*Delta))
                if Z0: st("Z0 nonempty")
                E1=[(a,b) for a,b in EL if a in Vs and b in Vs]
                ok("L4.2(3) |E(L)|-|E(L1)|<=Δ|Z0|",len(EL)-len(E1)<=Delta*len(Z0))
                if not V1: continue
                vi={x:i for i,x in enumerate(V1)}; A1=np.zeros((len(V1),len(V1)),dtype=np.int64)
                for a,b in E1: A1[vi[a],vi[b]]=A1[vi[b],vi[a]]=1
                dmax=int(A1.sum(1).max())
                Mt=nbmats(A1,t-1); Nw=Mt[t-1]; W1=int(Nw.sum())
                allw=int(np.linalg.matrix_power(A1,t-1).sum())
                ok("L4.2(4) Blakley-Roy",allw*len(V1)**(t-2)>=(2*len(E1))**(t-1))
                ok("L4.2(4) backtracking<=(t-2)|V1|D^{t-2}",allw-W1<=(t-2)*len(V1)*Dcap**(t-2))
                ok("NB symmetric",(Nw==Nw.T).all())
                Tt=(Nw>0).astype(np.int64); ST_=int(Tt.sum())
                if ST_>0: st("Σ_T>0")
                Bi=[B.index(x) for x in V1]
                for x in V1:
                    i=vi[x]; gx=x
                    ok("L4.3(1) N^L1<=N^G",all(Nw[i,vi[y]]<=NG[gx,y] for y in V1))
                    ok("L4.3(1) Σ_y N^G<=Δ(Δ-1)^{t-2}",int(NG[gx].sum())<=Delta*Dp**(t-2))
                    ok("L4.3(1) #{N^G>=1}>=|N_{t-1}(x)|",int((NG[gx]>0).sum())>=int(nt1[gx]))
                    ok("L4.3(1) Σ_y(N-1)+<=Δ^{t-1}κ(x)",int(np.maximum(Nw[i]-1,0).sum())<=DT-int(nt1[gx]))
                kap=sum(DT-int(nt1[x]) for x in V1)
                ok("L4.3(1) W1-Σ_T<=Δ^{t-1}Σκ",W1-ST_<=kap)
                # per-walk sign telescoping (enumerate NB walks of length t-1 in L1)
                sg=(-1)**(t-1); fl={x:F[B.index(x)] for x in V1}
                best={}; tot_walk=0; nwalk=0
                nbr={x:[y for y in Hadj[x] if y in Vs] for x in V1}
                def rec(path):
                    nonlocal tot_walk,nwalk
                    if len(path)==t:
                        x0,xe=path[0],path[-1]; terms=[int(((fl[path[r]]+fl[path[r+1]])**2).sum()) for r in range(t-1)]
                        tel=sum((-1)**r*(fl[path[r]]+fl[path[r+1]]) for r in range(t-1))
                        ok("L4.3(2) telescoping f_x0-σf_x_{t-1}=Σ(-1)^r(f_r+f_{r+1})",(tel==fl[x0]-sg*fl[xe]).all())
                        lhs=int(((fl[x0]-sg*fl[xe])**2).sum())
                        ok("L4.3(2) per-walk CS ||f_x0-σf_xe||²<=(t-1)Σ||f_r+f_r+1||²",lhs<=(t-1)*sum(terms))
                        k=(x0,xe); best[k]=min(best.get(k,10**18),sum(terms)); tot_walk+=sum(terms); nwalk+=1; return
                    for y in nbr[path[-1]]:
                        if len(path)>=2 and y==path[-2]: continue
                        rec(path+[y])
                for x in V1: rec([x])
                ok("NB walk count",nwalk==W1)
                ok("L4.3(2) ordered pairs with walks = Σ_T",len(best)==ST_)
                Eflip1=sum(4*len(Sx[a]&Sx[b]) for a,b in E1); Eflip=sum(4*len(Sx[a]&Sx[b]) for a,b in EL)
                ok("L4.3(2) Σ_walks Σ_r||.||²<=2(t-1)(Δ(L1)-1)^{t-2}E_flip(L1)",tot_walk<=2*(t-1)*max(dmax-1,0)**(t-2)*Eflip1)
                Lam=(t-1)**2*(Dcap-1)**(t-2)*Eflip; Lam_s=(t-1)**2*max(dmax-1,0)**(t-2)*Eflip1
                ok("L4.3(2) Λ(Δ(L1))<=Λ(D)",Lam_s<=Lam or Dcap<1)
                sgsum=sg*sum(int(fl[x]@fl[y]) for (x,y) in best)
                ok("L4.3(2) chosen-walk form σΣT<f,f> >= jΣ_T-(t-1)/2 Σ_best",sgsum>=j*ST_-Fr(t-1,2)*sum(best.values()))
                ok("L4.3(2) σΣT<f,f> >= jΣ_T-Λ",sgsum>=j*ST_-Lam_s)
                ok("L4.3(3) ||C||²/j²>=Σ_T/|B|²-2Λ/(j|B|²)",Fr(Cfro,j*j)>=Fr(ST_,nB*nB)-Fr(2*Lam_s,j*nB*nB))
                W1lo=Fr((2*len(E1))**(t-1),len(V1)**(t-2))-(t-2)*len(V1)*Dcap**(t-2)
                chain=(W1lo-kap-2*Lam/j)/(nB*nB)-Fr(1,j)
                ok("L4.3 per-root chain (1/j²)Σ_{u≠u'}C²>=[W1lo-Δ^{t-1}Σκ-2Λ/j]/|B|²-1/j",Fr(offC,j*j)>=chain)
                if chain>0: st("per-root lower chain positive")
                r_=float(Fr(offC,j*j))*2**t
                if eta==Fr(6,5*t): MINR[(t,'2^t·(1/j²)ΣC² min over roots with B≠∅')]=min(MINR.get((t,'2^t·(1/j²)ΣC² min over roots with B≠∅'),9e9),r_)
            # ---- kappa <= raw d2 for all x in S (|N_{t-1}(x)|Δ >= Σ_{B(x)} m) ----
        # ================= Lemma 4.4(2) at v0 =================
        for e1 in ETAS:
            b_=bd(v,e1); B=b_['B']
            if not B: continue
            nB=len(B); Sx=b_['Sx']; bb=Fr(nB,DT)
            F=np.array([[1 if u in Sx[x] else -1 for u in U] for x in B],dtype=np.int64); G=F.T@F
            chi=np.array([[1 if D[u,x]==t-1 else 0 for x in B] for u in U],dtype=np.int64)
            Mu=chi.sum(1); Du=[DT-int(Mu[i]) for i in range(j)]
            ok("4.4(2) D_u>=0",all(d>=0 for d in Du))
            dfs=sum(w[x]-len(Sx[x]) for x in B); WB=sum(w[x] for x in B)
            ok("4.4(2) ΣD_u=jΔ^{t-1}-W(B)+Σdef (exact)",sum(Du)==j*DT-WB+dfs)
            WAtB=sum(w[x] for x in At if x not in b_['Bs'])
            ok("4.4(2) jΔ^{t-1}-W(B)<=j(t-1)Δ^{t-2}+(jΔ'^{t-1}-W_t)+W(A_t∖B)",j*DT-WB<=j*(t-1)*Delta**(t-2)+(j*Dp**(t-1)-L['W'][t])+WAtB)
            ccom=chi@chi.T; sq=Fr(0)
            for i,u in enumerate(U):
                for k,u2 in enumerate(U):
                    if i==k: continue
                    a=Fr(int(Acom[u,u2]),DT); e=Fr(int(Acom[u,u2])-int(ccom[i,k]),DT); C=Fr(int(G[i,k]),nB)
                    du,du2=Fr(Du[i],DT),Fr(Du[k],DT)
                    ok("4.4(2) 0<=e<=min(d_u,d_u')",0<=e<=min(du,du2))
                    ok("4.4(2) identity C-(2a-1)=(2a-2)(2/b-1)+(2du+2du'-4e)/b",C-(2*a-1)==(2*a-2)*(2/bb-1)+(2*du+2*du2-4*e)/bb)
                    diff=abs(C-(2*a-1)); ok("4.4(2) pointwise",diff<=2*abs(2-bb)/bb+2*(du+du2)/bb)
                    ok("4.4(2) |C-(2a-1)|<=2",diff<=2); sq+=diff**2
                    eu=Fr(int(nt1[u])-int(Mu[i]),DT); eu2=Fr(int(nt1[u2])-int(Mu[k]),DT)
                    if diff>2*abs(2-bb)/bb+2*(eu+eu2)/bb: st("CONTROL: deficit-free (Neon L314-type) bound fails")
            dbar=Fr(sum(Du),j*DT)
            ok("4.4(2) average (1/j²)Σ(C-(2a-1))²<=4|2-b|/b+8d̄/b",sq/(j*j)<=4*abs(2-bb)/bb+8*dbar/bb)
            st("4.4(2) roots checked")
    # ================= Lemma 4.4(1): pivots u (all of S), raw =================
    for e1 in ETAS:
        sumT2=Fr(0); sumT1=Fr(0); nii=0; nT=0
        for v in S:
            Uv=sorted(Hadj[v])
            for u,u2 in itertools.permutations(Uv,2):
                a=Fr(int(Acom[u,u2]),DT); sumT2+=(a-Fr(1,2))**2; sumT1+=a-Fr(1,2); nT+=1
                if D[u,u2]==1: nii+=1
        ok("4.4 #triples<=Δ²|S|",nT<=Delta*Delta*len(S))
        # exact lower-count identity Σ_T aΔ^{t-1} = Σ_x Σ_v0 n(n-1)
        if e1==ETAS[0]:
            lhs=sum(int(Acom[u,u2]) for v in S for u,u2 in itertools.permutations(sorted(Hadj[v]),2))
            rhs=0
            for x in range(n):
                for v in S:
                    nn=sum(1 for u in Hadj[v] if D[u,x]==t-1); rhs+=nn*(nn-1)
            ok("4.4a lower count identity",lhs==rhs)
        lowsum=0
        for x in S:
            Lx=lv(x); bx=bd(x,e1); mx=bx['m']; Bx=bx['B']
            ok("κ<=d2 raw: Δ|N_{t-1}(x)|>=Δ|A_{t-1}(x)|>=Σ_{B(x)}m",Delta*int(nt1[x])>=Delta*len(Lx['A'][t-1])>=sum(mx[y] for y in Bx))
            for y in Bx:
                nn=sum(1 for u in Hadj[y] if D[u,x]==t-1); ok("4.4a n>=m_x on B(x)",nn>=mx[y])
            sm=sum(mx[y] for y in Bx); smm=sum(mx[y]*(mx[y]-1) for y in Bx)
            if Bx: ok("4.4a CS Σm(m-1)>=(Σm)²/|B|-Σm",smm>=Fr(sm*sm,len(Bx))-sm)
            ok("4.4a Σ_{B(x)}m<=Δ^t",sm<=Delta**t)
        RHSmu={mu:Fr(0) for mu in MUS}; wmtot=0
        for u in S:
            Lu=lv(u); j=Lu['j']; w=Lu['w']; lev=Lu['lev']; A=Lu['A']; p=Lu['p']; lat=Lu['lat']; r=Lu['r']
            bu=bd(u,e1); Bu=bu['Bs']; dl=bu['dl']
            rn={y:sum(1 for z in adj[y] if z in Lu['R'][t-1]) for y in A[t]}   # r(y) = #neighbours in R_{t-1} (note's definition)
            A2=sorted(A[2]); wP={}; Swb=Fr(0); Sws=Fr(0); Sws2=Fr(0); Sms=Fr(0); Sma=Fr(0); Sma2=Fr(0); Smabsf=Fr(0); badw=0
            tri=sum(1 for v0 in Hadj[u] for u2 in Hadj[v0] if u2!=u and D[u,u2]==1)
            ok("4.4a tri(u)<=X1(u)",tri<=Lu['X'][1])
            for u2 in A2:
                P={u2:1}; Pk={2:{u2:1}}
                for k in range(3,t+1):
                    nP={}
                    for z,cz in Pk[k-1].items():
                        for y in adj[z]:
                            if lev[y]==k: nP[y]=nP.get(y,0)+cz
                    ok("F1 rising paths stay in A",all(y in A[k] for y in nP)); Pk[k]=nP
                for k in range(2,t+1):
                    for y,c in Pk[k].items(): wP[y]=wP.get(y,0)+w[u2]*c
                PA=Pk[t]
                ok("4.4a Σ_{A_t}P<=Δ'^{t-2}",sum(PA.values())<=Dp**(t-2))
                bad=(p[u2]+lat[u2])*Dp**(t-2)+sum(c*(p[y]-1+lat[y])*Dp**(t-k) for k in range(3,t) for y,c in Pk[k].items())
                cls=sum(c*p[y] for y,c in PA.items())+bad
                ok("4.4a p<=w+r on A_t",all(p[y]<=w[y]+rn[y] for y in PA))
                mm=len(Hadj[u]&Hadj[u2]); ok("4.4a m<=w",mm<=w[u2]); wmtot+=w[u2]-mm
                d2=D[u,u2]==2; ok("4.4a A2 at distance 2",d2)
                a=Fr(int(Acom[u,u2]),DT)
                ok("4.4a classification aΔ^{t-1}<=class",int(Acom[u,u2])<=cls)
                sig=Fr(sum(c*dl[y] for y,c in PA.items() if y in Bu),DT)
                beta=Fr(sum(c*rn[y] for y,c in PA.items() if y in Bu)+Delta*sum(c for y,c in PA.items() if y not in Bu)+bad,DT)
                ok("4.4a a-1/2<=σ+β",a-Fr(1,2)<=sig+beta); ok("4.4a |σ|<=η1",abs(sig)<=e1); ok("β>=0",beta>=0)
                f=a-Fr(1,2)-sig; ok("4.4a |f|<=1/2+η1",abs(f)<=Fr(1,2)+e1)
                if (a-Fr(1,2))**2>Fr(1,16) and mm>0: st("(iii) pairs with |a-1/2|>1/4")
                Swb+=w[u2]*beta; Sws+=w[u2]*sig; Sws2+=w[u2]*sig*sig; badw+=w[u2]*bad
                Sms+=mm*sig; Sma+=mm*(a-Fr(1,2)); Sma2+=mm*(a-Fr(1,2))**2
            ok("4.4a weight identity Σ_{u'}w(u')P_{u'}(y)=w(y)",all(wP.get(y,0)==w[y] for k in range(2,t+1) for y in A[k]))
            ok("4.4a Σw·Bad=W2Δ'^{t-2}+Δ'ΣΔ'^{t-1-k}X_k",badw==Lu['W'][2]*Dp**(t-2)+Dp*sum(Dp**(t-1-k)*Lu['X'][k] for k in range(2,t)))
            Rt1=len(Lu['R'][t-1]); ok("4.4a |R_{t-1}|<=(Δ-j)Δ'^{t-2}",Rt1<=(Delta-j)*Dp**(t-2))
            ok("4.4a Σ_B wr<=(1/2+η1)jΔ|R_{t-1}|",sum(w[y]*rn[y] for y in Bu)<=(Fr(1,2)+e1)*j*Delta*Rt1)
            WAtB=sum(w[y] for y in A[t] if y not in Bu)
            ok("4.4a Σwβ raw",Swb<=Fr(sum(w[y]*rn[y] for y in Bu)+Delta*WAtB+j*Dp**(t-1)+Dp*(j*Dp**(t-1)-Lu['W'][t]),DT))
            ok("4.4a Σwσ identity",Sws==Fr(Fr(j,2)*sum(dl[y] for y in Bu)+sum(dl[y]**2 for y in Bu),DT))
            ok("4.4a Σwσ²<=Δ'^{t-2}Σ_B wδ²/Δ^{2(t-1)}",Sws2<=Fr(Dp**(t-2)*sum(w[y]*dl[y]**2 for y in Bu),DT*DT))
            ok("4.4a Σwσ²<=(1/2+η1)jΔ'^{t-2}Σδ²/Δ^{2(t-1)}",Sws2<=(Fr(1,2)+e1)*j*Dp**(t-2)*sum(dl[y]**2 for y in Bu)/(DT*DT))
            wm_u=sum(w[u2]-len(Hadj[u]&Hadj[u2]) for u2 in A2)
            ok("4.4a Σmσ<=Σwσ+η1Σ(w-m)",Sms<=Sws+e1*wm_u)
            if Sms>Sws: st("CONTROL: unrepaired Σmσ<=Σwσ fails")
            for mu in MUS:
                ok("4.4a per-pivot L1 trick",Sma2<=(1+mu)*(Fr(1,2)+e1)*(2*Swb-Sma+Sms)+(1+1/mu)*Sws2)
                RHSmu[mu]+=(1+mu)*(Fr(1,2)+e1)*(2*Swb+Sms)+(1+1/mu)*Sws2
        ok("4.4a Σ_u Σ_u'(w-m)<=Σ_v0 deg_H(Δ-deg_H)",wmtot<=sum(deg[v]*(Delta-deg[v]) for v in S))
        for mu in MUS:
            ok("4.4(1) GLOBAL raw Σ_T(a-1/2)²<=Σ_u[...]+(1+μ)(1/2+η1)(-Σ_T(a-1/2)+#ii/2)+#ii/4",
               sumT2<=RHSmu[mu]+(1+mu)*(Fr(1,2)+e1)*(-sumT1+Fr(nii,2))+Fr(nii,4))
        MINR[(t,'max Σ_T(a-1/2)²/(Δ²|S|)')]=max(MINR.get((t,'max Σ_T(a-1/2)²/(Δ²|S|)'),0),float(sumT2/(Delta*Delta*len(S))))
def addchords(adj,rng,k):
    adj=[list(a) for a in adj]; n=len(adj); Dm=max(len(a) for a in adj)+1
    for _ in range(k):
        x,y=rng.sample(range(n),2)
        if y not in adj[x] and len(adj[x])<Dm and len(adj[y])<Dm: adj[x].append(y); adj[y].append(x)
    return adj
def fam(t):
    if t==3: return [("O4",kneser(7,3)),("Petersen",kneser(5,2)),("Heawood",pg_inc(2)),("PG23",pg_inc(3)),("C7[2]",blowup(7,2)),("C7[3]",blowup(7,3))]
    if t==4: return [("TC",tutte_coxeter()),("C9[2]",blowup(9,2)),("C9[3]",blowup(9,3))]
    if t==5: return [("C11[2]",blowup(11,2)),("C11[3]",blowup(11,3))]
    return [("C13[2]",blowup(13,2)),("C13[3]",blowup(13,3))]
def latfam(t,rng):
    # root v, U={u1,u2}; binary trees of depth t-1 below u1,u2 (unique geodesics, w=1=j/2 at level t);
    # leaves joined by alternating lateral paths/cycles (S(x)∪S(y)=U), random pruning, random chords.
    adj=[[]]; side={}
    def add(p):
        x=len(adj); adj.append([p]); adj[p].append(x); return x
    U=[add(0),add(0)]; leaves={0:[],1:[]}
    for si,u in enumerate(U):
        fr=[u]
        for d in range(2,t+1):
            nf=[]
            for z in fr:
                for _ in range(2 if rng.random()>0.15 else 1): nf.append(add(z))
            fr=nf
        leaves[si]=fr
    a=leaves[0][:]; b=leaves[1][:]; rng.shuffle(a); rng.shuffle(b)
    seq=[x for pair in zip(a,b) for x in pair]
    lat=[]
    i=0
    while i<len(seq)-1:
        ln=rng.randint(t,max(t,min(len(seq)-i,3*t)))
        seg=seq[i:i+ln]
        for x,y in zip(seg,seg[1:]): lat.append((x,y))
        if rng.random()<0.3 and len(seg)>=4 and len(seg)%2==0: lat.append((seg[-1],seg[0]))
        i+=ln
    for x,y in lat:
        if y not in adj[x]: adj[x].append(y); adj[y].append(x)
    for _ in range(rng.randint(0,4)):
        x,y=rng.sample(range(len(adj)),2)
        if y not in adj[x] and len(adj[x])<4 and len(adj[y])<4: adj[x].append(y); adj[y].append(x)
    pri=[(0,U[0]),(0,U[1])]+lat+[(adj[x][0],x) for x in seq]
    return adj,pri
def run(t,seed,mode):
    rng=random.Random(seed)
    if mode=="lat":
        for it in range(120 if t<=4 else 60):
            adj,pri=latfam(t,rng); D=bfs_all(adj)
            if D.max()>=99: continue
            E=edges_of(adj); pri=[(min(a,b),max(a,b)) for a,b in pri]; rest=[e for e in E if e not in set(pri)]; rng.shuffle(rest)
            H=[]
            for a,b in pri+rest:
                if (a,b) in H: continue
                if all(min(D[a,c],D[a,d],D[b,c],D[b,d])<=t-1 for c,d in H): H.append((a,b))
            instance(t,f"lat{it}",adj,H,rng,maxroots=30)
            if it%10==9: print("lat",it,"n",len(adj),sum(s[0] for s in ST.values()),sum(s[1] for s in ST.values()),STAT,flush=True)
        print("lat done",sum(s[0] for s in ST.values()),sum(s[1] for s in ST.values()),STAT,flush=True); return
    if mode=="base":
        for name,adj in fam(t):
            E=edges_of(adj); Dd=bfs_all(adj)
            if not is_clique(E,Dd,t): E=greedy(E,Dd,t,rng); name+="-greedy"
            instance(t,name,adj,E,rng)
            n=len(adj); k=max(len(a) for a in adj)//2
            for rep in range(6):
                vs=rng.sample(range(n),rng.randint(1,3)); instance(t,f"{name}-star",adj,star_del(E,vs),rng)
            for frac in (0.05,0.15,0.3): instance(t,f"{name}-del{frac}",adj,[e for e in E if rng.random()>frac],rng)
            for kk in (2,5):   # added G-edges (lateral edges / triangles at low levels), then greedy clique
                adj2=addchords(adj,rng,kk); D2=bfs_all(adj2); E2=edges_of(adj2)
                instance(t,f"{name}-chord{kk}",adj2,greedy(E,D2,t,rng)+[],rng)
                instance(t,f"{name}-chord{kk}-g",adj2,greedy(E2,D2,t,rng),rng)
            print(name,"done",sum(s[0] for s in ST.values()),sum(s[1] for s in ST.values()),STAT,flush=True)
    elif mode=="cyc":
        for it in range(150 if t<=4 else 80):
            adj,cyc=cycplus(t,rng); D=bfs_all(adj)
            if D.max()>=99: continue
            E=edges_of(adj); rest=[e for e in E if e not in set(cyc)]; rng.shuffle(rest)
            H=list(cyc) if is_clique(cyc,D,t) else greedy(cyc,D,t,rng)
            for a,b in rest:
                if all(min(D[a,c],D[a,d],D[b,c],D[b,d])<=t-1 for c,d in H): H.append((a,b))
            instance(t,f"cyc{it}",adj,H,rng)
        print("cyc done",sum(s[0] for s in ST.values()),sum(s[1] for s in ST.values()),STAT,flush=True)
    else:
        for it in range(150 if t<=4 else 60):
            nn=rng.randint(14,30); Dm=rng.randint(3,4); adj=[[] for _ in range(nn)]
            pr=list(itertools.combinations(range(nn),2)); rng.shuffle(pr)
            for a,b in pr:
                if len(adj[a])<Dm and len(adj[b])<Dm and rng.random()<0.4: adj[a].append(b); adj[b].append(a)
            E=edges_of(adj)
            if not E: continue
            D=bfs_all(adj)
            if D.max()>=99: continue
            instance(t,f"rand{it}",adj,greedy(E,D,t,rng),rng)
        print("rand done",sum(s[0] for s in ST.values()),sum(s[1] for s in ST.values()),STAT,flush=True)
if __name__=="__main__":
    t=int(sys.argv[1]); seed=int(sys.argv[2]); mode=sys.argv[3]
    run(t,seed,mode)
    tot=sum(s[0] for s in ST.values()); bad=sum(s[1] for s in ST.values())
    for k,(a,b) in sorted(ST.items()): print(f"  {k}: {a} checks, {b} violations")
    print("STAT",STAT); print("MINR",MINR)
    print("TOTAL t",t,"seed",seed,mode,tot,"checks",bad,"violations",flush=True)
