# [VER934-6] independent exact audit of the NEW deterministic steps of notes/TGEN_L2.md at t = 4,5,6,
# plus my general-t DS-3 chain. Own code (only bfs_all from my round-1 v_graphs.py). S = V(H). Exact ints/Fractions.
# D-set forcing: H-star deletions (all H-edges at chosen vertices removed), whole-blob deletions in cycle blow-ups.
import sys, random, itertools
import numpy as np
from fractions import Fraction as Fr
sys.path.insert(0,'/workspace/research/HIGHPROFILE/theory/e934/verify')
from v_graphs import bfs_all
ST={}; DSTAT={"roots":0,"Dnonempty":0,"D_t-1_in_S_nonempty":0}
NC=False   # non-clique mode: only clique-free (pure graph/algebra) checks G3.2-G6 are kept
def ok(name,c,info=""):
    if NC:
        if not name.startswith(("G3.2","G3.3","G3.4","G4","G5","G6")) or name.startswith(("G5 F4","G5 esc")): return
        name="NC:"+name
    s=ST.setdefault(name,[0,0]); s[0]+=1
    if not c:
        s[1]+=1
        if s[1]<=5: print("VIOLATION",name,info,file=sys.stderr,flush=True)
def a_(h): return Fr(1,3)+Fr(2,3)*Fr(-1,2)**h
def sqrt_le(l,rad): return l<=0 or l*l<=rad
ETAS=(Fr(1,20),Fr(1,10),Fr(1,6)); THETAS=(Fr(1,5),Fr(1,10))
def edges_of(adj): return sorted({(min(a,b),max(a,b)) for a in range(len(adj)) for b in adj[a]})
def greedy(E,D,t,rng):
    E=E[:]; rng.shuffle(E); H=[]
    for a,b in E:
        if all(min(D[a,c],D[a,d],D[b,c],D[b,d])<=t-1 for c,d in H): H.append((a,b))
    return H
def is_clique(E,D,t): return all(min(D[a,c],D[a,d],D[b,c],D[b,d])<=t-1 for (a,b),(c,d) in itertools.combinations(E,2))
def blowup(L,k):
    adj=[[] for _ in range(L*k)]
    for i in range(L):
        for a in range(k):
            for b in range(k):
                x,y=i*k+a,((i+1)%L)*k+b; adj[x].append(y); adj[y].append(x)
    return adj
def tutte_coxeter():   # incidence graph of W(2)=GQ(2,2): points of PG(3,2), totally isotropic lines
    pts=[v for v in itertools.product((0,1),repeat=4) if any(v)]
    f=lambda u,v:(u[0]*v[1]+u[1]*v[0]+u[2]*v[3]+u[3]*v[2])%2
    lines=set()
    for u,v in itertools.combinations(pts,2):
        if f(u,v)==0: lines.add(frozenset([u,v,tuple((a+b)%2 for a,b in zip(u,v))]))
    lines=sorted(lines,key=sorted); P=len(pts); adj=[[] for _ in range(P+len(lines))]
    for l,L in enumerate(lines):
        for p in L: i=pts.index(p); adj[i].append(P+l); adj[P+l].append(i)
    return adj
def instance(t,name,adj,Hedges,rng,maxroots=None):
    n=len(adj); D=bfs_all(adj); Delta=max(len(a) for a in adj); Dp=Delta-1
    Hadj=[set() for _ in range(n)]
    for a,b in Hedges: Hadj[a].add(b); Hadj[b].add(a)
    EH=sorted({(min(a,b),max(a,b)) for a,b in Hedges}); nE=len(EH)
    if nE<2: return
    ok("H is a t-clique",is_clique(EH,D,t),name)
    S=[x for x in range(n) if Hadj[x]]; Ss=set(S); nS=len(S); pos={x:i for i,x in enumerate(S)}
    J=max(len(Hadj[x]) for x in S); deg=[len(h) for h in Hadj]
    AG=np.zeros((n,n),dtype=np.int64)
    for x in range(n):
        for y in adj[x]: AG[x,y]=1
    AS=AG[np.ix_(S,S)]; ASp=[np.eye(nS,dtype=np.int64)]
    for _ in range(t+1): ASp.append(ASp[-1]@AS)
    DS_=D[np.ix_(S,S)]; Dt1=(DS_==t-1).astype(np.int64); NP=Dt1@Dt1.T
    kd=lambda i,d: int((DS_[i]==d).sum())
    Lfun=lambda j: (Delta-j)*sum(Dp**m for m in range(1,t))+j*sum(Dp**i for i in range(t-1))+Fr(3,2)*j*Dp**(t-1)
    LD=Lfun(Delta); ok("|E(H)|<=L(Δ)<=1.5Δ^t",nE<=LD<=Fr(3,2)*Delta**t,name)
    defsum=sum(Delta-deg[y] for y in S)
    roots=S if not maxroots else list(dict.fromkeys(rng.sample(S,min(maxroots,nS))+[x for x in S if deg[x]==J][:1]))
    aggD=0; aggXbound=0
    for v in roots:
        iv=pos[v]; j=deg[v]; lev=D[v]; U=sorted(Hadj[v]); Uf=D[U].min(axis=0)
        N={d:[x for x in range(n) if lev[x]==d] for d in range(t+2)}
        A={1:set(U)}
        for d in range(2,t+1): A[d]={x for x in N[d] if Uf[x]==d-1}
        R={d:set(N[d])-A[d] for d in range(1,t+1)}
        w={u:1 for u in A[1]}
        for d in range(2,t+1):
            for x in A[d]: w[x]=sum(w[y] for y in adj[x] if y in A[d-1])
        r={x:1 for x in R[1]}
        for d in range(2,t+1):
            for x in N[d]: r[x]=sum(r.get(y,0) for y in adj[x] if lev[y]==d-1)
        At=A[t]; At1=A[t-1]
        m={a:len(Hadj[a]&At1) for a in At}; Wt=sum(w[a] for a in At)
        ok("F3 Wt<=jΔ'^(t-1)",Wt<=j*Dp**(t-1))
        zeta=Fr(Delta-j,Delta)
        # ---- G4 D-set ----
        cg={1:set(A[1])}
        for d in range(2,t):
            cg[d]={u for u in A[d] if u in Ss and any(y in cg[d-1] for y in adj[u])}
        Dm={d:A[d]-cg[d] for d in range(1,t)}
        X={d:sum(Delta-deg[y] for y in A[d] if y in Ss) for d in range(1,t)}
        ok("G4 D_1 empty",not Dm[1])
        for d in range(2,t-1): ok("G4 |D_m|<=Δ|D_{m-1}|+X_{m-1}",len(Dm[d])<=Delta*len(Dm[d-1])+X[d-1])
        DS1=Dm[t-1]&Ss
        ok("G4 |D_{t-1}∩S|<=Δ|D_{t-2}|",len(DS1)<=Delta*len(Dm[t-2]))
        bnd=sum(Delta**(t-2-d)*X[d] for d in range(1,t-2))
        ok("G4 |D_{t-1}∩S|<=Σ Δ^{t-2-m}X_m",len(DS1)<=bnd)
        aggD+=len(DS1); aggXbound+=bnd
        DSTAT["roots"]+=1; DSTAT["Dnonempty"]+=any(Dm[d] for d in Dm); DSTAT["D_t-1_in_S_nonempty"]+=bool(DS1)
        for x in At1:
            if x in Ss and x not in Dm[t-1]: ok("G4 chain-good ⇒ (A_S^{t-1})_{vw}>=1",ASp[t-1][iv,pos[x]]>=1)
        for x in At:
            if x in Ss:
                ok("G6 (A_S^t)_{vy}<=w+r",ASp[t][iv,pos[x]]<=w[x]+r.get(x,0))
                ok("G6 (A_S^t)_{vy}>=m-|N_H∩D|",ASp[t][iv,pos[x]]>=m[x]-len(Hadj[x]&DS1))
        ok("G6 Σr on level t<=|R1|Δ'^{t-1}",sum(r.get(x,0) for x in N[t])<=len(R[1])*Dp**(t-1))
        ok("|R_{t-1}|<=|R1|Δ'^{t-2}",len(R[t-1])<=len(R[1])*Dp**(t-2))
        # universal x range and a<=min κ
        kt1=[kd(i,t-1) for i in range(nS)]; kt=[kd(i,t) for i in range(nS)]
        xv={x:Fr(9*int(NP[iv,pos[x]])-3*kt1[iv]-2*kt1[pos[x]]+kt[pos[x]],Delta**(t-1)) for x in S}
        Xa=3+Fr(nS,Delta**(t-1))
        ok("G6 x in [-5, 3+|S|/Δ^{t-1}]",all(-5<=xv[x]<=Xa for x in S))
        ok("G6 N'<=min(k_{t-1}(v),k_{t-1}(w))",all(NP[iv,pos[x]]<=min(kt1[iv],kt1[pos[x]]) for x in S))
        # ---- DS-3 at max roots, theta=0 ----
        if j==J:
            Ast={a for a in At if w[a]>=j}; Ap=At-Ast
            q={a:len(Hadj[a]&Ap) for a in Ap}; s={a:J-m[a]-q[a] for a in Ap}
            dq=sum(s[a]*(Fr(3,2)*w[a]-m[a])/(J-m[a]) for a in Ap); de=Fr(0)
            for a,b in EH:
                if a in Ap and b in Ap:
                    x,y,mm,nn=w[a],w[b],m[a],m[b]
                    de+=Fr((2*J-x-y)*(x+y-j)+(x-y)**2+y*(x-mm)+x*(y-nn)+2*(x-mm)*(y-nn),2*(J-mm)*(J-nn))
            dst=sum(Fr(3,2)*w[a]-J for a in Ast)
            D0=(Delta-j)*(Fr(Dp**(t-1),2)+1); D1=j*Dp**(t-1)-Wt; bud=LD-nE
            ok("DS S1 general t: D0+D1+δq+δe+δ*<=L(Δ)-|E|",D0+D1+dq+de+dst<=bud,name)
            ok("DS L(Δ)-L(j)=D0",LD-Lfun(j)==D0)
            ok("DS W(A*)<=2δ*",sum(w[a] for a in Ast)<=2*dst)
            ok("DS2 Σ(w-m)<=8δq+16δe",sum(w[a]-m[a] for a in Ap)<=8*dq+16*de)
            Xs=[a for a in Ap if 4*w[a]>=j]
            ok("DS |A_{t-1}|<=jΔ'^{t-2}",len(At1)<=j*Dp**(t-2))
            ok("DS Σ_X s<=8Jδq/j",sum(s[a] for a in Xs)*j<=8*J*dq)
            ok("DS (Δ-J)|X|<=8D0",(Delta-J)*len(Xs)<=8*D0)
            dA=sum(Delta-deg[x] for x in At1); dlow=(Delta-j)+sum(Delta-deg[x] for d in range(1,t-1) for x in A[d])
            Alow=1+sum(len(A[d]) for d in range(1,t-1))
            ok("DS A_{t-1} deficit<=jΔ'^{t-2}+D1+2δ*+8δq+16δe",dA<=j*Dp**(t-2)+D1+2*dst+8*dq+16*de)
            ok("DS levels<=t-2 deficit<=Δ|A_{<=t-2}|",dlow<=Delta*Alow)
            ok("DS |A_{<=t-2}|<=1+jΣ_{i<=t-3}Δ'^i",Alow<=1+j*sum(Dp**i for i in range(t-2)))
            dX=sum(Delta-deg[a] for a in Xs); ok("DS X deficit<=8δq+8D0",dX<=8*dq+8*D0)
            ok("DS3 general t: Σ_C0(Δ-deg)<=16(L(Δ)-|E|)+jΔ'^{t-2}+Δ|A_{<=t-2}|",dlow+dA+dX<=16*bud+j*Dp**(t-2)+Delta*Alow,name)
        for th in THETAS:
            Ast={a for a in At if w[a]>=(1-th)*j}; Ap=At-Ast
            q={a:len(Hadj[a]&Ap) for a in Ap}; s={a:J-m[a]-q[a] for a in Ap}
            ok("s>=0",all(s[a]>=0 for a in Ap))
            dq=sum(s[a]*(Fr(3,2)*w[a]-m[a])/(J-m[a]) for a in Ap)
            Ep=[(a,b) for a,b in EH if a in Ap and b in Ap]; Q={}; de=Fr(0)
            for a,b in Ep:
                x,y,mm,nn=w[a],w[b],m[a],m[b]
                Qp=(2*J-x-y)*(x+y-j)+(x-y)**2+y*(x-mm)+x*(y-nn)+2*(x-mm)*(y-nn); Q[(a,b)]=Qp; de+=Fr(Qp,2*(J-mm)*(J-nn))
                ok("G2 x+y>=j",x+y>=j); ok("G2 m<=w",mm<=x and nn<=y)
                ok("G2 L1a edge",abs(2*x-j)+abs(2*y-j)<=2*abs(x-y)+2*(x+y-j))
                ok("G2 L1b Q+>=(x-y)²+2θj(x+y-j)",Qp>=(x-y)**2+2*th*j*(x+y-j))
                ok("G2 L1c j((x-m)+(y-n))<=8Q+",j*((x-mm)+(y-nn))<=8*Qp)
            sQ=sum(Q.values()); T=2*J*J*de
            ok("G2 S3' ΣQ+<=2J²δe",sQ<=T)
            sabs=sum(abs(w[a]-w[b]) for a,b in Ep); sxyj=sum(w[a]+w[b]-j for a,b in Ep)
            ok("G2 CS",sqrt_le(sabs,len(Ep)*sum((w[a]-w[b])**2 for a,b in Ep)))
            ssw=sum(s[a]*w[a] for a in Ap); ok("G2 S2' Σsw<=2Jδq",ssw<=2*J*dq)
            ok("G2 q+s>θj",all(q[a]+s[a]>th*j for a in Ap))
            ok("G2 θjΣ(w-m)<=8ΣQ+/j+Σsw",j==0 or th*j*sum(w[a]-m[a] for a in Ap)<=Fr(8,j)*sQ+ssw)
            ok("G2 |E'|+Σ_{A'}m<=|E(H)|",len(Ep)+sum(m[a] for a in Ap)<=nE)
            ok("G1 |E_H(A')|<=JΔ'^{t-1}",len(Ep)<=J*Dp**(t-1))
            if J-(1-th)*j>0: ok("G1 (J-j)/(J-(1-θ)j)<=(Δ-j)/(θΔ)",Fr(J-j)/(J-(1-th)*j)<=Fr(Delta-j)/(th*Delta))
            for e1 in ETAS:
                lo,hi=(Fr(1,2)-e1)*j,(Fr(1,2)+e1)*j
                win=lambda a: lo<=w[a]<=hi and lo<=m[a]<=hi
                bal=[e for e in Ep if win(e[0]) and win(e[1])]
                for e in Ep:
                    if Q[e]<=e1*e1*j*j: ok("G2 L1f Q+<=η²j² ⇒ balanced",e in bal)
                ok("G2 #unbal<=ΣQ+/(η²j²)",(len(Ep)-len(bal))*e1*e1*j*j<=sQ)
                B=set(x for e in bal for x in e)
                if not B: continue
                devB=sum(abs(w[a]-Fr(j,2)) for a in B); devp=sum(max(Fr(0),w[a]-Fr(j,2)) for a in B); devm=sum(max(Fr(0),Fr(j,2)-w[a]) for a in B)
                sB=sum(s[a] for a in B); Lmn=sum(max(Fr(0),Fr(j,2)-m[a]) for a in B); sBwm=sum(w[a]-m[a] for a in B); WB=sum(w[a] for a in B)
                ok("G2 L1e chain",sqrt_le(lo*devB-Fr(T,2*th*j)-e1*j*2*J*dq/lo,len(Ep)*T))
                ok("G2 L1e Lm<=dev+Σ(w-m)",Lmn<=devB+sBwm); ok("G2 L1e (1/2-η)jΣ_B(w-m)<=8ΣQ+/j+Σsw",lo*sBwm<=Fr(8,j)*sQ+ssw)
                ok("G2 L1e (1/2-η)jΣ_B s<=Σsw",lo*sB<=ssw)
                ok("G3.1 Σ_bal(x+y)<=(J-j/2)W(B)+(1/2+η)jΣ(j/2-m)+",j*len(bal)<=sum(w[a]+w[b] for a,b in bal)<=(J-Fr(j,2))*WB+hi*Lmn)
                ok("G3.1 j/(J-j/2)∈[2(1-2ζ),2]",2*(1-2*zeta)<=Fr(j)/(J-Fr(j,2))<=2)
                ok("G3.2 |B| two-sided",2*(WB-devp)<=len(B)*j<=2*(Wt+devm))
                ok("G3.2 Σ_B m = W(B)-Σ_B(w-m)",sum(m[a] for a in B)==WB-sBwm)
                cover=[x for x in At1 if Hadj[x]&B]
                ok("G3.2 |cover|Δ'>=Σ_B m",len(cover)*Dp>=sum(m[a] for a in B))
                ok("G3.2 Δ^t/Δ'>=Δ^{t-1}",Fr(Delta**t,Dp)>=Delta**(t-1))
                ok("G3.3 cover⊆S∩N_{t-1}, k_{t-1}>=|cover|, k_t>=|B|",set(cover)<=Ss and kt1[iv]>=len(cover) and kt[iv]>=len(B))
                kbig=sum(1 for y in S if lev[y]>t); nonB=sum(1 for y in S if lev[y]==t and y not in B)
                ok("G3.3 identity",kbig+nonB==nS-sum(kd(iv,d) for d in range(t))-len(B))
                if j==J:
                    big=[a for a in At if 4*w[a]>=j]; Ale=1+sum(len(A[d]) for d in range(1,t))
                    ok("G3.4 |{w>=j/4}|<=|B|+4W(A_t\\B)/j",len(big)*j<=len(B)*j+4*(Wt-WB))
                    ok("G3.4 |A_{<=t-1}|<=1+jΣΔ'^i",Ale<=1+j*sum(Dp**i for i in range(t-1)))
                    if Delta>=5: ok("G3.4 ...<=(1+2/Δ)Δ^{t-1}",1+j*sum(Dp**i for i in range(t-1))<=(1+Fr(2,Delta))*Delta**(t-1))
                # ---- G5 Lemma P_t ----
                L=At1|B; inA=lambda z: z in At1
                good=lambda z,y: (z in At1 and y in B) or (z in B and (y in At1 or y in B))
                Ebad=sum(1 for z in L for y in adj[z] if not good(z,y))
                # bad-step pieces
                up=sum(1 for z in At1 for y in adj[z] if lev[y]==t-2); lat=sum(1 for z in At1 for y in adj[z] if lev[y]==t-1)
                down=sum(1 for z in At1 for y in adj[z] if lev[y]==t and y not in B); latA=sum(1 for z in At1 for y in adj[z] if y in At1)
                ok("G5 up<=Δ|N_{t-2}|",up<=Delta*len(N[t-2])); ok("G5 lat<=2latG(A)+Δ|R_{t-1}|",lat<=latA+Delta*len(R[t-1]))
                ok("G5 F1: no A_{t-1}-R_t edges",all(not(y in R[t]) for z in At1 for y in adj[z]))
                ok("G5 down<=W(A_t\\B)",down<=Wt-WB)
                escR=sum(1 for z in B for y in adj[z] if y in R[t-1]); ok("G5 B→R_{t-1}<=Δ|R_{t-1}|",escR<=Delta*len(R[t-1]))
                escO=sum(1 for z in B for y in adj[z] if lev[y]>=t and y not in B)
                nonH=sum(Delta-deg[z] for z in B); Hun=sum(1 for z in B for y in Hadj[z] if y in Ap and y not in B)
                Hst=sum(1 for z in B for y in Hadj[z] if y in Ast); HR=sum(1 for z in B for y in Hadj[z] if lev[y]>t or y in R[t])
                ok("G5 F4: no H-edges B→R_t∪N_{>t}",HR==0)
                ok("G5 esc<=nonH+unbal+H(A*)",escO<=nonH+Hun+Hst)
                ok("G5 nonH<=|B|(Δ-J)+Σ_B s",nonH<=len(B)*(Delta-J)+sB)
                ok("G5 H-edges B→A'\\B are unbalanced",Hun<=len(Ep)-len(bal))
                ok("G5 H(A*)<=J|A*|, (1-θ)j|A*|<=W(A*)",Hst<=J*len(Ast) and (1-th)*j*len(Ast)<=sum(w[a] for a in Ast))
                ok("G5 Ebad = pieces",Ebad==up+lat+down+escR+escO)
                # walk DPs (length t-1), exact
                Lset=L; nbL={z:[y for y in adj[z] if good(z,y)] for z in L}
                gA={z:(1 if z in At1 else 0) for z in L}; gall={z:1 for z in L}
                ca=[a_(k) for k in range(t+1)]; cb=[a_(k+1) for k in range(t+1)]
                exA={z:max(Fr(0),w[z]-Fr(j,2)) for z in B}; exB={z:max(Fr(0),Fr(j,2)-m[z])+Fr(Delta-j,2) for z in B}
                for z in B:
                    nA=sum(1 for y in adj[z] if y in At1); nB=sum(1 for y in adj[z] if y in B)
                    ok("G5 (n_A-Δ/2)+<=(w-j/2)+",max(Fr(0),nA-Fr(Delta,2))<=exA[z]); ok("G5 n_A<=w",nA<=w[z])
                    ok("G5 (n_B-Δ/2)+<=(j/2-m)++(Δ-j)/2",max(Fr(0),nB-Fr(Delta,2))<=exB[z]); ok("G5 n_B<=Δ-m",nB<=Delta-m[z])
                et={z:Fr(0) for z in L}
                for k in range(1,t):
                    gA={z:sum(gA[y] for y in nbL[z]) for z in L}; gall={z:sum(gall[y] for y in nbL[z]) for z in L}
                    et={z:(sum(et[y] for y in nbL[z]) if z in At1 else Delta**(k-1)*(ca[k-1]*exA[z]+cb[k-1]*exB[z])+sum(et[y] for y in nbL[z])) for z in L}
                    for z in L: ok("G5 exact-M induction g_k<=Δ^k c_k+ẽ_k",gA[z]<=Delta**k*(ca[k] if z in At1 else cb[k])+et[z])
                CA=sum(a_(k) for k in range(t-1)); CB=sum(a_(k+1) for k in range(t-1))
                Etot=sum(et.values())
                ok("G5 Σ_L ẽ<=Δ^{t-2}(C_AΣex_BA+C_BΣex_BB)",Etot<=Delta**(t-2)*(CA*sum(exA.values())+CB*sum(exB.values())))
                ok("G5 crude Σex<=(t-1)Δ^{t-2}Σe",Etot<=(t-1)*Delta**(t-2)*sum(exA[z]+exB[z] for z in B))
                AGp=np.linalg.matrix_power(AG,t-1); totw={z:int(AGp[z].sum()) for z in L}
                bad={z:totw[z]-gall[z] for z in L}
                ok("G5 Σ_L bad<=(t-1)Δ^{t-2}E_bad",sum(bad.values())<=(t-1)*Delta**(t-2)*Ebad)
                Nt1=set(N[t-1])
                for z in L:
                    if z in Ss:
                        ok("G5 N'(v,w)<=good_A(w)+bad(w)",NP[iv,pos[z]]<=gA[z]+bad[z])
                tau={z:(a_(t-1) if z in At1 else a_(t)) for z in L}
                cls=[z for z in L if z in Ss]
                up_=sum(max(Fr(0),int(NP[iv,pos[z]])-tau[z]*Delta**(t-1)) for z in cls)
                ok("G5 Σ_class(a-τ)+Δ^{t-1}<=Σ(ẽ+bad)",up_<=sum(et[z]+bad[z] for z in cls))
                ok("G5 a_{t-1}+2a_t=1",a_(t-1)+2*a_(t)==1)
                tot=sum(int(NP[iv,pos[x]]) for x in S)
                ok("G5 Σ_w N' = Σ_{x∈S∩N_{t-1}}k_{t-1}(x)",tot==sum(kt1[pos[x]] for x in S if lev[x]==t-1))
                noncls=[x for x in S if x not in set(cls)]
                ok("G5 noncls count = levels<=t-2 + R_{t-1}∩S + S∩N_t\\B + N_{>t}",len(noncls)==sum(1 for x in S if lev[x]<=t-2)+sum(1 for x in S if x in R[t-1])+nonB+kbig)
                ok("G5 Σ_cls N'>=tot-Δ^{t-1}#noncls",sum(int(NP[iv,pos[z]]) for z in cls)>=tot-Delta**(t-1)*len(noncls))
                ok("G5 k_{<=t-2}<=1.01Δ^{t-2}(Δ>=324 form: exact Σ)",sum(1 for x in S if lev[x]<=t-2)<=1+Delta*sum(Dp**i for i in range(t-2)))
                # ---- G6 M_t, M_{t-1}, M_{t+1} aggregated ----
                xN=6*Fr(-1,2)**(t-1); xB=6*Fr(-1,2)**t; KN=Xa+abs(xN); KBs=Xa+abs(xB)
                At_row={x:int(ASp[t][iv,pos[x]]) for x in S}; mass=sum(At_row.values())
                ok("G6 Σ_w(A_S^t)_{vw}<=Δ^t",mass<=Delta**t)
                cy={y:min(Fr(At_row[y]),Fr(j,2)) for y in B}
                lhs=sum(At_row[x]*xv[x]**2 for x in S); Wc=sum(cy.values())
                ok("G6 M_t cap split",lhs<=xB**2*Wc+KBs*sum(cy[y]*abs(xv[y]-xB) for y in B)+Xa**2*(mass-Wc))
                ok("G6 Σc|x-xB|<=(j/2)Σ_B|x-xB|",sum(cy[y]*abs(xv[y]-xB) for y in B)<=Fr(j,2)*sum(abs(xv[y]-xB) for y in B))
                ok("G6 W_cap>=Σ_B m-Δ|D∩S|-Σ_B(w-j/2)+-Σ_B r",Wc>=sum(m[y] for y in B)-Delta*len(DS1)-devp-sum(r.get(y,0) for y in B))
                ok("G6 Σ_B|N_H(y)∩D|<=Δ|D_{t-1}∩S|",sum(len(Hadj[y]&DS1) for y in B)<=Delta*len(DS1))
                Sp=[x for x in At1 if x in Ss and x not in Dm[t-1]]
                r1=[int(ASp[t-1][iv,pos[x]]) for x in S]; mass1=sum(r1)
                ok("G6 Σ(A_S^{t-1})<=Δ^{t-1}",mass1<=Delta**(t-1))
                lhs1=sum(r1[pos[x]]*xv[x]**2 for x in S)
                ok("G6 M_{t-1} aggregate",lhs1<=xN**2*len(Sp)+KN*sum(abs(xv[x]-xN) for x in Sp)+Xa**2*(Delta**(t-1)-len(Sp)))
                ok("G6 |S'|>=k_{t-1}-|R_{t-1}∩S|-|D∩S|",len(Sp)>=kt1[iv]-sum(1 for x in S if x in R[t-1])-len(DS1))
                Ncl=[x for x in At1 if x in Ss]
                nB_={x:sum(1 for y in adj[x] if y in B) for x in S}
                gN=lambda X: xN**2-2*abs(xN)*abs(X-xN); gB=lambda X: xB**2-2*abs(xB)*abs(X-xB)
                lhs2=0; rhs2=Fr(0)
                for x in S:
                    u=sum(max(0,m[y]-len(Hadj[y]&DS1)) for y in adj[x] if y in B)
                    ok("G6 (A_S^{t+1})_{vw}>=Σ_y u_y",ASp[t+1][iv,pos[x]]>=u)
                    lhs2+=int(ASp[t+1][iv,pos[x]])*xv[x]**2
                    g=gN if x in set(Ncl) else (gB if x in B else None)
                    if g:
                        for y in adj[x]:
                            if y in B:
                                uy=max(0,m[y]-len(Hadj[y]&DS1))
                                ok("G6 pair u x²>=(j/2)g-(j/2-u)+xN²",uy*xv[x]**2>=Fr(j,2)*g(xv[x])-max(Fr(0),Fr(j,2)-uy)*xN**2)
                                ok("G6 (j/2-u)+<=(j/2-m)++|N_H∩D|",max(Fr(0),Fr(j,2)-uy)<=max(Fr(0),Fr(j,2)-m[y])+len(Hadj[y]&DS1))
                rhs2=Fr(j,2)*(xN**2*sum(nB_[x] for x in Ncl)-2*abs(xN)*Delta*sum(abs(xv[x]-xN) for x in Ncl)) \
                    +Fr(j,2)*(xB**2*sum(nB_[x] for x in B)-2*abs(xB)*Delta*sum(abs(xv[x]-xB) for x in B)) \
                    -xN**2*Delta*(Lmn+sum(len(Hadj[y]&DS1) for y in B))
                ok("G6 M_{t+1} aggregate",lhs2>=rhs2)
                ok("G6 Σ_N n_B>=Σ_B m and <=W_t<=Δ^t",sum(m[y] for y in B)<=sum(nB_[x] for x in Ncl)<=Wt)
                ok("G6 Σ_B n_B>=2#bal",sum(nB_[x] for x in B)>=2*len(bal))
                ok("G6 xN²>=xB²",xN**2>=xB**2)
    # aggregate D average (double counting)
    if not maxroots and not NC:
        for d in range(1,t-2):
            lhs=0
        tot=sum(Delta**(t-2-d)*sum(Delta-deg[y] for y in S for v in S if D[v,y]==d) for d in range(1,t-2))
        ok("G4 Σ_v bound <= Σ_m Δ^{t-2-m}Σ_y def(y)|N_m(y)∩S|",aggXbound<=tot)
        ok("G4 ... <= (t-3)Δ^{t-2}Σ_y def(y)",tot<=(t-3)*Delta**(t-2)*defsum)
        ok("G4 Σ_v|D_{t-1}(v)∩S|<=(t-3)Δ^{t-2}Σdef",aggD<=(t-3)*Delta**(t-2)*defsum)
def spider(t,j,b,K,rng,skew=1):
    """root 0; j legs: trees of depth t-1 (branching b below level 1); K pairs (a,b) at level t, each adjacent to
    one level-(t-1) descendant per origin, origins split ~half/half (+-skew); edge a-b. Not a t-clique in general."""
    adj=[[]]; lvl=[0]
    def add(p):
        adj.append([]); x=len(adj)-1; adj[x].append(p); adj[p].append(x); return x
    leaves={}
    for i in range(j):
        cur=[add(0)]
        for d in range(2,t): cur=[add(p) for p in cur for _ in range(b)]
        leaves[i]=cur
    for k in range(K):
        perm=list(range(j)); rng.shuffle(perm); h=j//2+rng.randint(-skew,skew); h=max(1,min(j-1,h))
        a=len(adj); adj.append([]); bb=len(adj); adj.append([]); adj[a].append(bb); adj[bb].append(a)
        for idx,i in enumerate(perm):
            x=a if idx<h else bb; l=rng.choice(leaves[i]); adj[x].append(l); adj[l].append(x)
    for _ in range(rng.randint(0,3)):     # a few random extra edges
        x,y=rng.sample(range(len(adj)),2)
        if y not in adj[x]: adj[x].append(y); adj[y].append(x)
    return adj
def star_del(E,verts):
    vs=set(verts); return [e for e in E if e[0] not in vs and e[1] not in vs]
def run(t,seed,big=False):
    rng=random.Random(seed)
    base=[]
    if t==4: base+= [("TC",tutte_coxeter()),("C9[2]",blowup(9,2)),("C9[3]",blowup(9,3))]
    if t==5: base+= [("C11[2]",blowup(11,2)),("C11[3]",blowup(11,3))]
    if t==6: base+= [("C13[2]",blowup(13,2))]
    for name,adj in base:
        E=edges_of(adj); n=len(adj); instance(t,name,adj,E,rng)
        k=max(len(a) for a in adj)//2
        for rep in range(4 if t<6 else 3):
            # D-forcing: H-star deletions at 1-3 random vertices, or a whole blob in blow-ups
            if name.startswith("C"):
                b=rng.randrange(n//k); vs=[b*k+i for i in range(k)]
                if rng.random()<0.5: vs=vs+[rng.randrange(n)]
            else: vs=rng.sample(range(n),rng.randint(1,3))
            instance(t,f"{name}-star{vs}",adj,star_del(E,vs),rng)
        for frac in (0.1,0.3):
            instance(t,f"{name}-del{frac}",adj,[e for e in E if rng.random()>frac],rng)
        Eg=[e for e in E if rng.random()>0.08]; adj2=[[] for _ in adj]
        for a,b in Eg: adj2[a].append(b); adj2[b].append(a)
        if min(len(a) for a in adj2)>0 and len(set(map(tuple,bfs_all(adj2).tolist())))>0:
            D2=bfs_all(adj2)
            if D2.max()<99: instance(t,f"{name}-Gpert",adj2,greedy(Eg,D2,t,rng),rng)
        print(name,"done",sum(s[0] for s in ST.values()),DSTAT,flush=True)
    nr=25 if t==4 else (15 if t==5 else 10)
    for it in range(nr):
        nn=rng.randint(12,26); Dm=rng.randint(3,4); adj=[[] for _ in range(nn)]
        pr=list(itertools.combinations(range(nn),2)); rng.shuffle(pr)
        for a,b in pr:
            if len(adj[a])<Dm and len(adj[b])<Dm and rng.random()<0.4: adj[a].append(b); adj[b].append(a)
        E=edges_of(adj)
        if not E: continue
        D=bfs_all(adj); H=greedy(E,D,t,rng)
        instance(t,f"rand{it}",adj,H,rng)
        vs=rng.sample([x for x in range(nn) if adj[x]],min(2,nn)); instance(t,f"rand{it}-star",adj,star_del(H,vs),rng)
    print("random done",sum(s[0] for s in ST.values()),DSTAT,flush=True)
def run_nc(t,seed):
    global NC; NC=True; rng=random.Random(seed)
    for it in range(14 if t==4 else (10 if t==5 else 6)):
        j=rng.choice([4,6,8]) if t<6 else rng.choice([4,6]); b=1 if t==6 else rng.choice([1,2])
        adj=spider(t,j,b,rng.randint(2,4),rng,skew=rng.choice([0,1]))
        E=edges_of(adj); n=len(adj)
        roots=[0]+rng.sample(range(1,n),3)
        D=bfs_all(adj)
        if D.max()>=99: continue
        instance(t,f"spider{it}",adj,E,rng,maxroots=None if n<=40 else 4)
        mid=[x for x in range(n) if 2<=D[0,x]<=t-2]
        if mid:
            vs=rng.sample(mid,min(2,len(mid))); instance(t,f"spider{it}-star{vs}",adj,star_del(E,vs),rng,maxroots=None if n<=40 else 4)
        print("spider",it,"n",n,sum(s[0] for s in ST.values()),DSTAT,flush=True)
if __name__=="__main__":
    t=int(sys.argv[1]); seed=int(sys.argv[2])
    if len(sys.argv)>3 and sys.argv[3]=="nc": run_nc(t,seed)
    else: run(t,seed)
    tot=sum(s[0] for s in ST.values()); bad=sum(s[1] for s in ST.values())
    for k,(a,b) in sorted(ST.items()): print(f"  {k}: {a} checks, {b} violations")
    print("DSTAT",DSTAT)
    print("TOTAL t",t,"seed",seed,tot,"checks",bad,"violations",flush=True)
