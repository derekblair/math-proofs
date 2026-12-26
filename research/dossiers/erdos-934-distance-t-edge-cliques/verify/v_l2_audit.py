# [VER934-5] independent exact audit of the NEW deterministic steps of notes/L2.md + my DS-3 re-derivation.
# Own code (reuses only my round-1 graph constructors in v_graphs.py). S = V(H). Exact integers / Fractions.
import sys, random, itertools
import numpy as np
from fractions import Fraction as Fr
sys.path.insert(0,'/workspace/research/HIGHPROFILE/theory/e934/verify')
from v_graphs import bfs_all, kneser, pg2, witt, edges_of, greedy_clique
ST={}
def ok(name,c,info=""):
    s=ST.setdefault(name,[0,0]); s[0]+=1
    if not c:
        s[1]+=1
        if s[1]<=5: print("VIOLATION",name,info,file=sys.stderr,flush=True)
def sqrt_le(lhs,rad):   # exact: lhs <= sqrt(rad), rad>=0
    return lhs<=0 or lhs*lhs<=rad
ETAS=(Fr(1,20),Fr(1,10),Fr(1,6)); THETAS=(Fr(1,5),Fr(1,10))
def instance(name,adj,Hedges,rng,maxroots=None):
    n=len(adj); D=bfs_all(adj); Delta=max(len(a) for a in adj); Dp=Delta-1
    Hadj=[set() for _ in range(n)]
    for a,b in Hedges: Hadj[a].add(b); Hadj[b].add(a)
    EH=sorted({(min(a,b),max(a,b)) for a,b in Hedges}); nE=len(EH)
    Smask=np.array([len(h)>0 for h in Hadj]); S=list(np.flatnonzero(Smask)); Ss=set(S)
    if len(S)<2: return
    J=max(len(Hadj[x]) for x in S)
    pos={x:i for i,x in enumerate(S)}; nS=len(S)
    AS=np.zeros((nS,nS),dtype=np.int64)
    for x in S:
        for y in adj[x]:
            if y in pos: AS[pos[x],pos[y]]=1
    A3m=AS@AS@AS; A4m=A3m@AS
    DS=D[np.ix_(S,S)]; D2=(DS==2).astype(np.int64)
    N22=D2@D2.T; k1=(DS==1).sum(1); k2=(DS==2).sum(1); k3=(DS==3).sum(1); k4=(DS>=4).sum(1)
    Ldelta=Delta*(1+Dp)+Fr(3,2)*Delta*Dp**2           # L(Δ)
    roots=S if not maxroots else rng.sample(S,min(maxroots,len(S)))
    maxr=[v for v in S if len(Hadj[v])==J]
    if maxroots: roots=list(dict.fromkeys(roots+maxr[:1]))
    for v in roots:
        iv=pos[v]; j=len(Hadj[v]); lev=D[v]; U=sorted(Hadj[v]); Ufar=D[U].min(axis=0)
        N={d:[x for x in range(n) if lev[x]==d] for d in range(5)}
        A1=set(U); A2={x for x in N[2] if Ufar[x]==1}; A3={x for x in N[3] if Ufar[x]==2}
        R1=set(N[1])-A1; R2=set(N[2])-A2
        w={u:1 for u in A1}
        for x in A2: w[x]=sum(1 for y in adj[x] if y in A1)
        for x in A3: w[x]=sum(w[y] for y in adj[x] if y in A2)
        r={x:1 for x in R1}
        for d in (2,3):
            for x in N[d]: r[x]=sum(r.get(y,0) for y in adj[x] if lev[y]==d-1)
        m={a:len(Hadj[a]&A2) for a in A3}
        W3=sum(w[a] for a in A3)
        ok("F3 W3<=jΔ'^2",W3<=j*Dp*Dp)
        zeta=Fr(Delta-j,Delta)
        # ---------------- DS-3 re-derivation at max roots (theta=0) ----------------
        if j==J:
            Ast={a for a in A3 if w[a]>=j}; Ap=A3-Ast
            q={a:len(Hadj[a]&Ap) for a in Ap}; s={a:J-m[a]-q[a] for a in Ap}
            fq={a:(Fr(3,2)*w[a]-m[a])/(J-m[a]) for a in Ap}
            dq=sum(s[a]*fq[a] for a in Ap); de=Fr(0); ok("DS s>=0",all(s[a]>=0 for a in Ap))
            for a,b in EH:
                if a in Ap and b in Ap:
                    x,y,mm,nn=w[a],w[b],m[a],m[b]
                    Qh=(2*J-x-y)*(x+y-j)+(x-y)**2+y*(x-mm)+x*(y-nn)+2*(x-mm)*(y-nn)
                    de+=Fr(Qh,2*(J-mm)*(J-nn))
            dst=sum(Fr(3,2)*w[a]-J for a in Ast)
            D0=(Delta-j)*(Fr(Dp*Dp,2)+1); D1=j*Dp*Dp-W3
            budget=Ldelta-nE
            ok("DS S1: D0+D1+dq+de+d* <= L(Δ)-|E(H)|",D0+D1+dq+de+dst<=budget)
            ok("DS W(A*)<=2δ*",sum(w[a] for a in Ast)<=2*dst)
            swm=sum(w[a]-m[a] for a in Ap); ok("DS2 Σ(w-m)<=8δq+16δe",swm<=8*dq+16*de)
            X=[a for a in Ap if 4*w[a]>=j]
            ok("DS |A2|<=jΔ'",len(A2)<=j*Dp)
            ok("DS Σ_X s <= 8Jδq/j",j==0 or sum(s[a] for a in X)*j<=8*J*dq)
            ok("DS |X|<=4W3/j<=4Δ'^2",len(X)*j<=4*W3)
            ok("DS (Δ-J)|X|<=8D0",(Delta-J)*len(X)<=8*D0)
            defA2=sum(Delta-len(Hadj[x]) for x in A2); defA1=sum(Delta-len(Hadj[x]) for x in A1)
            defX=sum(Delta-len(Hadj[a]) for a in X)
            ok("DS A2 deficit <= jΔ'+D1+2δ*+8δq+16δe",defA2<=j*Dp+D1+2*dst+8*dq+16*de)
            ok("DS A1 deficit <= jΔ'",defA1<=j*Dp)
            ok("DS X deficit <= 8δq+8D0",defX<=8*dq+8*D0)
            C0def=(Delta-j)+defA1+defA2+defX
            ok("DS3: Σ_C0(Δ-deg) <= 16(L(Δ)-|E|)+2jΔ'+(Δ-j)",C0def<=16*budget+2*j*Dp+(Delta-j))
        for th in THETAS:
            Ast={a for a in A3 if w[a]>=(1-th)*j}; Ap=A3-Ast
            q={a:len(Hadj[a]&Ap) for a in Ap}; s={a:J-m[a]-q[a] for a in Ap}
            ok("s>=0",all(s[a]>=0 for a in Ap))
            fq={a:(Fr(3,2)*w[a]-m[a])/(J-m[a]) for a in Ap}; dq=sum(s[a]*fq[a] for a in Ap)
            Ep=[(a,b) for a,b in EH if a in Ap and b in Ap]
            Q={}; de=Fr(0)
            for a,b in Ep:
                x,y,mm,nn=w[a],w[b],m[a],m[b]
                Qp=(2*J-x-y)*(x+y-j)+(x-y)**2+y*(x-mm)+x*(y-nn)+2*(x-mm)*(y-nn); Q[(a,b)]=Qp
                de+=Fr(Qp,2*(J-mm)*(J-nn))
                ok("L1a x+y>=j",x+y>=j)
                ok("L1a edge",abs(2*x-j)+abs(2*y-j)<=2*abs(x-y)+2*(x+y-j))
                ok("L1b Q+>=(x-y)^2+2θj(x+y-j)",Qp>=(x-y)**2+2*th*j*(x+y-j))
                ok("L1c edge j((x-m)+(y-n))<=8Q+",j*((x-mm)+(y-nn))<=8*Qp)
                ok("m<=w",mm<=x and nn<=y)
            sQ=sum(Q.values()); T=2*J*J*de
            ok("S3' ΣQ+<=2J²δe",sQ<=T)
            sxy2=sum((w[a]-w[b])**2 for a,b in Ep); sabs=sum(abs(w[a]-w[b]) for a,b in Ep); sxyj=sum(w[a]+w[b]-j for a,b in Ep)
            ok("L1b sum",sxy2+2*th*j*sxyj<=sQ)
            ok("L1b CS Σ|x-y|<=sqrt(|E'|T)",sqrt_le(sabs,len(Ep)*T))
            ok("L1b Σ(x+y-j)<=T/(2θj)",j==0 or 2*th*j*sxyj<=T)
            ok("L1a summed",sum(q[a]*abs(2*w[a]-j) for a in Ap)<=2*sabs+2*sxyj)
            ssw=sum(s[a]*w[a] for a in Ap); ok("S2' Σsw<=2Jδq",ssw<=2*J*dq)
            ok("L1c q+s>θj",all(q[a]+s[a]>th*j for a in Ap))
            swm=sum(w[a]-m[a] for a in Ap)
            ok("L1c θjΣ(w-m)<=8ΣQ+/j+Σsw",j==0 or th*j*swm<=Fr(8,j)*sQ+ssw)
            ok("L1d |E'|+Σ_{A'}m<=|E(H)|",len(Ep)+sum(m[a] for a in Ap)<=nE)
            ok("L1d |E(H)|<=L(Δ)<=1.5Δ³",nE<=Ldelta<=Fr(3,2)*Delta**3)
            ok("L1d W(A')=W3-W(A*)",sum(w[a] for a in Ap)==W3-sum(w[a] for a in Ast))
            if j==0: continue
            for e1 in ETAS:
                lo,hi=(Fr(1,2)-e1)*j,(Fr(1,2)+e1)*j
                win=lambda a: lo<=w[a]<=hi and lo<=m[a]<=hi
                bal=[e for e in Ep if win(e[0]) and win(e[1])]
                for e in Ep:
                    if Q[e]<=e1*e1*j*j: ok("L1f Q+<=η²j² ⇒ balanced",e in bal)
                ok("L1f #unbal<=ΣQ+/(η²j²)",(len(Ep)-len(bal))*e1*e1*j*j<=sQ)
                B=set(x for e in bal for x in e)
                ok("B ⊆ A'_θ ⊆ A3 ∩ S",B<=Ap and B<=Ss)
                devB=sum(abs(w[a]-Fr(j,2)) for a in B); devp=sum(max(Fr(0),w[a]-Fr(j,2)) for a in B); devm=sum(max(Fr(0),Fr(j,2)-w[a]) for a in B)
                sB=sum(s[a] for a in B); Lmn=sum(max(Fr(0),Fr(j,2)-m[a]) for a in B); sBwm=sum(w[a]-m[a] for a in B)
                ok("L1e J-m>=(1/2-η)j on B",all(J-m[a]>=lo for a in B))
                ok("L1e (1/2-η)jΣ_B s<=Σsw",lo*sB<=ssw)
                ok("L1e (1/2-η)jΣ_B|w-j/2|<=Σ|x-y|+Σ(x+y-j)+ηjΣ_B s",lo*devB<=sabs+sxyj+e1*j*sB)
                ok("L1e chain with S2'/S3'/CS",sqrt_le(lo*devB-Fr(T,2*th*j)-e1*j*2*J*dq/lo,len(Ep)*T))
                ok("L1e (j/2-m)+<=|w-j/2|+(w-m)",Lmn<=devB+sBwm)
                ok("L1e (1/2-η)jΣ_B(w-m)<=8ΣQ+/j+Σsw",lo*sBwm<=Fr(8,j)*sQ+ssw)
                WB=sum(w[a] for a in B)
                ok("L2.1 j#bal<=Σ_bal(x+y)",j*len(bal)<=sum(w[a]+w[b] for a,b in bal))
                ok("L2.1 Σ_bal(x+y)<=Σ_B(J-m)w",sum(w[a]+w[b] for a,b in bal)<=sum((J-m[a])*w[a] for a in B))
                ok("L2.1 Σ_B(J-m)w<=(J-j/2)W(B)+(1/2+η)jΣ(j/2-m)+",sum((J-m[a])*w[a] for a in B)<=(J-Fr(j,2))*WB+hi*Lmn)
                ok("L2.1 j/(J-j/2)>=2(1-2ζ) and <=2",Fr(j)/(J-Fr(j,2))>=2*(1-2*zeta) and Fr(j)/(J-Fr(j,2))<=2)
                ok("L2.1 W(A3\\B)<=W3-W(B)",sum(w[a] for a in A3 if a not in B)==W3-WB)
                ok("L2.2 |B|>=(2/j)(W(B)-Σ(w-j/2)+)",len(B)*j>=2*(WB-devp))
                ok("L2.2 |B|<=(2/j)(W3+Σ(j/2-w)+)",len(B)*j<=2*(W3+devm))
                cover=[x for x in A2 if Hadj[x]&B]
                ok("L2.2 cover*(Δ-1)>=Σ_B m",len(cover)*Dp>=sum(m[a] for a in B))
                ok("L2.2 Σ_B m>=|B|j/2-Σ(j/2-m)+",sum(m[a] for a in B)>=len(B)*Fr(j,2)-Lmn)
                ok("L2.3 cover⊆S∩N2",all(x in Ss for x in cover)); ok("L2.3 k2>=|cover|",k2[iv]>=len(cover)); ok("L2.3 k3>=|B|",k3[iv]>=len(B))
                nonB=sum(1 for y in S if lev[y]==3 and y not in B)
                ok("L2.3 k≥4+|S∩N3\\B| identity",k4[iv]+nonB==nS-1-k1[iv]-k2[iv]-len(B))
                p={z:sum(1 for u in adj[z] if lev[u]==1) for z in N[2]}
                ok("L2.3 Σ_{N2}(p-1)<=ΔΔ'-k2",sum(p[z]-1 for z in N[2])<=Delta*Dp-k2[iv])
                ok("L2.3 k2<=Δ²",k2[iv]<=Delta*Delta)
                if j==J:   # L2.4 at max roots
                    ApDS={a for a in A3 if w[a]<j}
                    X=[a for a in ApDS if 4*w[a]>=j]; big3=[a for a in A3 if 4*w[a]>=j]
                    ok("L2.4 X_DS ⊆ {a∈A3:w>=j/4}",set(X)<=set(big3))
                    ok("L2.4 |{a∈A3:w>=j/4}|<=|B|+4W(A3\\B)/j",len(big3)*j<=len(B)*j+4*(W3-WB))
                    Ale2=1+len(A1)+len(A2); ok("L2.4 |A≤2|<=1+jΔ<=Δ²+Δ",Ale2<=1+j*Delta<=Delta*Delta+Delta)
                    C0=set([v])|A1|A2|set(X)
                    ok("L2.4 |V(H)|<=|A≤2|+|X|+|V(H)\\C0|",nS<=Ale2+len(X)+len(Ss-C0))
                # L3.1 Lemma P with cap j/2 -- E0 independent of eta; B-class depends on B
                cap=Fr(j,2)
                if e1==ETAS[0]:
                    latdeg={z:sum(1 for y in adj[z] if lev[y]==2) for z in N[2]}
                    E0={}; mainP={}
                    for x in S:
                        if lev[x] not in (2,3): continue
                        e=Delta*sum(1 for z in adj[x] if lev[z]==1)+sum(latdeg[z] for z in adj[x] if lev[z]==2)
                        e+=sum(sum(1 for y in adj[z] if y in R2) for z in adj[x] if lev[z]==3)
                        e+=sum(max(Fr(0),w[z]-cap) for z in adj[x] if z in A3)
                        E0[x]=e; mainP[x]=sum(min(Fr(w[z]),cap) for z in adj[x] if z in A3)
                        ok("L3.1 pointwise N22<=Σmin(w,j/2)+E0",N22[iv,pos[x]]<=mainP[x]+e)
                        if lev[x]==2: ok("L3.2 N2 class a<=1/2+E0/Δ²",N22[iv,pos[x]]<=cap*Dp+e)
                    latG2=sum(latdeg.values())//2
                    ok("L3.1 ΣE0 bound",sum(E0.values())<=Delta*Delta*len(N[1])+2*Delta*latG2+Delta*Delta*len(R2)+Delta*sum(max(Fr(0),w[z]-cap) for z in A3))
                    ok("L3.1 latG2 = lateral edges",2*latG2==sum(latdeg.values()))
                for x in B:
                    ok("L3.2 |N(w)∩A3|<=Δ-m",sum(1 for z in adj[x] if z in A3)<=Delta-m[x])
                    ok("L3.2 B class N22<=(Δ-m)j/2+E0",N22[iv,pos[x]]<=cap*(Delta-m[x])+E0[x])
                    ok("L3.2 (Δ-m)j/2<=Δ²/4+Δ(j/2-m)+/2",cap*(Delta-m[x])<=Fr(Delta*Delta,4)+Fr(Delta,2)*max(Fr(0),cap-m[x]))
                ok("L3.1 Σ_A3(w-j/2)+<=Σ_B(w-j/2)++W(A3\\B)",sum(max(Fr(0),w[z]-cap) for z in A3)<=devp+(W3-WB))
                # (3.3) total: Σ_{targets} N22 >= Σ_x(k2(x)-1-Δ) - Δ²*#nontarget(2<=d<=4)
                tgt=[x for x in S if lev[x]==2 or x in B]; nont=[x for x in S if 3<=lev[x]<=4 and x not in B]
                lhsAll=sum(int(N22[iv,pos[x]]) for x in S if 2<=lev[x]<=4)
                ok("L3.3 identity Σ_{2<=d<=4}N22=Σ_x|S∩N2(x)\\N≤1(v)|",lhsAll==sum(sum(1 for y in S if D[x,y]==2 and lev[y]>=2) for x in S if lev[x]==2))
                ok("L3.3 a<=1",all(N22[iv,pos[x]]<=Delta*Delta for x in nont))
                ok("L3.3 Σ_tgt N22 >= Σ_x(k2(x)-1-Δ)-Δ²#nont",sum(int(N22[iv,pos[x]]) for x in tgt)>=sum(int(k2[pos[x]])-1-Delta for x in S if lev[x]==2)-Delta*Delta*len(nont))
                ok("L3.3 Στ = k2/2+|B|/4 <= Δ²/2+(Δ²/2)(1+Lw) form",Fr(int(k2[iv]),2)+Fr(len(B),4)<=Fr(Delta*Delta,2)+Fr(W3+devm,2*j))
                # L4.3 M3: geodesic 3-walks and split
                for x in A3:
                    if x in Ss: ok("L4.3 (A³)_{vw}<=w+r on A3 (S-walks)",A3m[iv,pos[x]]<=w[x]+r.get(x,0))
                xv={x:Fr(9*int(N22[iv,pos[x]])-3*int(k2[iv])-2*int(k2[pos[x]])+int(k3[pos[x]]),Delta*Delta) for x in S}
                ok("L4.3 split",sum(w[a]*xv[a]**2 for a in B)<=cap*sum(xv[a]**2 for a in B)+sum(max(Fr(0),w[a]-cap)*xv[a]**2 for a in B))
                ok("x range |x|<=13",all(-13<=xv[x]<=13 for x in S))
                # L4.4
                nB={x:sum(1 for y in adj[x] if y in B) for x in S}
                g1=lambda X: Fr(9,4)-3*abs(X-Fr(3,2)); g2=lambda X: Fr(9,16)-Fr(3,2)*abs(X+Fr(3,4))
                agg=Fr(0)
                for x in S:
                    ok("L4.4 (A⁴)_{vw}>=Σ_{y∈N(w)∩B}m(y)",A4m[iv,pos[x]]>=sum(m[y] for y in adj[x] if y in B))
                    g=g1 if lev[x]==2 else (g2 if x in B else None)
                    if g:
                        gm=Fr(9,4) if lev[x]==2 else Fr(9,16)
                        for y in adj[x]:
                            if y in B: ok("L4.4 pair m x²>=(j/2)g-(j/2-m)+gmax",m[y]*xv[x]**2>=cap*g(xv[x])-max(Fr(0),cap-m[y])*gm)
                ok("L4.4 Σ_{N2∩S}n_B>=Σ_B m",sum(nB[x] for x in S if lev[x]==2)>=sum(m[a] for a in B))
                ok("L4.4 Σ_B n_B>=2#bal",sum(nB[x] for x in B)>=2*len(bal))
                ok("L4.4 n_B<=Δ",all(nB[x]<=Delta for x in S))
                lhs=sum(int(A4m[iv,pos[x]])*xv[x]**2 for x in S)
                rhs=cap*(Fr(9,4)*sum(nB[x] for x in S if lev[x]==2)-3*Delta*sum(abs(xv[x]-Fr(3,2)) for x in S if lev[x]==2)) \
                   +cap*(Fr(9,16)*sum(nB[x] for x in B)-Fr(3,2)*Delta*sum(abs(xv[x]+Fr(3,4)) for x in B))-Fr(9,4)*Delta*Lmn
                ok("L4.4 aggregated M4 lower bound",lhs>=rhs)
def run(seed,witt_roots=0):
    rng=random.Random(seed)
    fams=[("O4",kneser(7,3)),("PG2",pg2(2)),("PG3",pg2(3))]
    for name,adj in fams:
        E=edges_of(adj); instance(name,adj,E,rng)
        for frac in (0.05,0.2,0.4):
            for rep in range(3): instance(f"{name}-{frac}",adj,[e for e in E if rng.random()>frac],rng)
        for rep in range(3):
            Eg=[e for e in E if rng.random()>0.08]; adj2=[[] for _ in adj]
            for a,b in Eg: adj2[a].append(b); adj2[b].append(a)
            instance(f"{name}-Gpert",adj2,greedy_clique(Eg,bfs_all(adj2),rng),rng)
        print(name,"done",sum(s[0] for s in ST.values()),flush=True)
    for it in range(60):
        nn=rng.randint(10,22); Dm=rng.randint(3,6); adj=[[] for _ in range(nn)]
        pr=list(itertools.combinations(range(nn),2)); rng.shuffle(pr)
        for a,b in pr:
            if len(adj[a])<Dm and len(adj[b])<Dm and rng.random()<0.5: adj[a].append(b); adj[b].append(a)
        E=edges_of(adj)
        if not E: continue
        D=bfs_all(adj); H=greedy_clique(E,D,rng)
        instance(f"rand{it}",adj,H,rng)
        if rng.random()<0.5: instance(f"rand{it}-del",adj,[e for e in H if rng.random()>0.2],rng)
    print("random done",sum(s[0] for s in ST.values()),flush=True)
    if witt_roots:
        W=witt(); E=[e for e in edges_of(W) if rng.random()<0.97]; instance("Witt97",W,E,rng,maxroots=witt_roots)
if __name__=="__main__":
    seed=int(sys.argv[1]); wr=int(sys.argv[2]) if len(sys.argv)>2 else 0
    run(seed,wr)
    tot=sum(s[0] for s in ST.values()); bad=sum(s[1] for s in ST.values())
    for k,(a,b) in sorted(ST.items()): print(f"  {k}: {a} checks, {b} violations")
    print("TOTAL seed",seed,tot,"checks",bad,"violations",flush=True)
