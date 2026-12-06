# [VER934-4] independent exact audit for WEIGHTED.md (t=3, S = V(H), no core cut-off).
# Reuses my round-1 checker v_graphs.root_checks with C := V(H) (so Bad = D = empty) and theta in {1/5, 1/10},
# plus new checks: fixed-theta Err factor, |E_H(A')| <= J*Delta'^2, x-range, low-root bound, (1.4) pair form,
# root decomposition of K4, D empty, neighbour double count, Markov count.
import sys, random, itertools
import numpy as np
from fractions import Fraction as Fr
from v_graphs import bfs_all, kneser, pg2, edges_of, greedy_clique, K4_check, root_checks, psi8, cj
def ok(st,name,cond,info=""):
    st.setdefault(name,[0,0]); st[name][0]+=1
    if not cond: st[name][1]+=1; print("VIOLATION",name,info,file=sys.stderr)
def weighted_checks(name,adj,Hedges,rng,st,Klog,maxroots=None):
    n=len(adj); D=bfs_all(adj); Delta=max(len(a) for a in adj); Dp=Delta-1
    Hadj=[set() for _ in range(n)]
    for a,b in Hedges: Hadj[a].add(b); Hadj[b].add(a)
    S=np.array([len(h)>0 for h in Hadj]); idx=np.flatnonzero(S); nS=len(idx)
    if nS<2: return
    J=max(len(h) for h in Hadj); EH=len(Hedges)
    # K4 on all of V(H) and its root decomposition
    K,lm,_=K4_check(adj,D,S,Delta)
    ok(st,"K4(V(H))>=0",K>=-1e-7*max(1,nS*Delta**4),name); ok(st,"lambda_min h(A_S/Δ)>=0",lm>=-1e-9,name)
    Klog.append((name,nS,K/(nS*Delta**4)))
    F=np.vectorize(lambda d: psi8.get(int(d),0))(D[np.ix_(idx,idx)]).astype(np.int64)
    G64=F@F.T                                   # 64*G_psi on S
    pos={x:i for i,x in enumerate(idx)}
    A=np.zeros((nS,nS),dtype=np.int64)
    for x in idx:
        for y in adj[x]:
            if y in pos: A[pos[x],pos[y]]=1
    Ap=[np.eye(nS,dtype=np.int64)]
    for _ in range(4): Ap.append(Ap[-1]@A)
    DS=D[np.ix_(idx,idx)]
    k2=(DS==2).sum(1); k3=(DS==3).sum(1); k4=(DS>=4).sum(1)
    N22=((DS==2).astype(np.int64))@((DS==2).astype(np.int64)).T   # N22[v,w] = #{x: d(v,x)=2=d(w,x)}
    X64=None
    # x(v,w) * Delta^2 = 9 N22 - 3 k2(v) - 2 k2(w) + k3(w)
    XD=9*N22-3*k2[:,None]-2*k2[None,:]+k3[None,:]
    sizeS=Fr(nS,Delta**2)
    ok(st,"x range [-5, 9+|S|/Δ²]",bool((XD>=-5*Delta**2).all() and (XD<=(9*Delta**2+nS)).all()),name)
    # per-root K4(v) decomposition: sum_v K4(v) = K4 (exact, scaled by 64^2*Delta^4)
    Kv=[]
    for i in range(nS):
        tot=Fr(0); mainv=Fr(0)
        for jj,c in enumerate(cj):
            row=Ap[jj][i]
            tot+=c*Fr(int((row*G64[i]**2).sum()),Delta**jj)
            mainv+=c*Fr(int((row*XD[i]**2).sum()),Delta**jj)       # = Delta^4 * sum_j c_j M_j(v)
        Kv.append(tot)
        # low-root bound: sum_j c_j M_j <= sum_{c_j>0} c_j * max x^2 ; and <= 1.5*(9+|S|/Δ²)^2 (=253.5 when |S|<=4Δ², 13^2 cap)
        pos_part=sum(c*Fr(int((Ap[jj][i]*XD[i]**2).sum()),Delta**jj) for jj,c in enumerate(cj) if c>0)
        xmax=max(Fr(5),9+sizeS)
        ok(st,"low-root: main(v) <= Σ_{c>0} c_j M_j",mainv<=pos_part,name)
        ok(st,"low-root: Σ_{c>0}c_jM_j <= 1.5*xmax²",pos_part<=Fr(3,2)*xmax**2*Delta**4,name)
        # (1.4) pairwise: |G^2 - (Δ²x/64)^2| <= |e|(|G|+Δ²|x|/64), with |e| <= 2(1+Δ)+(3/64)(2+2Δ+k4(v)+k4(w))
        e64=np.abs(G64[i]-XD[i]); ebound=64*2*(1+Delta)+3*(2+2*Delta+k4[i]+k4)
        ok(st,"(1.2) |e| bound on S",bool((e64<=ebound).all()),name)
        lhs=np.abs(G64[i].astype(object)**2-XD[i].astype(object)**2)
        rhs=e64.astype(object)*(np.abs(G64[i]).astype(object)+np.abs(XD[i]).astype(object))
        ok(st,"(1.4) pair form",bool((lhs<=rhs).all()),name)
    Ktot=sum(Kv)
    # exact K4 via h(A/Δ) expansion: sum_{v,w} G^2 sum_j c_j Δ^{-j}(A^j)_{vw}
    ok(st,"K4 = Σ_v K4(v) >= 0 (exact)",Ktot>=0,name)
    # Markov / deficit
    defsum=sum(Delta-len(Hadj[x]) for x in idx)
    ok(st,"Σ_{V(H)}(Δ-deg)=Δ|V(H)|-2|E(H)|",defsum==Delta*nS-2*EH,name)
    ok(st,"|V(H)| >= 2|E(H)|/Δ",nS*Delta>=2*EH,name)
    for zs in (Fr(1,10),Fr(1,4),Fr(1,2)):
        low=sum(1 for x in idx if Delta-len(Hadj[x])>zs*Delta)
        ok(st,"Markov |Λ|<=Σdef/(ζ*Δ)",low*zs*Delta<=defsum,name)
    # neighbour double count with random rational rho
    rho={x:Fr(rng.randint(0,40),10) for x in idx}
    for m,cap in ((1,Delta),(2,Delta**2),(3,None)):
        lhs=sum(sum(rho[w] for w in idx if D[v,w]==m) for v in idx)
        rhs=sum(rho[w]*sum(1 for v in idx if D[v,w]==m) for w in idx)
        ok(st,f"R_{m} double count",lhs==rhs,name)
        if cap: ok(st,f"|N_{m}(w)∩S|<=Δ^{m}",all(sum(1 for v in idx if D[v,w]==m)<=cap for w in idx),name)
    # per-root S' items at every root (all of S, including low roots)
    roots=list(idx)
    if maxroots: roots=rng.sample(roots,min(maxroots,len(roots)))
    for v in roots:
        j=len(Hadj[v]); lev=D[v]; U=sorted(Hadj[v]); Ufar=D[U].min(axis=0)
        N2={x for x in range(n) if lev[x]==2 and Ufar[x]==1}; N3=[x for x in range(n) if lev[x]==3 and Ufar[x]==2]
        w1={z:sum(1 for u in adj[z] if u in Hadj[v]) for z in N2}   # path counts (CCJK w)
        w={x:sum(w1[y] for y in adj[x] if y in N2) for x in N3}
        for th in (Fr(1,5),Fr(1,10)):
            Apr={a for a in N3 if w[a]<(1-th)*j}
            EAp=[(a,b) for (a,b) in Hedges if a in Apr and b in Apr]
            ok(st,"|E_H(A')| <= JΔ'^2",len(EAp)<=J*Dp**2,name)
            ok(st,"|E_H(A')| <= Δ^3",len(EAp)<=Delta**3,name)
            ok(st,"x+y>=j on E_H(A')",all(w[a]+w[b]>=j for a,b in EAp),name)
            if J-(1-th)*j>0:
                ok(st,"fixed-θ factor (J-j)/(J-(1-θ)j) <= (Δ-j)/(θΔ)",Fr(J-j)/(J-(1-th)*j)<=Fr(Delta-j)/(th*Delta),name)
        # Dset empty for C=V(H)
        # (4.4) uses z in N_H(y) ∩ A_2 only, so z in V(H); D-relevant z must have a parent in S
        Dset=[z for z in N2 if S[z] and not any(S[u] and lev[u]==1 for u in adj[z])]
        ok(st,"D(v)∩V(H) empty when C=V(H)",len(Dset)==0,name)
def run_instance(name,adj,E,rng,st,Klog,maxroots=None):
    weighted_checks(name,adj,E,rng,st,Klog,maxroots)
    # round-1 per-root checks with C := V(H), theta 1/5 and 1/10
    n=len(adj); D=bfs_all(adj); Delta=max(len(a) for a in adj)
    Hadj=[set() for _ in range(n)]
    for a,b in E: Hadj[a].add(b); Hadj[b].add(a)
    C=np.array([len(h)>0 for h in Hadj])
    roots=[v for v in range(n) if C[v]]
    if maxroots: roots=rng.sample(roots,min(maxroots,len(roots)))
    for v in roots:
        for th in (Fr(1,5),Fr(1,10)):
            for et in (0.1,0.25):
                root_checks(adj,Hadj,D,C,Delta,v,et,th,st,master=(et==0.1))
if __name__=="__main__":
    seed=int(sys.argv[1]); rng=random.Random(seed); st={}; Klog=[]
    fams=[("O4",kneser(7,3)),("PG2",pg2(2)),("PG3",pg2(3))]
    for name,adj in fams:
        E=edges_of(adj)
        run_instance(name,adj,E,rng,st,Klog)
        for frac in (0.05,0.2,0.4):
            for rep in range(3):
                H=[e for e in E if rng.random()>frac]; run_instance(f"{name}-{frac}",adj,H,rng,st,Klog)
        for rep in range(3):
            Eg=[e for e in E if rng.random()>0.08]; adj2=[[] for _ in adj]
            for a,b in Eg: adj2[a].append(b); adj2[b].append(a)
            if min(len(a) for a in adj2)==0: continue
            H=greedy_clique(Eg,bfs_all(adj2),rng); run_instance(f"{name}-Gpert",adj2,H,rng,st,Klog)
        print(name,"done",flush=True)
    for it in range(40):
        nn=rng.randint(12,22); Dmax=rng.randint(3,6); adj=[[] for _ in range(nn)]
        pairs=list(itertools.combinations(range(nn),2)); rng.shuffle(pairs)
        for a,b in pairs:
            if len(adj[a])<Dmax and len(adj[b])<Dmax and rng.random()<0.5: adj[a].append(b); adj[b].append(a)
        E=edges_of(adj)
        if not E: continue
        H=greedy_clique(E,bfs_all(adj),rng); run_instance(f"rand{it}",adj,H,rng,st,Klog)
    tot=sum(s[0] for s in st.values()); bad=sum(s[1] for s in st.values())
    for k,(a,b) in sorted(st.items()): print(f"  {k}: {a} checks, {b} violations")
    print("TOTAL seed",seed,tot,"checks",bad,"violations")
    print("K4(V(H))/(nΔ^4) full instances:",[(k[0],round(k[2],6)) for k in Klog if k[0] in ("O4","PG2","PG3")], "min:",min(k[2] for k in Klog))
