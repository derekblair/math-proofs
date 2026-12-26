# [VER934-3] independent exact audit of T_GEN deterministic inequalities, general t (run at t=4; sanity t=5). New code.
import numpy as np, itertools, random, sys
from fractions import Fraction as Fr
from collections import deque
from v_graphs import bfs_all, kneser, edges_of
def gq22():
    duads=list(itertools.combinations(range(6),2))
    synth=[s for s in itertools.combinations(duads,3) if len(set(sum(s,())))==6]
    assert len(synth)==15
    P=len(duads); adj=[[] for _ in range(30)]
    for i,d in enumerate(duads):
        for l,s in enumerate(synth):
            if d in s: adj[i].append(P+l); adj[P+l].append(i)
    return adj
def blowup_cycle(L,k):  # C_L[k]: replace each vertex by k independent copies, complete bipartite between consecutive
    n=L*k; adj=[[] for _ in range(n)]
    for i in range(L):
        for a in range(k):
            for b in range(k):
                x=i*k+a; y=((i+1)%L)*k+b; adj[x].append(y); adj[y].append(x)
    return adj
def greedy(E,D,t,rng):
    E=E[:]; rng.shuffle(E); H=[]
    for (a,b) in E:
        if all(min(D[a,c],D[a,d],D[b,c],D[b,d])<=t-1 for (c,d) in H): H.append((a,b))
    return H
def is_clique(E,D,t): return all(min(D[a,c],D[a,d],D[b,c],D[b,d])<=t-1 for (a,b),(c,d) in itertools.combinations(E,2))
LPc={4:{0:Fr(31434173879,4238790000000),1:Fr(-1612860,38516947),4:Fr(102917111,99488893),5:Fr(-1)}}
def K_check(adj,D,C,Delta,t):
    idx=np.flatnonzero(C); n=len(idx)
    if n<2: return []
    sc=2**t
    F=np.zeros((n,n),dtype=object)
    Dsub=D[np.ix_(idx,idx)]
    Fi=np.where(Dsub<=t,(-2.0)**(t-Dsub.clip(0,t)),0.0)   # 2^t*psi(d) = (-1)^d 2^(t-d) up to global sign
    G=Fi@Fi.T/ (4.0**t)
    pos={v:i for i,v in enumerate(idx)}; A=np.zeros((n,n))
    for v in idx:
        for u in adj[v]:
            if u in pos: A[pos[v],pos[u]]=1
    Bm=A/Delta; I=np.eye(n)
    out=[]
    hs={"u^t(1-u)":{t:1.0,t+1:-1.0}} if t%2==0 else {}
    if t in LPc: hs["LP"]={k:float(v) for k,v in LPc[t].items()}
    if t%2==1:
        k=12*(t-1)/4**t; hs["h_t^o"]={0:3*(t-2)/4**t,1:-k,t-1:1.0,t:k,t+1:-1.0}
    for name,h in hs.items():
        M=sum(c*np.linalg.matrix_power(Bm,j) for j,c in h.items())
        K=float((G*G*M).sum()); lm=np.linalg.eigvalsh((M+M.T)/2).min()
        out.append((name,K,lm,n))
    return out
def audit_root(adj,Hadj,D,C,Delta,t,v,eta,theta,st,master):
    def ok(k,c):
        s=st.setdefault(k,[0,0]); s[0]+=1
        if not c: s[1]+=1; print("VIOLATION",k,"root",v,"t",t,file=sys.stderr)
    n=len(adj); j=len(Hadj[v]); J=max(len(h) for h in Hadj)
    if j<1: return
    Dp=Delta-1; lev=D[v]; U=sorted(Hadj[v]); Uf=D[U].min(axis=0)
    N={m:set(np.flatnonzero(lev==m)) for m in range(t+3)}
    A={1:set(U)}
    for m in range(2,t+1): A[m]={x for x in N[m] if Uf[x]==m-1}
    R={m:N[m]-A[m] for m in range(1,t+1)}
    w={u:1 for u in U}
    for m in range(2,t+1):
        for x in A[m]: w[x]=sum(w[y] for y in adj[x] if y in A[m-1])
    r={x:1 for x in R[1]}
    for m in range(2,t+1):
        for x in N[m]: r[x]=sum(r.get(y,0) for y in adj[x] if lev[y]==m-1)
    VH=[len(h)>0 for h in Hadj]
    Ast={a for a in A[t] if w[a]>=(1-theta)*j}; Ap=A[t]-Ast
    mH={a:len(Hadj[a]&A[t-1]) for a in A[t]}; qH={a:len(Hadj[a]&Ap) for a in Ap}
    EH={(a,b) for a in range(n) for b in Hadj[a] if a<b}
    EAp=[(a,b) for (a,b) in EH if a in Ap and b in Ap]
    lat=lambda y: sum(1 for z in adj[y] if lev[z]==lev[y])
    if master:
        W={m:sum(w[x] for x in A[m]) for m in range(1,t+1)}
        latH=sum(1 for (a,b) in EH for m in range(1,t) if a in A[m] and b in A[m])
        Lj=(Delta-j)*sum(Dp**m for m in range(1,t))+j*sum(Dp**(m-1) for m in range(1,t))+Fr(3,2)*j*Dp**(t-1)
        fp={a:(Fr(3,2)*w[a]-mH[a])/(J-mH[a]) for a in Ap}
        dq=sum((J-mH[a]-qH[a])*fp[a] for a in Ap); de=Fr(0); Err=Fr(0)
        for (a,b) in EAp:
            X,Y,m1,n1=w[a],w[b],mH[a],mH[b]
            Qp=(2*J-X-Y)*(X+Y-j)+(X-Y)**2+Y*(X-m1)+X*(Y-n1)+2*(X-m1)*(Y-n1)
            de+=Fr(Qp,2*(J-m1)*(J-n1)); Err+=Fr((J-j)*(2*J-X-Y),2*(J-m1)*(J-n1))
        ds=sum(Fr(3,2)*w[a]-J for a in Ast)
        Def=Fr(3,2)*(j*Dp**(t-1)-W[t])-latH+dq+de+ds
        ok("S' master (general t)",len(EH)<=Lj-Def+Err)
        F3=sum(w[y]*lat(y)*Dp**(t-1-l) for l in range(1,t) for y in A[l])
        ok("F3 weighted refinement",F3<=j*Dp**(t-1)-W[t])
    lo,hi=Fr(1,2)-Fr(eta),Fr(1,2)+Fr(eta); lo*=j; hi*=j
    bal=lambda a: lo<=w[a]<=hi and lo<=mH[a]<=hi
    B=set()
    for (a,b) in EAp:
        if bal(a) and bal(b): B|={a,b}
    st.setdefault("_rootsB",[0,0]); st["_rootsB"][0]+=1; st["_rootsB"][1]+= (len(B)>0)
    Lset=A[t-1]|B
    # good-walk bound
    P=[[Fr(0),Fr(1)],[hi/Delta,1-lo/Delta]]
    def matpow(M,e):
        Rm=[[Fr(1),Fr(0)],[Fr(0),Fr(1)]]
        for _ in range(e): Rm=[[sum(Rm[i][k]*M[k][jj] for k in range(2)) for jj in range(2)] for i in range(2)]
        return Rm
    Pt=matpow(P,t-1)
    good_step=lambda z,z2: (z in A[t-1] and z2 in B) or (z in B and (z2 in A[t-1] or z2 in B))
    # good(w): DP on walks of length t-1 with all good steps, ending in A_{t-1}
    def good_from(s):
        cur={s:1}
        for _ in range(t-1):
            nx={}
            for z,c in cur.items():
                for z2 in adj[z]:
                    if good_step(z,z2): nx[z2]=nx.get(z2,0)+c
            cur=nx
        return sum(c for z,c in cur.items() if z in A[t-1])
    def allwalks_to_level(s):
        cur={s:1}
        for _ in range(t-1):
            nx={}
            for z,c in cur.items():
                for z2 in adj[z]: nx[z2]=nx.get(z2,0)+c
            cur=nx
        return sum(c for z,c in cur.items() if lev[z]==t-1)
    Cl=np.flatnonzero(C)
    isN=((lev==t-1)&C).astype(np.int64)
    Np=((D==t-1).astype(np.int64)*C[None,:])@isN
    totbad=0
    for s in Lset:
        g=good_from(s); allw=allwalks_to_level(s)
        st_=0 if s in A[t-1] else 1
        ok("P_t good-walk bound",g<=Delta**(t-1)*Pt[st_][0])
        ok("N' <= walks to level t-1",Np[s]<=allw)
        totbad+=allw-g
    Ebad=sum(1 for z in Lset for z2 in adj[z] if not good_step(z,z2))
    ok("sum bad <= (t-1)Δ^(t-2) E_bad",totbad<=(t-1)*Delta**(t-2)*Ebad)
    e_up=sum(1 for z in A[t-1] for z2 in adj[z] if lev[z2]<=t-2)
    e_lat=sum(1 for z in A[t-1] for z2 in adj[z] if lev[z2]==t-1)
    e_down=sum(1 for z in A[t-1] for z2 in adj[z] if lev[z2]==t and z2 not in B)
    e_esc=sum(1 for z in B for z2 in adj[z] if z2 not in Lset)
    ok("E_bad = up+lat+down+esc",Ebad==e_up+e_lat+e_down+e_esc)
    ok("e_up<=Δ|N_{t-2}|",e_up<=Delta*len(N[t-2]))
    latGA=sum(1 for z in A[t-1] for z2 in adj[z] if z2 in A[t-1])//2
    ok("e_lat<=2latG(A)+Δ|R|",e_lat<=2*latGA+Delta*len(R[t-1]))
    ok("e_down<=W(A_t\\B)",e_down<=sum(w[a] for a in A[t] if a not in B))
    unbalB=sum(1 for z in B for z2 in Hadj[z] if z2 in Ap and z2 not in B)
    HtoAst=sum(1 for z in B for z2 in Hadj[z] if z2 in Ast)
    ok("e_esc decomposition",e_esc<=Delta*len(R[t-1])+sum(Delta-len(Hadj[z]) for z in B)+unbalB+HtoAst)
    ok("H-edges B->R_t/N_{>=t+1} absent (F4)",all(lev[z2]<=t and z2 not in R[t] for z in B for z2 in Hadj[z]))
    ok("Σ_B(Δ-degH) <= |B|(Δ-J)+Σ_B(J-m-q)",sum(Delta-len(Hadj[z]) for z in B)<=len(B)*(Delta-J)+sum(J-mH[z]-qH[z] for z in B))
    ok("a_{t-1}+2a_t=1 (chain)", (lambda M: M[0][0]+2*M[1][0]==1)(matpow([[Fr(0),Fr(1)],[Fr(1,2),Fr(1,2)]],t-1)))
    # double count
    lhs=sum(Np[x] for x in Cl); rhs=sum(int(((D[x]==t-1)&C).sum()) for x in Cl if lev[x]==t-1)
    ok("Σ_w N' = Σ_x k_{t-1}(x)",lhs==rhs)
    ok("|A_{t-1}∩V(H)|Δ' >= Σ_B m",sum(1 for x in A[t-1] if VH[x])*Dp>=sum(mH[a] for a in B))
    # edge lemma
    if C[v]:
        el=sum(Np[x] for x in Cl if lev[x]==1)
        ok("edge lemma_t",el<=sum((w.get(y,0)+r.get(y,0))*lat(y)*Dp**(t-1-l) for l in range(1,t) for y in N[l]))
    # D sets
    Dset={}; inC=lambda x: bool(C[x])
    chain={v} if C[v] else set()
    for m in range(1,t):
        chain_m={x for x in A[m] if inC(x) and any(y in chain for y in adj[x] if (lev[y]==m-1))}
        Dset[m]=A[m]-chain_m; chain=chain_m
    for m in range(2,t-1):
        ok("D recursion",len(Dset[m])<=sum(1 for x in A[m] if VH[x] and not C[x])+Delta*len(Dset[m-1])+sum(Delta-len(Hadj[y]) for y in A[m-1] if C[y]))
    if t>=3:
        ok("D_{t-1}∩V(H) recursion",sum(1 for x in Dset[t-1] if VH[x])<=sum(1 for x in A[t-1] if VH[x] and not C[x])+Delta*len(Dset[t-2]))
    if not C[v]: return
    pos={x:i for i,x in enumerate(Cl)}; nC=len(Cl)
    AC=np.zeros((nC,nC),dtype=object)
    for x in Cl:
        for y in adj[x]:
            if y in pos: AC[pos[x],pos[y]]=1
    e=np.zeros(nC,dtype=object); e[pos[v]]=1
    Wk=[e]
    for _ in range(t+1): Wk.append(AC.dot(Wk[-1]))
    for x in Cl:
        i=pos[x]
        if x in A[t-1] and x not in Dset[t-1]: ok("A^{t-1}>=1 on S",Wk[t-1][i]>=1)
        if x in B: ok("A^t >= m - |N_H∩D|",Wk[t][i]>=mH[x]-len(Hadj[x]&Dset[t-1]))
        if lev[x]==t: ok("A^t <= w+r at level t",Wk[t][i]<=w.get(x,0)+r.get(x,0))
        Lw=sum(max(0,lo-len(Hadj[y]&Dset[t-1])) for y in adj[x] if C[y] and y in B)
        ok("A^{t+1} >= L(w)",Wk[t+1][i]>=Lw); ok("L<=lo*n_B",Lw<=lo*sum(1 for y in adj[x] if C[y] and y in B))
    # identity (1.2), exact with integers scaled by 4^t: psi_int(d)=(-2)^(t-d)
    k=lambda y,d: int(((D[y]==d)&C).sum())
    kle=lambda y: sum(int(((D[y]==dd)&C).sum())*Fr(1,2**dd) for dd in range(t-1))
    for x in Cl:
        g4=sum(((-2)**(t-int(D[v,z])) if D[v,z]<=t else 0)*((-2)**(t-int(D[x,z])) if D[x,z]<=t else 0) for z in Cl)
        X=9*Np[x]-3*k(v,t-1)-2*k(x,t-1)+k(x,t)
        bd=4**t*(kle(v)+kle(x))+3*(sum(k(v,dd)+k(x,dd) for dd in range(t-1))+int(((D[v]>t)&C).sum())+int(((D[x]>t)&C).sum()))
        ok("(1.2) |4^t G - X| bound",abs(g4-X)<=bd)
        if x==v: ok("(1.3) g(v,v)",g4==sum(k(v,dd)*4**(t-dd) for dd in range(t+1)))
PARAMS=((0.25,0.2),(0.4,0.0),(0.3,0.1))
def instance(name,adj,H,t,rng,st,Klog,maxroots=None,zetas=(0.0,0.25,0.5),params=None):
    params=params or PARAMS
    n=len(adj); D=bfs_all(adj); Delta=max(len(a) for a in adj)
    Hadj=[set() for _ in range(n)]
    for a,b in H: Hadj[a].add(b); Hadj[b].add(a)
    VH=np.array([len(h)>0 for h in Hadj])
    for z in zetas:
        C=VH&np.array([len(h)>=(1-z)*Delta for h in Hadj])
        if C.sum()<2: continue
        for (nm,K,lm,nc) in K_check(adj,D,C,Delta,t):
            s=st.setdefault("K_h>=0 & λmin(M)>=0 on core",[0,0]); s[0]+=1
            if K< -1e-9 or lm< -1e-9: s[1]+=1; print("KNEG",name,nm,K,lm,file=sys.stderr)
            Klog.append((name,z,nm,K/(nc*Delta**(2*t-2))))
        roots=[v for v in range(n) if C[v]]
        if maxroots and len(roots)>maxroots: roots=rng.sample(roots,maxroots)
        for v in roots:
            for i,(et,th) in enumerate(params):
                audit_root(adj,Hadj,D,C,Delta,t,v,et,Fr(th).limit_denominator(100),st,master=(i==0))
if __name__=="__main__":
    t=int(sys.argv[1]); seed=int(sys.argv[2]);
    if seed==303: PARAMS=((0.49,0.0),(0.45,0.2))
    rng=random.Random(seed); st={}; Klog=[]
    fams=[]
    if t==4: fams=[("GQ22",gq22()),("O4",kneser(7,3)),("C9[2]",blowup_cycle(9,2))]
    if t==5: fams=[("C11[2]",blowup_cycle(11,2))]
    for name,adj in fams:
        E=edges_of(adj); D=bfs_all(adj); full=is_clique(E,D,t)
        H=E if full else greedy(E,D,t,rng)
        print(name,"n",len(adj),"Δ",max(map(len,adj)),"|E|",len(E),"E is t-clique:",full,"|H|",len(H),flush=True)
        instance(name,adj,H,t,rng,st,Klog)
        for frac in (0.05,0.15,0.3):
            for rep in range(3):
                instance(f"{name}-del{frac}",adj,[e for e in H if rng.random()>frac],t,rng,st,Klog)
        for rep in range(4):  # G perturbation: add random edges respecting a degree cap, then re-greedy
            Dmax=max(map(len,adj))+1; adj2=[list(a) for a in adj]
            for _ in range(len(adj)//3):
                a,b=rng.sample(range(len(adj)),2)
                if b not in adj2[a] and len(adj2[a])<Dmax and len(adj2[b])<Dmax: adj2[a].append(b); adj2[b].append(a)
            E2=edges_of(adj2); D2=bfs_all(adj2)
            instance(f"{name}-Gpert",adj2,greedy(E2,D2,t,rng),t,rng,st,Klog)
    for it in range(40):
        nn=rng.randint(14,26); Dm=rng.randint(3,5); adj=[[] for _ in range(nn)]
        pr=list(itertools.combinations(range(nn),2)); rng.shuffle(pr)
        for a,b in pr:
            if len(adj[a])<Dm and len(adj[b])<Dm and rng.random()<0.35: adj[a].append(b); adj[b].append(a)
        E=edges_of(adj)
        if len(E)<3: continue
        D=bfs_all(adj); instance(f"rand{it}",adj,greedy(E,D,t,rng),t,rng,st,Klog)
    tot=sum(s[0] for k,s in st.items() if not k.startswith('_')); bad=sum(s[1] for k,s in st.items() if not k.startswith('_'))
    for k,(a,b) in sorted(st.items()): print(f"  {k}: {a} {'roots, nonempty B: '+str(b) if k.startswith('_') else 'checks, '+str(b)+' violations'}")
    print(f"TOTAL t={t} seed={seed}: {tot} checks, {bad} violations")
    print("full-H K_h/(nΔ^(2t-2)):",[(a,c,round(d,8)) for a,b,c,d in Klog if b==0.0 and '-' not in a and not a.startswith('rand')])
