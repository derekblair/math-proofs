# [VER934] independent graph-level checks (new code; does not import author scripts).
import numpy as np, itertools, random, sys
from fractions import Fraction as Fr
from collections import deque
def bfs_all(adj):
    n=len(adj); D=np.full((n,n),99,dtype=np.int64)
    for s in range(n):
        D[s,s]=0; dq=deque([s])
        while dq:
            a=dq.popleft()
            for b in adj[a]:
                if D[s,b]==99: D[s,b]=D[s,a]+1; dq.append(b)
    return D
def kneser(nn,k):
    V=list(itertools.combinations(range(nn),k)); S=[set(v) for v in V]
    return [[j for j in range(len(V)) if not (S[i]&S[j])] for i in range(len(V))]
def pg2(q):  # q prime
    pts=[]
    for a in range(q):
        for b in range(q): pts.append((a,b,1))
    for a in range(q): pts.append((a,1,0))
    pts.append((1,0,0)); P=len(pts)
    adj=[[] for _ in range(2*P)]
    for i,p in enumerate(pts):
        for l,L in enumerate(pts):
            if sum(x*y for x,y in zip(p,L))%q==0: adj[i].append(P+l); adj[P+l].append(i)
    return adj
def witt():
    g=[1,0,1,0,1,1,1,0,0,0,1,1]  # 1+x^2+x^4+x^5+x^6+x^10+x^11
    rows=[]
    for i in range(12):
        r=[0]*23
        for k,c in enumerate(g):
            if c: r[(i+k)%23]^=1
        rows.append(r)
    octs=[]
    for msk in range(1<<12):
        w=[0]*23
        for i in range(12):
            if msk>>i&1: w=[a^b for a,b in zip(w,rows[i])]
        w=w+[sum(w)%2]
        if sum(w)==8: octs.append(frozenset(i for i in range(24) if w[i]))
    assert len(octs)==759, len(octs)
    V=[o for o in octs if 23 not in o]
    adj=[[j for j in range(len(V)) if not (V[i]&V[j])] for i in range(len(V))]
    return adj
def edges_of(adj): return sorted({(min(a,b),max(a,b)) for a in range(len(adj)) for b in adj[a]})
def is_clique(E,D):
    for (a,b),(c,d) in itertools.combinations(E,2):
        if min(D[a,c],D[a,d],D[b,c],D[b,d])>2: return False
    return True
def greedy_clique(E,D,rng):
    E=E[:]; rng.shuffle(E); H=[]
    for (a,b) in E:
        if all(min(D[a,c],D[a,d],D[b,c],D[b,d])<=2 for (c,d) in H): H.append((a,b))
    return H
psi8={0:8,1:-4,2:2,3:-1}
cj=[Fr(1,16),Fr(-1,2),Fr(15,16),Fr(1,2),Fr(-1)]
def K4_check(adj,D,Cmask,Delta):
    idx=np.flatnonzero(Cmask); n=len(idx)
    F=np.vectorize(lambda d: psi8.get(int(d),0))(D[np.ix_(idx,idx)]).astype(np.int64)
    G64=F@F.T
    A=np.zeros((n,n)); pos={v:i for i,v in enumerate(idx)}
    for v in idx:
        for u in adj[v]:
            if u in pos: A[pos[v],pos[u]]=1
    B=A/Delta; I=np.eye(n); M=(I-B@B)@(B-I/4)@(B-I/4)
    K=float(((G64.astype(float)/64)**2*M).sum())
    return K, np.linalg.eigvalsh((M+M.T)/2).min(), n
def root_checks(adj,Hadj,D,Cmask,Delta,v,eta,theta,stats,master=True):
    n=len(adj); j=len(Hadj[v]);  J=max(len(h) for h in Hadj)
    if j<1: return
    Dp=Delta-1; lev=D[v]; U=sorted(Hadj[v]); Ufar=D[U].min(axis=0)
    N=[set(np.flatnonzero(lev==mm)) for mm in range(5)]
    A={1:set(U)}; 
    for mm in (2,3): A[mm]={x for x in N[mm] if Ufar[x]==mm-1}
    R={mm:N[mm]-A[mm] for mm in (1,2,3)}
    w={u:1 for u in U}
    for mm in (2,3):
        for x in A[mm]: w[x]=sum(w[y] for y in adj[x] if y in A[mm-1])
    # r(x): level-increasing paths from R_1
    r={x:1 for x in R[1]}
    for mm in (2,3):
        for x in N[mm]: r[x]=sum(r.get(y,0) for y in adj[x] if lev[y]==mm-1 and y in r)
    Astar={a for a in A[3] if w[a]>=(1-theta)*j}; Ap=A[3]-Astar
    mH={a:len(Hadj[a]&A[2]) for a in A[3]}; qH={a:len(Hadj[a]&Ap) for a in Ap}
    EH={(a,b) for a in range(n) for b in Hadj[a] if a<b}
    EAp=[(a,b) for (a,b) in EH if a in Ap and b in Ap]
    def ok(name,cond):
        stats[name]=stats.get(name,[0,0]); stats[name][0]+=1
        if not cond: stats[name][1]+=1; print("VIOLATION",name,"root",v,file=sys.stderr)
    if master:
        W={mm:sum(w[x] for x in A[mm]) for mm in (1,2,3)}
        lat=sum(1 for (a,b) in EH for mm in (1,2) if a in A[mm] and b in A[mm])
        Lj=(Delta-j)*(Dp+Dp**2)+j*(1+Dp)+Fr(3,2)*j*Dp**2
        fp={a:(Fr(3,2)*w[a]-mH[a])/(J-mH[a]) for a in Ap}
        dq=sum((J-mH[a]-qH[a])*fp[a] for a in Ap)
        de=Fr(0); Err=Fr(0)
        for (a,b) in EAp:
            X,Y,mm_,nn_=w[a],w[b],mH[a],mH[b]
            Qp=(2*J-X-Y)*(X+Y-j)+(X-Y)**2+Y*(X-mm_)+X*(Y-nn_)+2*(X-mm_)*(Y-nn_)
            ok("x+y>=j",X+Y>=j); ok("Q+>=0",Qp>=0)
            de+=Fr(Qp,2*(J-mm_)*(J-nn_)); Err+=Fr((J-j)*(2*J-X-Y),2*(J-mm_)*(J-nn_))
        ds=sum(Fr(3,2)*w[a]-J for a in Astar)
        Def=Fr(3,2)*(j*Dp**2-W[3])-lat+dq+de+ds
        ok("S' master",len(EH)<=Lj-Def+Err)
        if J-(1-theta)*j>0: ok("Err bound",Err<=len(EAp)*Fr(J-j)/(J-Fr(1-theta)*j if theta else J-j) if (J-j)>0 or theta>0 else Err==0)
        if J<=Fr(3,2)*(1-Fr(theta))*j: ok("d*>=0",ds>=0)
    lo,hi=(0.5-eta)*j,(0.5+eta)*j
    bal=lambda a: lo<=w[a]<=hi and lo<=mH[a]<=hi
    Bset=set()
    for (a,b) in EAp:
        if bal(a) and bal(b): Bset|={a,b}
    C=Cmask
    if not C[v]: return
    Dset={z for z in A[2] if (not C[z]) or not any(C[u] for u in adj[z] if lev[u]==1)}
    Cl=np.flatnonzero(C)
    is2C=((lev==2)&C).astype(np.int64)
    N22=( (D==2).astype(np.int64)*C[None,:] ) @ is2C   # N22[w]
    k2=((D==2)&C[None,:]).sum(1); k3=((D==3)&C[None,:]).sum(1); k4=((D>=4)&C[None,:]).sum(1)
    latdeg={z:sum(1 for y in adj[z] if lev[y]==2) for z in N[2]}
    p={z:sum(1 for y in adj[z] if lev[y]==1) for z in N[2]}
    for ww in Cl:
        if lev[ww] in (2,3):
            bd=sum(min(w[z],hi) for z in adj[ww] if z in A[3])+Delta*sum(1 for z in adj[ww] if lev[z]==1) \
               +sum(latdeg[z] for z in adj[ww] if lev[z]==2)+sum(sum(1 for y in adj[z] if y in R[2]) for z in adj[ww] if lev[z]==3) \
               +sum(max(0,w[z]-hi) for z in adj[ww] if z in A[3])
            ok("P1 N22 pointwise",N22[ww]<=bd+1e-9)
        if ww in Bset: ok("P1b |N(w)∩N3|<=Δ-m",sum(1 for z in adj[ww] if lev[z]==3)<=Delta-mH[ww])
    lhs=sum(N22[ww] for ww in Cl if 2<=lev[ww]<=4)
    rhs=sum(sum(1 for y in Cl if D[x,y]==2 and lev[y]>=2) for x in Cl if lev[x]==2)
    ok("P2 double count",lhs==rhs)
    # P3 identity (scaled by 64)
    F=np.vectorize(lambda d: psi8.get(int(d),0))(D[:,Cl]).astype(np.int64)
    G64v=F@F[v]
    for ww in Cl:
        approx=9*N22[ww]-3*k2[v]-2*k2[ww]+k3[ww]
        ok("P3 G_psi approx",abs(G64v[ww]-approx)<=64*2*(1+Delta)+3*(2+2*Delta+k4[v]+k4[ww]))
    ok("P3b G(v,v)",G64v[v]==64+16*sum(1 for x in Cl if lev[x]==1)+4*k2[v]+k3[v])
    # walks in G[C]
    pos={x:i for i,x in enumerate(Cl)}; nC=len(Cl)
    AC=np.zeros((nC,nC),dtype=np.int64)
    for x in Cl:
        for y in adj[x]:
            if y in pos: AC[pos[x],pos[y]]=1
    e=np.zeros(nC,dtype=np.int64); e[pos[v]]=1
    W1=AC@e; W2=AC@W1; W3=AC@W2; W4=AC@W3
    for ww in Cl:
        i=pos[ww]
        if lev[ww]==2: ok("P5 A2<=p",W2[i]<=p[ww])
        if ww in Bset or True:
            Lw=sum(max(0,lo-sum(1 for z in adj[y] if z in Dset)) for y in adj[ww] if C[y] and y in Bset)
            ok("P4 A4>=sum_y",W4[i]>=Lw-1e-9)
            ok("P4b L<=Δ^2/2",Lw<=Delta*lo+1e-9)
    # geodesic 3-walks in C
    geo={}
    for a in Cl:
        if lev[a]==1 and AC[pos[v],pos[a]]:
            for b in adj[a]:
                if C[b] and lev[b]==2:
                    for c in adj[b]:
                        if C[c] and lev[c]==3: geo[c]=geo.get(c,0)+1
    for c,g in geo.items(): ok("P5b geo3<=w+r",g<=w.get(c,0)+r.get(c,0))
    # P6 edge lemma
    latG1=sum(1 for a in N[1] for b in adj[a] if lev[b]==1)//2
    lhs=sum(N22[ww] for ww in Cl if lev[ww]==1)
    ok("P6 edge lemma",lhs<=2*Delta*latG1+sum(p[z]*latdeg[z] for z in N[2]))
    # P7
    hitB=sum(1 for x in A[2] if Hadj[x]&Bset)
    if Delta>1: ok("P7 hitB",hitB*(Delta-1)>=sum(mH[a] for a in Bset))
    if Bset and lo>0: ok("P7b |B|<=W3/lo",len(Bset)*lo<=sum(w[x] for x in A[3]))
def instance(name,adj,Hedges,rng,etas=(0.1,0.25),thetas=(0,Fr(1,10),Fr(1,4)),zetas=(0.0,0.25,0.5),maxroots=None,stats=None,K4log=None):
    n=len(adj); D=bfs_all(adj); Delta=max(len(a) for a in adj)
    Hadj=[set() for _ in range(n)]
    for a,b in Hedges: Hadj[a].add(b); Hadj[b].add(a)
    VH=np.array([len(h)>0 for h in Hadj])
    for z in zetas:
        C=VH&np.array([len(h)>=(1-z)*Delta for h in Hadj])
        if C.sum()<2: continue
        K,lm,nc=K4_check(adj,D,C,Delta)
        stats.setdefault("K4>=0 on core",[0,0]); stats["K4>=0 on core"][0]+=1
        stats.setdefault("lambda_min(M)>=0",[0,0]); stats["lambda_min(M)>=0"][0]+=1
        if K< -1e-7*max(1,nc*Delta**4): stats["K4>=0 on core"][1]+=1; print("K4 NEG",name,z,K,file=sys.stderr)
        if lm< -1e-9: stats["lambda_min(M)>=0"][1]+=1
        if K4log is not None: K4log.append((name,z,nc,K/(nc*Delta**4)))
        roots=[v for v in range(n) if C[v]]
        if maxroots: roots=rng.sample(roots,min(maxroots,len(roots)))
        for v in roots:
            for th in thetas:
                for et in etas:
                    root_checks(adj,Hadj,D,C,Delta,v,et,th,stats,master=(et==etas[0]))
if __name__=="__main__":
    seed=int(sys.argv[1]) if len(sys.argv)>1 else 1
    rng=random.Random(seed); stats={}; K4log=[]
    fams=[("O4",kneser(7,3)),("PG2",pg2(2)),("PG3",pg2(3)),("PG5",pg2(5))]
    if seed==1: fams.append(("Witt",witt()))
    for name,adj in fams:
        E=edges_of(adj); D=bfs_all(adj)
        print(name,"n",len(adj),"Δ",max(map(len,adj)),"|E|",len(E),"E/Δ^3",round(len(E)/max(map(len,adj))**3,4),"clique?",is_clique(E,D) if len(E)<1000 else "skip",flush=True)
        big=name in("Witt",)
        mr=4 if big else (12 if name=="PG5" else None)
        instance(name,adj,E,rng,maxroots=mr,stats=stats,K4log=K4log,thetas=(0,Fr(1,4)) if big else (0,Fr(1,10),Fr(1,4)))
        for frac in (0.05,0.2,0.4):
            for rep in range(1 if big else 3):
                H=[e for e in E if rng.random()>frac]
                instance(f"{name}-{frac}",adj,H,rng,maxroots=mr,stats=stats,K4log=K4log,thetas=(0,Fr(1,4)) if big else (0,Fr(1,10),Fr(1,4)))
        # G-perturbation: delete a few G-edges, re-greedy clique
        if not big:
            for rep in range(3):
                Eg=[e for e in E if rng.random()>0.08]
                adj2=[[] for _ in adj]
                for a,b in Eg: adj2[a].append(b); adj2[b].append(a)
                D2=bfs_all(adj2); H=greedy_clique(Eg,D2,rng)
                instance(f"{name}-Gpert",adj2,H,rng,maxroots=mr,stats=stats,K4log=K4log)
    for it in range(60):
        nn=rng.randint(12,22); Dmax=rng.randint(3,6)
        adj=[[] for _ in range(nn)]
        pairs=list(itertools.combinations(range(nn),2)); rng.shuffle(pairs)
        for a,b in pairs:
            if len(adj[a])<Dmax and len(adj[b])<Dmax and rng.random()<0.5: adj[a].append(b); adj[b].append(a)
        E=edges_of(adj)
        if not E: continue
        D=bfs_all(adj); H=greedy_clique(E,D,rng)
        instance(f"rand{it}",adj,H,rng,stats=stats,K4log=K4log)
    tot=sum(s[0] for s in stats.values()); bad=sum(s[1] for s in stats.values())
    for k,(a,b) in sorted(stats.items()): print(f"  {k}: {a} checks, {b} violations")
    print("TOTAL",tot,"checks",bad,"violations")
    print("K4/(nΔ^4) min over instances:",min(k[3] for k in K4log), "full-H values:",[(k[0],round(k[3],6)) for k in K4log if k[0] in("O4","PG2","PG3","PG5","Witt") and k[1]==0.0])
