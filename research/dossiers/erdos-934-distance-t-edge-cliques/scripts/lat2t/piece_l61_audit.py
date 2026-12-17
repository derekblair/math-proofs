# Exact audit of (P) the piece-size lemma and (6.1) Neon's robust Step 1 (Lemma 6.1, E934-18) on true t-strong cliques.
# Combinatorial parts exact (ints/Fractions); spectral parts (Pi_u, sigma_2, u_1) in float64 with 1e-7 relative slack.
import sys, os, random, math
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import lemma51_audit as A51
LA=A51.LA; g=A51.g
import numpy as np
from fractions import Fraction as Fr
cnt={}; worst={}
def ok(n,c,info=''):
    cnt[n]=cnt.get(n,0)+1
    if not c: raise AssertionError(f'{n} VIOLATED {info}')
def ratio(n,lhs,rhs):
    if rhs>1e-6: worst[n]=max(worst.get(n,0),lhs/rhs)
def components(nodes,adjL):
    seen=set(); comps=[]
    for s in nodes:
        if s in seen: continue
        st=[s]; seen.add(s); c=[]
        while st:
            a=st.pop(); c.append(a)
            for b in adjL[a]:
                if b not in seen: seen.add(b); st.append(b)
        comps.append(c)
    return comps
def nb_walks_from(x,adjK,l):
    # dict endpoint -> number of non-backtracking walks of length l in adjK from x (exact)
    cur={(None,x):1}
    for _ in range(l):
        nx={}
        for (p,a),c in cur.items():
            for b in adjK[a]:
                if b!=p: nx[(a,b)]=nx.get((a,b),0)+c
        cur=nx
    ends={}
    for (p,a),c in cur.items(): ends[a]=ends.get(a,0)+c
    return ends
def piece_lemma(K,adjL,dist,Delta,t):
    Ks=set(K); adjK={a:[b for b in adjL[a] if b in Ks] for a in K}
    n=len(K); E2=sum(len(adjK[a]) for a in K); D=max(len(adjK[a]) for a in K)
    if E2==0: return
    l=t-1; NB=0; waste_tot=Fr(0); P1=Delta**(t-1); Dp=Delta-1
    for x in K:
        ends=nb_walks_from(x,adjK,l); nbx=sum(ends.values()); NB+=nbx
        Nt1=sum(1 for y in dist[x] if dist[x][y]==t-1) if isinstance(dist[x],dict) else sum(1 for d in dist[x] if d==t-1)
        kappa=1-Fr(Nt1,P1)
        waste=Delta*Dp**(l-1)-Nt1
        ok('P_waste<=kappa', waste<=kappa*P1); ok('P_waste>=0', waste>=0)
        ok('P_distinct', len(ends)>=nbx-waste, (len(ends),nbx,waste))
        ok('P_ends_in_K', all(y in Ks for y in ends))
        waste_tot+=waste   # = kappa_hat(x)*Delta^(t-1) <= kappa(x)*Delta^(t-1)
    BR=Fr(E2**l, n**(l-1)) - (l-1)*n*D**(l-1)
    ok('P_BR', NB>=BR, (NB,BR))
    ok('P_upper', NB<=n*n+waste_tot)
    d=Fr(E2,n)
    ok('P_size', n>=d**l-(l-1)*D**(l-1)-waste_tot/n)
    cnt['P_pieces_tight']=cnt.get('P_pieces_tight',0)
    ratio('P_size(rhs/n)', float(d**l-(l-1)*D**(l-1)-waste_tot/n), n)
def audit(adj,E,t,roots=None,seed=0,svals=(1,2,4)):
    E=[tuple(e) for e in E]; n=len(adj); Delta=max(len(a) for a in adj); P1=Delta**(t-1)
    Hadj=[set() for _ in adj]
    for a,b in E: Hadj[a].add(b); Hadj[b].add(a)
    S=[x for x in range(n) if Hadj[x]]
    if len(S)<3: return 0
    J=max(len(Hadj[x]) for x in S)
    dist={x:LA.g.bfs(adj,[x]) for x in range(n)}
    RS=S if roots is None else random.Random(seed).sample(S,min(roots,len(S)))
    Fc={}
    def fr(v):
        if v not in Fc: Fc[v]=LA.frame(adj,Hadj,dist,v,t,J)
        return Fc[v]
    e1=Fr(1,6)
    for v0 in RS:
        F0=fr(v0); B0=A51.balB(F0,E,F0['j'],e1)
        if not B0: continue
        adjL0={a:[b for b in Hadj[a] if b in B0] for a in B0}
        comps=components(sorted(B0),adjL0)
        for K in comps: piece_lemma(K,adjL0,dist,Delta,t)
        for u in sorted(Hadj[v0]):
            Fu=fr(u); ju=Fu['j']; Bu=A51.balB(Fu,E,ju,e1); wu=Fu['w']; mu=Fu['m']
            if not Bu: continue
            Nu=sorted(Hadj[u]); Wu=[w for w in Nu if w!=v0]
            if not Wu: continue
            Bl=sorted(Bu); idx={y:i for i,y in enumerate(Bl)}
            adjLu={a:[b for b in Hadj[a] if b in Bu] for a in Bl}
            deg=np.array([len(adjLu[a]) for a in Bl],float)
            # Y_low and its Markov bound
            Ylow={y for y in Bl if 4*len(adjLu[y])<ju}
            sB=sum(Fu['s'][y] for y in Bl)
            unbB=sum(1 for y in Bl for z in Hadj[y] if z in Fu['Aps'] and z not in Bu)
            ok('6.1_Ylow', len(Ylow)*ju<=12*(sB+unbB))
            # spectral objects at root u
            Aadj=np.zeros((len(Bl),len(Bl)))
            for a in Bl:
                for b in adjLu[a]: Aadj[idx[a],idx[b]]=1
            dinv=np.array([1/math.sqrt(d) if d>0 else 0 for d in deg])
            Nn=dinv[:,None]*Aadj*dinv[None,:]
            evals,evecs=np.linalg.eigh(np.eye(len(Bl))+Nn)
            fu=lambda y,w: 1.0 if dist[w][y]==t-1 else -1.0
            h={w:np.sqrt(deg)*np.array([fu(y,w) for y in Bl]) for w in Wu}
            # fibers at (v0,u)
            Nt1u={x for x in range(n) if dist[u][x]==t-1}
            X=[x for x in B0 if x in Nt1u]; Yb=[y for y in B0 if y not in Nt1u and y in Bu]
            fib={}
            for x in X:
                hits=[w for w in Wu if dist[w][x]==t-2]
                if len(hits)==1: fib[x]=hits[0]
            Su={y:{w for w in Nu if dist[w][y]==t-1} for y in Yb}
            for y in Yb: ok('6.1_v0notinSu', v0 not in Su[y])
            for s in svals:
                if s>len(Bl): continue
                Pi=evecs[:,:s]  # bottom-s eigenvectors of I+N(u)
                res={w:h[w]-Pi@(Pi.T@h[w]) for w in Wu}
                lhs3=0.0; rhs_terms=dict(sig=0.0,M=0,cut=0,E=0.0,dd=Fr(0)); Ystar_tot=0; Xtot=len(X); maxsig=0.0; sq=0.0
                for K in comps:
                    Ks=set(K); Xi=[x for x in K if x in Nt1u]; Yi=[y for y in K if y in Yb and y not in Ylow]
                    if not Xi or not Yi: continue
                    xi={x:i for i,x in enumerate(Xi)}; wi={w:i for i,w in enumerate(Wu)}
                    Bm=np.zeros((len(Yi),len(Xi))); M=np.zeros((len(Yi),len(Wu),),int); Sm=np.zeros((len(Yi),len(Wu)),int)
                    Mglob=0; cut=0
                    for a,y in enumerate(Yi):
                        used=set()
                        for x in adjL0[y]:
                            if x in xi and x in fib and fib[x] not in used:
                                used.add(fib[x]); Bm[a,xi[x]]=1; M[a,wi[fib[x]]]=1
                            if x in Nt1u and x not in Ks: cut+=1
                        for w in Wu:
                            if w in Su[y]: Sm[a,wi[w]]=1
                        # global misses: w in Su(y) with no L(v0)-edge into the whole clean fibre X_w
                        hitg={fib[x] for x in adjL0[y] if x in fib}
                        Mglob+=len([w for w in Su[y] if w not in hitg])
                    ok('6.1_0<=M<=S', np.all(M<=Sm))
                    Mi=int((Sm-M).sum())
                    ok('6.1_Mi<=glob+cut', Mi<=Mglob+cut)
                    U_,sv,Vt=np.linalg.svd(Bm)
                    s2=sv[1] if len(sv)>1 else 0.0; u1=np.abs(U_[:,0])
                    Ei=sum(float(np.sum(res[w][[idx[y] for y in Yi]]**2)) for w in Wu)
                    S_f=Sm.astype(float); P1S=np.outer(u1,u1@S_f)
                    lhs1=float(np.sum((S_f-P1S)**2))
                    rhs1=2*math.sqrt(2)*s2*math.sqrt((s+1)*len(Xi)*len(Yi))+2*Mi+Ei/ju
                    ok('6.1(1)', lhs1<=rhs1*(1+1e-7)+1e-9, (lhs1,rhs1)); ratio('6.1(1)',lhs1,rhs1)
                    # (2)
                    a=u1@S_f; ahat=np.zeros_like(a) if np.linalg.norm(a)==0 else math.sqrt(ju/2)*a/np.linalg.norm(a)
                    dd=sum((wu[y]-Fr(ju,2))**2+(wu[y]-len(Su[y]))**2 for y in Yi)
                    sr=float(np.sum((S_f-ahat[None,:])**2))
                    ok('6.1(2)_r', sr<=8*lhs1+8*float(dd)/ju+1e-7*(1+sr))
                    Fi=2*S_f-1; fbar=Fi.mean(axis=0)
                    lhs2=float(np.sum((Fi-fbar)**2))
                    ok('6.1(2)_mean', lhs2<=32*lhs1+32*float(dd)/ju+1e-7*(1+lhs2)); ratio('6.1(2)_mean',lhs2,32*lhs1+32*float(dd)/ju)
                    gvec=2*(ahat>=0.5)-1
                    ok('6.1(2)_bin', 0.25*float(np.sum((Fi-gvec[None,:])**2))<=4*sr+1e-7*(1+sr))
                    lhs3+=lhs2; rhs_terms['M']+=Mglob; rhs_terms['cut']+=cut; rhs_terms['E']+=Ei; rhs_terms['dd']+=dd
                    sq+=math.sqrt(len(Xi)*len(Yi)); maxsig=max(maxsig,s2); Ystar_tot+=len(Yi)
                if Ystar_tot:
                    # (3): with the actual sum of E_i, actual misses, and dd over Y* (subset of B(u))
                    rhs3=64*math.sqrt(2)*maxsig*math.sqrt((s+1)*Xtot*Ystar_tot)+64*rhs_terms['M']+64*rhs_terms['cut']+32*rhs_terms['E']/ju+32*float(rhs_terms['dd'])/ju
                    ok('6.1(3)', lhs3<=rhs3*(1+1e-7)+1e-9); ratio('6.1(3)',lhs3,rhs3)
                    # captured-mass identity: sum_w ||(I-Pi)h_w||^2 over all B(u) >= sum_i E_i
                    ok('6.1(3)_Esum', rhs_terms['E']<=sum(float(np.sum(res[w]**2)) for w in Wu)+1e-7)
    return 1
def run(seed,Nr,t):
    rng=random.Random(seed); fam=LA.fams(t)+[('C%d[3]'%(2*t+1),LA.gt.cycle_blowup(2*t+1,3))]; inst=0
    for nm,adj in fam: inst+=audit(adj,list(g.edges_of(adj)),t,roots=(6 if len(adj)>45 else None),seed=seed)
    for it in range(Nr):
        k_=rng.random()
        if k_<0.5:
            nm,adj=rng.choice(fam); H=[ed for ed in g.edges_of(adj) if rng.random()<rng.choice([0.7,0.9,0.97])]
        else:
            adj=LA.rand_graph(rng.randint(10,36),rng.randint(3,6),rng.uniform(.3,.95),rng); H=max((LA.greedy_clique(adj,t,rng) for _ in range(4)),key=len)
        if len(H)<3: continue
        inst+=audit(adj,H,t,roots=(5 if len(adj)>45 else None),seed=seed+it)
    return inst
if __name__=='__main__':
    seed=int(sys.argv[1]); Nr=int(sys.argv[2]); t=int(sys.argv[3])
    inst=run(seed,Nr,t)
    print('piece+6.1 audit t',t,'seed',seed,'instances',inst,'checks',sum(cnt.values()),'NO VIOLATION')
    print('worst lhs/rhs:',{k:round(v,4) for k,v in worst.items()}); print(sorted(cnt.items()))
