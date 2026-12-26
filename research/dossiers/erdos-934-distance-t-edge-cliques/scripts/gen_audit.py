# Exact audit of the GENERALIZED master inequality (Lemma S') at an ARBITRARY root v of H-degree j,
# J := Δ(H) >= j, A*-threshold θ: A* = {a in A_t : w(a) >= (1-θ)j}, A' = A_t \ A*.
#   f'(a) = (3w/2 - m)/(J - m);  2(J-m)(J-n)(f'1+f'2-1) = Q+ - (2J-x-y)(J-j),
#   Q+ = (2J-x-y)(x+y-j) + (x-y)^2 + y(x-m) + x(y-n) + 2(x-m)(y-n) >= 0.
#   |E(H)| <= L(j) - Def' + Err,  Err = Σ_{A'-edges} (J-j)(2J-x-y)/(2(J-m)(J-n)) <= |E_H(A')|(J-j)/(J-(1-θ)j),
#   Def' = (3/2)P + Σ lat_m(3Δ'^{t-1-m}-1) + δq' + δe' + δ*'  with δq' = Σ(J-m-q)f' >= 0, δe' = Σ Q+/(2(J-m)(J-n)) >= 0,
#   δ*' = Σ_{A*}(3w/2 - J) >= 0 whenever J <= (3/2)(1-θ)j.
from fractions import Fraction as Fr
import graphs as g
def audit_gen(adj,E,t,v,Delta,theta):
    Dp=Delta-1
    Hadj=[set() for _ in adj]
    for a,b in E: Hadj[a].add(b); Hadj[b].add(a)
    J=max(len(s) for s in Hadj)
    U=sorted(Hadj[v]); j=len(U)
    D=g.bfs(adj,[v]); du=[g.bfs(adj,[u]) for u in U]; INF=10**9
    A=set(); R=set()
    for x in range(len(adj)):
        if D[x]==INF: continue
        if x==v or any(du[i][x]==D[x]-1 for i in range(j)): A.add(x)
        else: R.add(x)
    S=lambda x: frozenset(i for i in range(j) if min(D[x],du[i][x])<=t-1)
    w={}
    for x in sorted(A,key=lambda y:D[y]):
        if x==v: continue
        w[x]=1 if D[x]==1 else sum(w[y] for y in adj[x] if y in A and D[y]==D[x]-1)
    At=[x for x in A if D[x]==t]
    thr=(1-theta)*j
    Astar={x for x in At if w[x]>=thr}; Ap=set(At)-Astar
    for x in At:
        if len(S(x))==j: assert x in Astar
    Rm={m:[x for x in R if D[x]==m] for m in range(1,t+2)}
    cls={'R':0,'cons':0,'lat':0,'Ap_up':0,'ApAp':0,'star':0}; latm={m:0 for m in range(1,t)}
    for (a,b) in E:
        if a in Astar or b in Astar: cls['star']+=1; continue
        if a in R or b in R: cls['R']+=1; continue
        da,db=D[a],D[b]
        assert da<=t and db<=t, 'edge beyond level t not at A*'
        if da!=db: cls['Ap_up' if max(da,db)==t else 'cons']+=1
        elif da==t: cls['ApAp']+=1
        else: cls['lat']+=1; latm[da]+=1
    assert cls['R']<=sum(len(Rm[m])*Dp for m in range(1,t))
    W={m:sum(w[x] for x in A if D[x]==m) for m in range(1,t+1)}
    latG={m:sum(1 for x in A for y in adj[x] if y in A and D[x]==D[y]==m and x<y) for m in range(1,t)}
    assert cls['cons']<=sum(W[m] for m in range(1,t))
    mA={a:sum(1 for y in Hadj[a] if y in A and D[y]==t-1) for a in Ap}
    qp={a:sum(1 for y in Hadj[a] if y in Ap) for a in Ap}
    fp={a:(Fr(3,2)*w[a]-mA[a])/(J-mA[a]) for a in Ap}
    dq=sum((J-mA[a]-qp[a])*fp[a] for a in Ap); assert dq>=0
    de=Fr(0); Err=Fr(0); nAp=0
    for (a,b) in E:
        if a in Ap and b in Ap:
            nAp+=1
            x,y,m,n=w[a],w[b],mA[a],mA[b]
            Qp=(2*J-x-y)*(x+y-j)+(x-y)**2+y*(x-m)+x*(y-n)+2*(x-m)*(y-n)
            assert x+y>=j and Qp>=0
            e=Fr((J-j)*(2*J-x-y),2*(J-m)*(J-n))
            assert fp[a]+fp[b]-1==Fr(Qp,2*(J-m)*(J-n))-e, 'gen identity'
            de+=Fr(Qp,2*(J-m)*(J-n)); Err+=e
    if J>j: assert Err<=nAp*Fr(J-j)/(J-thr), 'Err bound'
    else: assert Err==0
    if j==J and theta==0:   # Neon E934-3 step 2: Σ_{A'}(w-m) <= 8δq + 16δe at max-degree roots
        assert sum(w[a]-mA[a] for a in Ap)<=8*dq+16*de, 'w-m bound'
    dstar=sum(Fr(3,2)*w[a]-J for a in Astar)
    if J<=Fr(3,2)*thr: assert dstar>=0
    assert cls['star']<=J*len(Astar)
    P=j*Dp**(t-1)-W[t]-2*sum(latG[m]*Dp**(t-1-m) for m in range(1,t)); assert P>=0
    L=(Delta-j)*sum(Dp**m for m in range(1,t))+j*sum(Dp**(m-1) for m in range(1,t))+Fr(3,2)*j*Dp**(t-1)
    Def=Fr(3,2)*P+sum(latm[m]*(3*Dp**(t-1-m)-1) for m in range(1,t))+dq+de+dstar
    assert len(E)<=L-Def+Err, ('gen master',len(E),L,Def,Err)
    return dict(j=j,J=J,slack=float(L-Def+Err-len(E)),Err=float(Err),nAp=nAp)
def audit_all(adj,E,t,thetas=(Fr(0),Fr(1,10),Fr(1,4))):
    Delta=max(len(a) for a in adj); deg={}
    for a,b in E: deg[a]=deg.get(a,0)+1; deg[b]=deg.get(b,0)+1
    out=[]
    for v in deg:          # roots with j>=1 only (S′ needs j>=1)
        for th in thetas: out.append(audit_gen(adj,E,t,v,Delta,th))
    return out
if __name__=='__main__':
    import random, sys
    from approach2 import rand_graph, greedy_clique
    O=g.kneser(7,3); EO=g.edges_of(O)
    r=audit_all(O,EO,3); print('O4 all roots',len(r),'min slack',min(x['slack'] for x in r))
    for q in (2,3):
        P=g.pg2_incidence(q); r=audit_all(P,g.edges_of(P),3); print('PG',q,len(r),min(x['slack'] for x in r))
    seed=int(sys.argv[1]) if len(sys.argv)>1 else 1; N=int(sys.argv[2]) if len(sys.argv)>2 else 300
    rng=random.Random(seed); cnt=0; defic=0
    W=g.witt_truncated(); EW=list(g.edges_of(W))
    for it in range(N):
        k=rng.random()
        if k<0.25:   # O4 / PG with deleted H-edges: near-extremal with degree deficits
            adj=rng.choice([O,g.pg2_incidence(2),g.pg2_incidence(3)]); t=3
            H=[e for e in g.edges_of(adj) if rng.random()<rng.choice([0.6,0.8,0.95])]
        else:
            t=rng.choice([2,3,3,4]); adj=rand_graph(rng.randint(8,22),rng.randint(2,6),rng.uniform(.2,.9),rng)
            H=greedy_clique(adj,t,rng)
            if k<0.5: H=[e for e in H if rng.random()<0.8]
        if not H: continue
        for x in audit_all(adj,set(H),t):
            cnt+=1; defic+= x['j']<x['J']
    print('seed',seed,'random root audits',cnt,'with j<J',defic,'NO VIOLATION')
    if '--witt' in sys.argv:
        rr=random.Random(seed); H=set(e for e in EW if rr.random()<0.9)
        deg={}
        for a,b in H: deg[a]=deg.get(a,0)+1; deg[b]=deg.get(b,0)+1
        roots=rr.sample(sorted(deg),12); Delta=15
        res=[audit_gen(W,H,3,v,Delta,th) for v in roots for th in (Fr(0),Fr(1,10))]
        print('Witt 90% H, 12 roots x2 θ: min slack',min(x['slack'] for x in res),'max Err',max(x['Err'] for x in res))
