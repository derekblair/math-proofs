# Exact audit of the direct (maximality-free) CCJK decomposition and the stability master inequality.
# For G (adj), H (edge set, clique in L(G)^t), Δ = Δ(G), root v of max H-degree:
#   |E(H)| <= L(j) - Def,  L(j) = (Δ-j)Σ_{m=1}^{t-1}Δ'^m + jΣ_{m=1}^{t-1}Δ'^{m-1} + (3/2)jΔ'^{t-1},
#   Def = (3/2)P + Σ_m lat_m (3Δ'^{t-1-m} - 1) + δq + δe + δ*  (all >= 0),
# plus every intermediate claim. Exact Fractions.
from fractions import Fraction as Fr
import graphs as g
def audit_root(adj,E,t,v,Delta,log=None):
    Dp=Delta-1
    Hadj=[set() for _ in adj]
    for a,b in E: Hadj[a].add(b); Hadj[b].add(a)
    U=sorted(Hadj[v]); j=len(U)
    D=g.bfs(adj,[v]); du=[g.bfs(adj,[u]) for u in U]
    INF=10**9
    lev=lambda x:D[x]
    A=set(); R=set()
    for x in range(len(adj)):
        if D[x]==INF: continue
        if x==v: A.add(x); continue
        if any(du[i][x]==D[x]-1 for i in range(j)): A.add(x)
        else: R.add(x)
    assert set(U)<=A and all(D[u]==1 for u in U)
    # S(x)
    def S(x): return frozenset(i for i in range(j) if min(D[x],du[i][x])<=t-1)
    for (a,b) in E: assert len(S(a)|S(b))==j, 'clique condition vs root edges'
    # w
    w={}
    order=sorted(A,key=lev)
    for x in order:
        if x==v: continue
        if D[x]==1: w[x]=1
        else: w[x]=sum(w[y] for y in adj[x] if y in A and D[y]==D[x]-1)
        assert w[x]>=1
    for x in A:
        if x!=v and D[x]==t: assert w[x]>=len(S(x))
    # R claims: no G-edge A_m -> R_{m+1}
    for x in A:
        for y in adj[x]:
            if y in R and x!=v: assert not (D[y]==D[x]+1), 'A_m->R_{m+1} edge'
    Rm={m:[x for x in R if D[x]==m] for m in range(1,t+2)}
    degv=len(adj[v])
    for m in range(1,t):
        assert len(Rm[m])<=(degv-j)*Dp**(m-1)
    # classify H-edges
    At=[x for x in A if D[x]==t]
    Astar={x for x in At if w[x]>=j}; Ap={x for x in At if w[x]<j}
    cls={'R':0,'cons':0,'lat':0,'Ap_up':0,'ApAp':0,'star':0}
    latm={m:0 for m in range(1,t)}
    for (a,b) in E:
        if a in Astar or b in Astar: cls['star']+=1; continue
        if a in R or b in R:
            r=a if a in R else b; o=b if r==a else a
            if D[r]>=t:
                assert (o in R and D[o]==t-1), ('R_t edge',D[r],D[o])
            cls['R']+=1; continue
        if a in Astar or b in Astar: cls['star']+=1; continue
        da,db=D[a],D[b]
        if da>t or db>t: raise AssertionError('edge beyond level t not at A*')
        if da!=db:
            lo=min(da,db)
            if max(da,db)==t: cls['Ap_up']+=1
            else: cls['cons']+=1
        else:
            if da==t: cls['ApAp']+=1
            else: cls['lat']+=1; latm[da]+=1
    assert sum(cls.values())==len(E)
    # R part bound
    Rbound=sum(len(Rm[m])*Dp for m in range(1,t))
    assert cls['R']<=Rbound
    # w sums and lateral propagation: Σ_{A_{m+1}} w <= Δ'Σ_{A_m} w - 2 latG_m (m>=1)
    W={m:sum(w[x] for x in A if D[x]==m) for m in range(1,t+1)}
    assert W[1]==j
    latG={m:sum(1 for x in A for y in adj[x] if y in A and D[x]==D[y]==m and x<y) for m in range(1,t)}
    for m in range(1,t):
        assert W[m+1]<=Dp*W[m]-2*latG[m], ('prop',m)
        assert latm[m]<=latG[m]
    # consecutive A-edges for levels <= t-1
    for m in range(1,t):
        cnt=sum(1 for (a,b) in E if a in A and b in A and {D[a],D[b]}=={m-1,m} and a not in Astar and b not in Astar)
        assert cnt<=W[m]
    assert cls['cons']<=sum(W[m] for m in range(1,t))
    # A' accounting
    mA={a:sum(1 for y in Hadj[a] if y in A and D[y]==t-1) for a in Ap}
    qp={a:sum(1 for y in Hadj[a] if y in Ap) for a in Ap}
    f={a:(Fr(3,2)*w[a]-mA[a])/(j-mA[a]) for a in Ap}
    dq=sum((j-mA[a]-qp[a])*f[a] for a in Ap); assert dq>=0
    de=Fr(0)
    for (a,b) in E:
        if a in Ap and b in Ap:
            x,y,m,n=w[a],w[b],mA[a],mA[b]
            lhs=f[a]+f[b]-1
            Q=(2*j-x-y)*(x+y-j)+(x-y)**2+y*(x-m)+x*(y-n)+2*(x-m)*(y-n)
            assert 2*(j-m)*(j-n)*lhs==Q, 'identity'
            assert x+y>=j and Q>=0
            de+=lhs
    assert cls['Ap_up']==sum(mA.values())
    dstar=sum(Fr(3,2)*w[a]-j for a in Astar); assert dstar>=sum(Fr(w[a],2) for a in Astar)
    assert cls['star']<=j*len(Astar)
    P=j*Dp**(t-1)-W[t]-2*sum(latG[m]*Dp**(t-1-m) for m in range(1,t)); assert P>=0
    L=(Delta-j)*sum(Dp**m for m in range(1,t))+j*sum(Dp**(m-1) for m in range(1,t))+Fr(3,2)*j*Dp**(t-1)
    Def=Fr(3,2)*P+sum(latm[m]*(3*Dp**(t-1-m)-1) for m in range(1,t))+dq+de+dstar
    assert len(E)<=L-Def, ('master',len(E),L,Def)
    # strengthened deficit Def2 (all G-lateral loss kept) and its lower bound
    Def2=Fr(3,2)*(j*Dp**(t-1)-W[t])-sum(latm.values())+dq+de+dstar
    assert len(E)<=L-Def2, 'master2'
    assert Def2>=(j*Dp**(t-1)-W[t])+dq+de+dstar
    LD=Delta*sum(Dp**m for m in range(0,t-1))+Fr(3,2)*Delta*Dp**(t-1)
    assert LD<=Fr(3,2)*Delta**t and LD-L==(Delta-j)*(Fr(Dp**(t-1),2)+1)
    T=Delta*sum(Dp**k for k in range(t))
    assert T<=Delta**t
    assert len(E)<=T+cls['ApAp'], 'odd-cycle isolation'
    eps=Fr(3,2)-Fr(len(E),Delta**t)
    # consequences C1-C5 (as implications of the master inequality)
    if eps>0:
        assert (Delta-j)*(Fr(Dp**(t-1),2)+1)+(j*Dp**(t-1)-W[t])+dq+de+dstar<=eps*Delta**t
        assert sum(w[a] for a in Astar)<=2*eps*Delta**t
        assert sum((j-mA[a]-qp[a])*w[a] for a in Ap)<=2*j*eps*Delta**t
        Qs=sum((2*j-w[a]-w[b])*(w[a]+w[b]-j)+(w[a]-w[b])**2+w[b]*(w[a]-mA[a])+w[a]*(w[b]-mA[b]) for (a,b) in E if a in Ap and b in Ap)
        assert Qs<=2*j*j*eps*Delta**t
        # S5 (corrected) and S6
        for eta in (Fr(1,10),Fr(1,20)):
            lo,hi=(Fr(1,2)-eta)*j,(Fr(1,2)+eta)*j
            ok=lambda a: lo<=w[a]<=hi and lo<=mA[a]<=hi
            ApE=[(a,b) for (a,b) in E if a in Ap and b in Ap]
            unb=sum(1 for (a,b) in ApE if not (ok(a) and ok(b)))
            assert unb<=2*eps*Delta**t/eta**2+2*eta*W[t]/(1-2*eta), ('S5',unb)
            bal=len(ApE)-unb; Bset={x for e in ApE if ok(e[0]) and ok(e[1]) for x in e}
            assert sum(w[a] for a in Bset)>=2*(1-4*eta)*bal, 'S6'
    return dict(j=j,E=len(E),L=float(L),Def=float(Def),slack=float(L-Def-len(E)),cls=cls,At=len(At),Astar=len(Astar),W=W)
def audit(adj,E,t):
    Delta=max(len(a) for a in adj)
    deg={}
    for a,b in E: deg[a]=deg.get(a,0)+1; deg[b]=deg.get(b,0)+1
    J=max(deg.values()); out=[]
    for v in deg:
        if deg[v]==J: out.append(audit_root(adj,E,t,v,Delta))
    return out
if __name__=='__main__':
    import sys
    O=g.kneser(7,3); r=audit(O,g.edges_of(O),3); print('O4',r[0])
    W=g.witt_truncated(); r=audit(W,g.edges_of(W),3); print('W',r[0], 'roots',len(r))
    for q in (2,3,5):
        P=g.pg2_incidence(q); r=audit(P,g.edges_of(P),3); print('PG2',q,r[0])
