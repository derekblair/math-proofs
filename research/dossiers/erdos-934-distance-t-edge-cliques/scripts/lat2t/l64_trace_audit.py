# Exact audit of Neon E934-19: Lemma 6.4 pointwise ingredients and the exact trace bound tr(C_X C_Y) <= j + sum_{w!=w'} C^2/(2 a_X a_Y).
import sys, os, random
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import lemma51_audit as A51
LA=A51.LA; g=A51.g
from fractions import Fraction as Fr
from piece_l61_audit import nb_walks_from
cnt={}
def ok(n,c,info=''):
    cnt[n]=cnt.get(n,0)+1
    if not c: raise AssertionError(f'{n} VIOLATED {info}')
def audit(adj,E,t,roots=None,seed=0):
    E=[tuple(e) for e in E]; n=len(adj); Delta=max(len(a) for a in adj)
    Hadj=[set() for _ in adj]
    for a,b in E: Hadj[a].add(b); Hadj[b].add(a)
    S=[x for x in range(n) if Hadj[x]]
    if len(S)<3: return 0
    J=max(len(Hadj[x]) for x in S)
    dist={x:LA.g.bfs(adj,[x]) for x in range(n)}
    RS=S if roots is None else random.Random(seed).sample(S,min(roots,len(S)))
    e1=Fr(1,6); Fc={}; Bc={}
    def fr(v):
        if v not in Fc: Fc[v]=LA.frame(adj,Hadj,dist,v,t,J); Bc[v]=A51.balB(Fc[v],E,Fc[v]['j'],e1)
        return Fc[v]
    for v in RS: fr(v)
    # trace bound at each root with each u in U
    for v0 in RS:
        B0=sorted(Bc[v0]); U=sorted(Hadj[v0]); j=len(U)
        if not B0: continue
        f={x:[1 if dist[u][x]==t-1 else -1 for u in U] for x in B0}
        C=[[Fr(sum(f[x][a]*f[x][b] for x in B0),len(B0)) for b in range(j)] for a in range(j)]
        off=sum(C[a][b]**2 for a in range(j) for b in range(j) if a!=b)
        for ui,u in enumerate(U):
            X=[x for x in B0 if f[x][ui]==1]; Y=[x for x in B0 if f[x][ui]==-1]
            if not X or not Y: continue
            CX=[[Fr(sum(f[x][a]*f[x][b] for x in X),len(X)) for b in range(j)] for a in range(j)]
            CY=[[Fr(sum(f[x][a]*f[x][b] for x in Y),len(Y)) for b in range(j)] for a in range(j)]
            tr=sum(CX[a][b]*CY[b][a] for a in range(j) for b in range(j))
            aX=Fr(len(X),len(B0)); aY=1-aX
            ok('trace_bound', tr<=j+off/(2*aX*aY))
            ok('trace_decomp', all(C[a][b]==aX*CX[a][b]+aY*CY[a][b] for a in range(j) for b in range(j)))
    # Lemma 6.4 ingredients for pairs of roots
    for i1,v1 in enumerate(RS):
        for v2 in RS[i1:]:
            V12=Bc[v1]&Bc[v2]
            if not V12: continue
            adj12={x:[y for y in Hadj[x] if y in V12] for x in V12}   # L(v1) ∩ L(v2) = H[B(v1) ∩ B(v2)]
            for x in V12:
                Fx=fr(x); Ux=sorted(Hadj[x]); jx=len(Ux)
                s1={y for y in Ux if dist[y][v1]==t-1}; s2={y for y in Ux if dist[y][v2]==t-1}
                ok('6.4_nbrs_subset', set(adj12[x])<=set(Ux)-(s1|s2))
                f1=[1 if y in s1 else -1 for y in Ux]; f2=[1 if y in s2 else -1 for y in Ux]
                ok('6.4_identity', 4*len(set(Ux)-(s1|s2))==jx-sum(f1)-sum(f2)+sum(a*b for a,b in zip(f1,f2)))
                if v1 in Bc[x] and v2 in Bc[x]:
                    wx=Fx['w']
                    for v,ss in ((v1,s1),(v2,s2)):
                        ok('6.4_sumf', sum(1 if y in ss else -1 for y in Ux)==2*((wx[v]-Fr(jx,2))-(wx[v]-len(ss))))
            Dm=max([len(adj12[x]) for x in V12]+[0])
            for eta in (Fr(1,8),Fr(1,4)):
                thr=(Fr(1,4)+eta)*Delta; B12={x for x in V12 if len(adj12[x])>thr}
                NB=sum(sum(nb_walks_from(x,adj12,t-1).values()) for x in V12)
                bound=len(V12)*thr**(t-1)+(t-1)*len(B12)*Dm**(t-1)
                ok('6.4_walk_split', NB<=bound,(NB,bound))
    return 1
def run(seed,Nr,t):
    rng=random.Random(seed); fam=LA.fams(t)+[('C%d[3]'%(2*t+1),LA.gt.cycle_blowup(2*t+1,3))]; inst=0
    for nm,adj in fam: inst+=audit(adj,list(g.edges_of(adj)),t,roots=(12 if len(adj)>45 else None),seed=seed)
    for it in range(Nr):
        if rng.random()<0.5:
            nm,adj=rng.choice(fam); H=[ed for ed in g.edges_of(adj) if rng.random()<rng.choice([0.7,0.9,0.97])]
        else:
            adj=LA.rand_graph(rng.randint(10,30),rng.randint(3,6),rng.uniform(.3,.95),rng); H=max((LA.greedy_clique(adj,t,rng) for _ in range(4)),key=len)
        if len(H)<3: continue
        inst+=audit(adj,H,t,roots=(10 if len(adj)>45 else None),seed=seed+it)
    return inst
if __name__=='__main__':
    seed=int(sys.argv[1]); Nr=int(sys.argv[2]); t=int(sys.argv[3])
    inst=run(seed,Nr,t)
    print('6.4+trace audit t',t,'seed',seed,'instances',inst,'checks',sum(cnt.values()),'NO VIOLATION'); print(sorted(cnt.items()))
