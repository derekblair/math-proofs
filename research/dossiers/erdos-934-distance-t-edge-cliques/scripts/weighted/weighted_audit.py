# CANDIDATE audit for notes/WEIGHTED.md (t=3, S = V(H), fixed theta). Exact integer/Fraction checks of every
# DETERMINISTIC step that is new relative to T_STABILITY.md:
#  WA1 Lemma S' at EVERY root of H (incl. low-degree roots) with fixed theta in {1/5,1/10}  [gen_audit.audit_gen]
#  WA1c |E_H(A')| <= J*(Delta-1)^2 <= Delta^3 (so the factor 1.5 in eps' can be 1)
#  WA1b (J-j)/(J-(1-theta)j) <= (Delta-j)/(theta*Delta)  (so eps'_v = eps + 1.5 zeta_v/theta)
#  WA2 all per-root inequalities C1-C13 of T_STABILITY with C := V(H) (Bad = empty, D-set from bad = empty), every root, theta0=1/5
#  WA3 neighbour-sum double counting: sum_v sum_{w in N_m(v) cap S} rho(w) = sum_w rho(w)|N_m(w) cap S|, |N_1 cap S|<=Delta, |N_2 cap S|<=Delta(Delta-1)
#  WA4 deficit identity sum_{V(H)}(Delta-deg_H) = Delta|V(H)|-2|E(H)| and the Markov count of low roots
#  WA5 low-root bound: sum_j c_j M_j(v) <= sum_{c_j>0} c_j M_j(v) <= (3/2) max_w x(v,w)^2, |x| <= 9+|S|/Delta^2, x >= -5
import sys, random
import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')); sys.path.insert(0,'/workspace/research/HIGHPROFILE/theory/e934')
from fractions import Fraction as Fr
import numpy as np, graphs as g, tstab_audit as T, gen_audit as GA
from approach2 import rand_graph, greedy_clique
cnt={}
def ok(n,c,info=''):
    cnt[n]=cnt.get(n,0)+1
    if not c: raise AssertionError(f'{n} VIOLATED {info}')
C=[Fr(1,16),Fr(-1,2),Fr(15,16),Fr(1,2),Fr(-1)]
def audit_weighted(adj,E,label,full_gen=True,witt_roots=None):
    E=list(E); n=len(adj); Delta=max(len(a) for a in adj)
    Hadj=[set() for _ in adj]
    for a,b in E: Hadj[a].add(b); Hadj[b].add(a)
    S=[x for x in range(n) if Hadj[x]]; Ss=set(S); J=max(len(Hadj[x]) for x in S)
    # WA1/WA1b
    roots=S if witt_roots is None else random.Random(3).sample(S,witt_roots)
    for v in roots:
        j=len(Hadj[v])
        for th in (Fr(1,5),Fr(1,10)):
            if full_gen:
                r=GA.audit_gen(adj,set(E),3,v,Delta,th); ok('WA1_lemmaS_fixed_theta',True)
                ok('WA1c_EHAp<=J*Dp^2',r['nAp']<=J*(Delta-1)**2)
            if J>j: ok('WA1b_err_factor',Fr(J-j,1)/(J-(1-th)*j)<=Fr(Delta-j,1)/(th*Delta))
    # WA2: T_STABILITY per-root inequalities with C = V(H) (zeta=1 => every H-vertex is a root), theta0 = 1/5
    T.audit_instance(adj,E,1.0,0.25,label,0.2,roots=witt_roots); T.audit_instance(adj,E,1.0,0.4,label,0.2,roots=witt_roots)
    ok('WA2_tstab_C=V(H)',True)
    # WA3/WA4/WA5 need distances inside S
    dist={x:g.bfs(adj,[x]) for x in S}
    k={x:{d:sum(1 for y in S if dist[x][y]==d) for d in range(4)} for x in S}
    rng=random.Random(len(S)); rho={x:Fr(rng.randint(0,50),17) for x in S}
    for m in (1,2,3):
        lhs=sum(rho[w] for v in S for w in S if dist[v][w]==m); rhs=sum(rho[w]*k[w][m] for w in S)
        ok('WA3_double_count',lhs==rhs)
    for w in S: ok('WA3_N1',k[w][1]<=Delta); ok('WA3_N2',k[w][2]<=Delta*(Delta-1))
    defic=sum(Delta-len(Hadj[x]) for x in S); ok('WA4_deficit_identity',defic==Delta*len(S)-2*len(E))
    for zs in (Fr(1,20),Fr(1,100),Fr(1,5)):
        low=[x for x in S if Fr(Delta-len(Hadj[x]),Delta)>zs]
        ok('WA4_markov',len(low)*zs*Delta<=defic)
    # WA5 low-root bound (exact)
    idx={x:i for i,x in enumerate(S)}; A=np.zeros((len(S),len(S)),dtype=object)
    for x in S:
        for y in adj[x]:
            if y in Ss: A[idx[x],idx[y]]=1
    P=[np.identity(len(S),dtype=object)]
    for _ in range(4): P.append(P[-1].dot(A))
    for v in (S if witt_roots is None else roots):
        X={}
        for w in S:
            N22=sum(1 for y in S if dist[v][y]==2 and dist[w][y]==2)
            X[w]=Fr(9*N22-3*k[v][2]-2*k[w][2]+k[w][3],Delta**2)
            ok('WA5_x_range',-5<=X[w]<=9+Fr(len(S),Delta**2))
        Mj=[sum(Fr(int(P[jj][idx[v],idx[w]]),Delta**jj)*X[w]**2 for w in S) for jj in range(5)]
        xm=max(X[w]**2 for w in S)
        for jj in range(5): ok('WA5_Mj<=maxx2',Mj[jj]<=xm*sum(Fr(int(P[jj][idx[v],idx[w]]),Delta**jj) for w in S)); ok('WA5_rowsum',sum(int(P[jj][idx[v],idx[w]]) for w in S)<=Delta**jj)
        tot=sum(c*M for c,M in zip(C,Mj)); pos=sum(c*M for c,M in zip(C,Mj) if c>0)
        ok('WA5_low_root',tot<=pos<=Fr(3,2)*xm)
    return 1
if __name__=='__main__':
    seed=int(sys.argv[1]) if len(sys.argv)>1 else 1; N=int(sys.argv[2]) if len(sys.argv)>2 else 40
    rng=random.Random(seed); inst=0
    O=g.kneser(7,3); inst+=audit_weighted(O,g.edges_of(O),'O4')
    for q in (2,3): Pq=g.pg2_incidence(q); inst+=audit_weighted(Pq,g.edges_of(Pq),f'PG{q}')
    for it in range(N):
        kk=rng.random()
        if kk<0.5:
            adj=rng.choice([O,g.pg2_incidence(2),g.pg2_incidence(3)])
            H=[e for e in g.edges_of(adj) if rng.random()<rng.choice([0.6,0.8,0.95])]
        else:
            adj=rand_graph(rng.randint(10,20),rng.randint(3,6),rng.uniform(.3,.9),rng); H=greedy_clique(adj,3,rng)
        if len(H)<3: continue
        inst+=audit_weighted(adj,H,'')
    if '--witt' in sys.argv:
        W=g.witt_truncated(); EW=[e for e in g.edges_of(W) if rng.random()<0.97]
        inst+=audit_weighted(W,EW,'Witt',full_gen=True,witt_roots=3)
    print('seed',seed,'instances',inst,'checks',sum(cnt.values()),'(+ inner tstab/gen asserts)','NO VIOLATION')
    print(sorted(cnt.items())); print('tstab inner checks',sum(T.cnt.values()))
