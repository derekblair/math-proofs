# Independent exact audit of Neon E934-17 Lemma 5.1 (adjacent-root fiber lemma) on true t-strong cliques.
# B(v0), B(u) = balanced sets (eta1 in {1/20,1/10,1/6}), theta=1/5, as in LATERAL_2T. d2(u) is replaced by its
# actual value d2act(u) = 1 - sum_{B(u)} m_u / Delta^t (the proof only uses sum_{B(u)} m_u >= (1-d2) Delta^t).
import sys, random
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0,'/workspace/research/HIGHPROFILE/theory/e934'); sys.path.insert(0,'/workspace/research/HIGHPROFILE/theory/e934/gen_t')
import lat2t_audit as LA
import graphs as g
from fractions import Fraction as Fr
cnt={}; stats={'pairs':0,'Wgood_nonempty':0,'Yboth_nonempty':0,'excess>0':0,'miss>0':0}
def ok(n,c,info=''):
    cnt[n]=cnt.get(n,0)+1
    if not c: raise AssertionError(f'{n} VIOLATED {info}')
def balB(F,E,j,e1):
    w=F['w']; m=F['m']; Aps=F['Aps']; lo,hi=(Fr(1,2)-e1)*j,(Fr(1,2)+e1)*j
    inwin=lambda a: lo<=w[a]<=hi and lo<=m[a]<=hi
    return set(x for a,b in E if a in Aps and b in Aps and inwin(a) and inwin(b) for x in (a,b))
def audit(adj,E,t,roots=None,seed=0):
    E=[tuple(e) for e in E]; n=len(adj); Delta=max(len(a) for a in adj); Dp=Delta-1; P1=Delta**(t-1)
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
    for e1 in (Fr(1,20),Fr(1,10),Fr(1,6)):
        for v0 in RS:
            F0=fr(v0); B0=balB(F0,E,F0['j'],e1)
            if not B0: continue
            for u in sorted(Hadj[v0]):
                Fu=fr(u); ju=Fu['j']; Bu=balB(Fu,E,ju,e1); wu=Fu['w']; mu=Fu['m']
                Wu=[w for w in sorted(Hadj[u]) if w!=v0]
                # ---- Lemma 5.2 (child balance, exact pointwise form) at coordinate w=u, root v0 ----
                Zw=[z for z in Bu if dist[v0][z]==t-1]; sq_phi=0; sq_err=0
                for z in Bu:
                    Ch=[x for x in Hadj[z] if x in B0]; nz=len(Ch)
                    phi=sum(1 if dist[u][x]==t-1 else -1 for x in Ch)
                    dl=wu[z]-Fr(ju,2); sz=Fu['s'][z]; wm=wu[z]-mu[z]; gz=J-nz
                    ok('CB_up', phi-2*dl <= (ju-nz)+2*sz)
                    ok('CB_lo', phi-2*dl >= (ju-nz)-2*wm-2*(len(Hadj[z])-nz))
                    err=(Delta-ju)+3*gz+2*sz+2*wm
                    ok('CB_abs', abs(phi-2*dl)<=err)
                    if z in Zw: sq_phi+=phi*phi; sq_err+=err*err
                    if phi!=0: stats['phi!=0']=stats.get('phi!=0',0)+1
                    stats['CBz']=stats.get('CBz',0)+1
                ok('CB_sum', sq_phi<=8*sum((wu[z]-Fr(ju,2))**2 for z in Bu)+2*sq_err)
                Nt1u={x for x in range(n) if dist[u][x]==t-1}
                X=[x for x in B0 if x in Nt1u]; Y=[y for y in B0 if y not in Nt1u]; Yb=[y for y in Y if y in Bu]
                stats['pairs']+=1
                Du=P1-len(X)
                zeta_u=Fr(Delta-ju,Delta)
                d2a=1-Fr(sum(mu[y] for y in Bu),Delta**t)
                ok('d2act_ge_Adef', len(Fu['At1'])>=(1-d2a)*P1)   # |A_{t-1}(u)| >= (1-d2) Delta^{t-1}
                Xw={w:[] for w in Wu}; Xge2=[]; X0=[]
                for x in X:
                    hits=[w for w in Wu if dist[w][x]==t-2]
                    if len(hits)==1: Xw[hits[0]].append(x)
                    elif len(hits)>=2: Xge2.append(x)
                    else: X0.append(x)
                    ok('c<=w', len(hits)<=wu.get(x,0) or x not in Fu['A'], (len(hits),wu.get(x)))
                for w in Wu: ok('|Xw|<=Dp^(t-2)', len(Xw[w])<=Dp**(t-2))
                ok('X0_in_R', all(x not in Fu['A'] for x in X0))
                ok('|X0|<=zeta', len(X0)<=(Delta-ju)*Dp**(t-2))
                excw=sum(wu[x]-1 for x in Fu['At1'])
                ok('|Xge2|<=sum(w-1)', len(Xge2)<=excw)
                ok('sum(w-1)<=d2', excw<=d2a*P1)
                # (1) W_good count
                Wg=[w for w in Wu if 2*len(Xw[w])>=Delta**(t-2)]
                ok('Wbad', (len(Wu)-len(Wg))<=2*(Fr(Du,P1)+zeta_u+d2a)*Delta, (len(Wu),len(Wg)))
                lamC=Fr(len(S),P1)-3; d3a=2-Fr(len(Bu),P1)
                ok('Y\\B(u)', len([y for y in Y if y not in Bu])<=(lamC+d2a+d3a)*P1)
                if Wg: stats['Wgood_nonempty']+=1
                if not Yb: continue
                stats['Yboth_nonempty']+=1
                M=Delta*Du+2*d2a*Delta**t+sum(Delta-len(Hadj[y]) for y in B0)
                Wp=[w for w in Wu if Xw[w]]
                miss_g=0; miss_all=0; exc_g=0; exc_p=0; defs=0; frob=Fr(0)
                for y in Yb:
                    Su={w for w in Hadj[u] if dist[w][y]==t-1}
                    ok('v0_notin_Su', v0 not in Su)
                    hit=set(); Nsum=0
                    for w in Wp:
                        N=sum(1 for x in Xw[w] if x in Hadj[y])   # L(v0)-edges (x,y in B0)
                        if N>=1: ok('impl', w in Su, (y,w)); hit.add(w)
                        Nsum+=N
                        if w in Wg:
                            exc_g+=max(N-1,0)
                            I=1 if w in Su else 0
                            miss_g+=max(I-min(N,1),0); frob+=Fr(max(I-min(N,1),0),len(Xw[w]))
                        exc_p+=max(N-1,0)
                    miss_all+=len(Su-hit)
                    ok('sumN<=m<=w', Nsum<=mu[y]<=wu[y])
                    dy=wu[y]-len(Su); ok('def>=0',dy>=0); defs+=dy
                    ok('exc_y', sum(max(sum(1 for x in Xw[w] if x in Hadj[y])-1,0) for w in Wp)<=dy+len(Su-hit))
                defB=sum(wu[y]-sum(1 for w in Hadj[u] if dist[w][y]==t-1) for y in Bu)
                ok('miss<=M', miss_g<=miss_all<=M, (miss_all,M))
                ok('exc<=defY+M', exc_g<=exc_p<=defs+miss_all)
                ok('exc<=defB+M', exc_p<=defB+M)
                fp=sum(Fr(max((1 if w in {w2 for w2 in Hadj[u] if dist[w2][y]==t-1} else 0)-min(sum(1 for x in Xw[w] if x in Hadj[y]),1),0),len(Xw[w])) for y in Yb for w in Wp)
                if Wp: ok('frobWp<=miss/min|Xw|', fp<=Fr(miss_all,min(len(Xw[w]) for w in Wp)))
                if Wg: ok('frob<=2M/D^(t-2)', frob<=Fr(2*M,Delta**(t-2)))
                if exc_p>0: stats['excess>0']+=1
                if miss_all>0: stats['miss>0']+=1
    return 1
def run(seed,Nr,t):
    rng=random.Random(seed); fam=LA.fams(t)+[('C%d[3]'%(2*t+1),LA.gt.cycle_blowup(2*t+1,3))]; inst=0
    for nm,adj in fam: inst+=audit(adj,list(g.edges_of(adj)),t,roots=(8 if len(adj)>45 else None),seed=seed)
    for it in range(Nr):
        k_=rng.random()
        if k_<0.45:
            nm,adj=rng.choice(fam); H=[ed for ed in g.edges_of(adj) if rng.random()<rng.choice([0.6,0.8,0.95])]
        elif k_<0.65:
            nm,adj0=rng.choice(fam); adj=[set(a) for a in adj0]; D0=max(len(a) for a in adj)
            for _ in range(rng.randint(1,4)):
                a,b=rng.sample(range(len(adj)),2)
                if b not in adj[a] and len(adj[a])<D0 and len(adj[b])<D0: adj[a].add(b); adj[b].add(a)
            H=LA.greedy_clique(adj,t,rng)
        else:
            adj=LA.rand_graph(rng.randint(10,40),rng.randint(3,7),rng.uniform(.3,.95),rng); H=max((LA.greedy_clique(adj,t,rng) for _ in range(4)),key=len)
        if len(H)<3: continue
        inst+=audit(adj,H,t,roots=(6 if len(adj)>45 else None),seed=seed+it)
    return inst
if __name__=='__main__':
    seed=int(sys.argv[1]); Nr=int(sys.argv[2]); t=int(sys.argv[3])
    inst=run(seed,Nr,t)
    print('Lemma5.1 audit t',t,'seed',seed,'instances',inst,'checks',sum(cnt.values()),'NO VIOLATION'); print(stats); print(sorted(cnt.items()))
