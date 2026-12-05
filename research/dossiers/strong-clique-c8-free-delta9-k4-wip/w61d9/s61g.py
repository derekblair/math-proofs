# s61g.py: survey of cell (6,1) at Δ = 9, bands E = 2, 3 (Q = P3 / K3): exact-sum vectors n (Σ n = 28 + |F| − E,
# n_i ≤ 4 + d_F(i)) not closed by the w6 closers (weight-8 cycle SDR, K4PCap 4-/3-set), then genU(6) via ctx6 (mirror of the
# K4D9U checker at NU = 6). Native, Neon review pending; survey only (no proof).
import itertools, sys, time, collections
import networkx as nx
from ctx6 import Ctx, popc, capU
N=6; V=range(N); PAIRS=list(itertools.combinations(V,2))
CYC=[]
for L in range(4,N+1):
    for S in itertools.combinations(V,L):
        for q in itertools.permutations(S[1:]):
            if q[0]<q[-1]:
                c=(S[0],)+q; CYC.append(c)
def closed(F,n):
    isF=lambda a,b:(min(a,b),max(a,b)) in F
    for c in CYC:
        L=len(c); fpos=[i for i in range(L) if isF(c[i],c[(i+1)%L])]
        if L+len(fpos)!=8: continue
        rs=sorted(min(n[c[i]],n[c[(i+1)%L]]) for i in fpos)
        if all(rs[t]>=t+3 for t in range(len(rs))): return 'cyc'
    dF=[sum(1 for e in F if x in e) for x in V]
    for K in itertools.combinations(V,4):
        if any(isF(a,b) for a,b in itertools.combinations(K,2)): continue
        for v in V:
            if v in K: continue
            cap=4+dF[v]
            nn=[k for k in K if isF(k,v)]
            r=[min(n[k],n[v])-2 for k in nn]
            if len(nn)==4 and min(r)>=3 and sum(r)>cap: return 'k4c'
            for X in itertools.combinations(nn,3):
                rx=[min(n[k],n[v])-2 for k in X]
                if min(rx)>=3 and sum(rx)>cap: return 'k3c'
    return None
def vecs(F,need):
    dF=[sum(1 for e in F if x in e) for x in V]; cap=[4+d for d in dF]
    out=[]
    def rec(i,cur,s):
        if i==N:
            if s==need: out.append(tuple(cur))
            return
        rest=sum(cap[i+1:])
        for v in range(0,cap[i]+1):
            if s+v>need: break
            if s+v+rest<need: continue
            rec(i+1,cur+[v],s+v)
    rec(0,[],0); return out
def genU(F,m,q,cq,limit=10**6):
    Fl=sorted(F); c=Ctx(q,cq,Fl,list(m)); order=c.order(); nodes=[0]
    def rec(d,asg):
        nodes[0]+=1
        if nodes[0]>limit: raise Exception('LIMIT')
        if d==q: return c.wcheck(asg)
        a=order[d]
        for la in range(2**N):
            if not c.cond(a,la,asg): continue
            na=[(a,la)]+asg
            if any(c.cnt(na,u)>capU(Fl,u) for u in range(N)): continue
            if rec(d+1,na): return True
        return False
    r=rec(0,[]); return r,nodes[0]
QS={2:(3,[(0,1),(1,2)]),3:(3,[(0,1),(0,2),(1,2)])}
GR=[g for g in nx.graph_atlas_g() if g.number_of_nodes()==6]
E=int(sys.argv[1]); q,cq=QS[E]; T0=time.time(); st=collections.Counter(); jobs=[]
for gi,g in enumerate(GR):
    F=frozenset((min(a,b),max(a,b)) for a,b in g.edges())   # F = non-edges of G[U]
    need=28+len(F)-E
    seen=set()
    for n in vecs(F,need):
        r=closed(F,n)
        if r: st[r]+=1; continue
        # orbit reduction under Aut(F)
        key=min(tuple(n[p[x]] for x in V) for p in AUT[gi]) if False else None
        st['resid']+=1; jobs.append((gi,tuple(sorted(F)),n))
print('E',E,'residual vectors',len(jobs),dict(st),round(time.time()-T0,1),'s',flush=True)
import pickle; pickle.dump(jobs,open('resid61_e%d.pkl'%E,'wb'))
if len(sys.argv)>2 and sys.argv[2]=='gen':
    op=0; tn=0
    for gi,F,n in jobs:
        r,nd=genU(set(F),n,q,cq); tn+=nd
        if r: op+=1; print('OPEN',gi,F,n,flush=True)
    print('E',E,'genU jobs',len(jobs),'open',op,'nodes',tn,round(time.time()-T0,1),'s',flush=True)
