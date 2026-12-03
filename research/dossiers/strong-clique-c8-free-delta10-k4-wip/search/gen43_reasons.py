# INSTRUMENTED COPY (leaf-reason census for certificate design; logic unchanged). General labelled checker for (4,3) residues (native, Neon review pending). PROOF §P.
# Q-vertex label lam(a) = N_U(a) (G-neighbours in U). U-path u..v with k vertices = distinct U-vertices joined by U-edges or
# by outside connectors (common neighbours; lower bounds r from SL + triple pigeonhole, ext43), connectors distinct and
# avoiding s given outside vertices (Hall on r - s).  Rules:
#  R1 (Q-path) C[Q]-path a..b with j vertices (j=1: a=b), u in lam(a), v in lam(b): no U-path v..u with 8-j vertices
#     (u = v allowed iff 8-j = 1), slack j.
#  R2 (W-vertex t in N^C(u) ∩ W, S = N_Q(t)): S covers every C[Q]-edge ab with u not in lam(a) ∪ lam(b) (strong clique
#     with ut: t is outside Q, so t~a or t~b); for a in S and a Q-path a..b (j vertices), v in lam(b): no U-path v..u
#     with 7-j vertices, slack j+1 (u = v iff 7-j = 1).  Minimal admissible S must exist if #N^C(u) ∩ W >= 1.
#  R3 (pairs) t in N^C(u)∩W, t' in N^C(v)∩W distinct, a in S_t, b in S_t', a..b path j vertices (a=b, j=1 allowed):
#     no U-path v..u with 6-j vertices, slack j+2.
#  R4 (degree) each Q-vertex: |lam| + deg_C[Q] <= 10; #{a in Q: u in lam(a)} <= cap_u (|N_out(u)| <= cap_u).
#  R5 (demand) for each u: (n_u - k_u) * min|S| <= sum_b (10 - |lam(b)| - deg_C[Q](b)).
import json, itertools, sys, functools
sys.argv=['x','0','0']; exec(open('qfilter43b.py').read().split("BV={e:")[0])
def bounds(F,m,cap):
    Fs={tuple(sorted(e)) for e in F}; U=range(4)
    c={}
    for x,y in itertools.combinations(U,2):
        if (x,y) in Fs: c[(x,y)]=max(0,min(m[x],m[y])-2)
    r={}
    for x,y in itertools.combinations(U,2):
        best=c.get((x,y),0)
        for v in U:
            if v in (x,y): continue
            k1=tuple(sorted((x,v))); k2=tuple(sorted((y,v)))
            if k1 in c and k2 in c: best=max(best,c[k1]+c[k2]-cap[v])
        r[(x,y)]=best
    return r
QD={n:(q,cq) for n,q,cq in Qs}
def upaths(F,m):
    Fs={tuple(sorted(e)) for e in F}; cap=[10-sum(1 for e in itertools.combinations(range(4),2) if e not in Fs and x in e) for x in range(4)]
    r=bounds(F,m,cap)
    adjU=lambda a,b: tuple(sorted((a,b))) not in Fs
    UP={}  # (u,v,k) -> max slack s for which a k-vertex U-path u..v exists
    for L in range(1,5):
        for seq in itertools.permutations(range(4),L):
            for steps in itertools.product('ec',repeat=L-1):
                if any(st=='e' and not adjU(seq[i],seq[i+1]) for i,st in enumerate(steps)): continue
                rs=sorted(r[tuple(sorted((seq[i],seq[i+1])))] for i,st in enumerate(steps) if st=='c')
                k=L+len(rs)
                s=min([rs[i]-(i+1) for i in range(len(rs))],default=99)
                if s<0: continue
                key=(seq[0],seq[-1],k); UP[key]=max(UP.get(key,-1),s)
    return UP,cap
REASON={}
def bump(k): REASON[k]=REASON.get(k,0)+1
def check(F,m,q,cq,limit=None):
    UP,cap=upaths(F,m)
    def bad_up(u,v,k,s): return k>=1 and UP.get((u,v,k),-1)>=s
    adj={a:set() for a in range(q)}
    for a,b in cq: adj[a].add(b); adj[b].add(a)
    g=nx.Graph(); g.add_nodes_from(range(q)); g.add_edges_from(cq)
    PJ={j:paths_k(g,j) for j in range(2,min(q,7)+1)}
    def pj(a,b,j):
        if j==1: return a==b
        return a!=b and frozenset((a,b)) in PJ.get(j,())
    degQ=[len(adj[a]) for a in range(q)]
    labs=[frozenset(S) for r_ in range(5) for S in itertools.combinations(range(4),r_)]
    # R1 pair test between labelled vertices
    def r1(a,la,b,lb):
        for j in range(1,8):
            if not pj(a,b,j): continue
            for u in la:
                for v in lb:
                    if (u!=v or 8-j==1) and bad_up(v,u,8-j,j): return False
        return True
    order=sorted(range(q),key=lambda a:-degQ[a])
    sols=[]
    lam=[None]*q
    def wcheck():
        cnt=[sum(1 for a in range(q) if u in lam[a]) for u in range(4)]
        if any(cnt[u]>cap[u] for u in range(4)): bump('R4cap'); return False
        free=sum(10-len(lam[b])-degQ[b] for b in range(q))
        Ssets={}
        for u in range(4):
            nW=m[u]-cnt[u]
            if nW<=0: Ssets[u]=None; continue
            E=[(a,b) for a,b in cq if u not in lam[a] and u not in lam[b]]
            adm=[]
            for k in range(q+1):
                for S in itertools.combinations(range(q),k):
                    S=frozenset(S)
                    if any(T<=S for T in adm): continue
                    if not all(a in S or b in S for a,b in E): continue
                    ok=True
                    for a in S:
                        for b in range(q):
                            for j in range(1,7):
                                if not pj(a,b,j): continue
                                for v in lam[b]:
                                    if (u!=v or 7-j==1) and bad_up(v,u,7-j,j+1): ok=False;break
                                if not ok:break
                            if not ok:break
                        if not ok:break
                    # Ham-free: t a..b t with 7-vertex path
                    if ok and q>=7 and any(frozenset((a,b)) in PJ[7] for a in S for b in S if a!=b): ok=False
                    if ok: adm.append(S)
            if not adm:
                # cheap reason? an E-edge whose endpoints are both singleton-bad
                sb=set()
                for a in range(q):
                    okA=True
                    for b in range(q):
                        for j in range(1,7):
                            if not pj(a,b,j): continue
                            for v in lam[b]:
                                if (u!=v or 7-j==1) and bad_up(v,u,7-j,j+1): okA=False
                    if not okA: sb.add(a)
                if any(a in sb and b in sb for a,b in E): bump('R2empty_cheap')
                elif not E: bump('R2empty_noE')
                else: bump('R2empty_hard')
                return False
            mins=min(len(S) for S in adm)
            if nW*mins>free: bump('R5'); return False
            Ssets[u]=(nW,adm)
        # R3 pairs
        def compat(u,S,v,T):
            for a in S:
                for b in T:
                    for j in range(1,6):
                        if pj(a,b,j) and (u!=v or 6-j==1) and bad_up(v,u,6-j,j+2): return False
            return True
        for u in range(4):
            for v in range(u,4):
                if Ssets[u] is None or Ssets[v] is None: continue
                if u==v and Ssets[u][0]<2: continue
                if u!=v and max(Ssets[u][0],Ssets[v][0])<2: continue
                if not any(compat(u,S,v,T) for S in Ssets[u][1] for T in Ssets[v][1]): bump('R3'); return False
        return True
    def rec(i):
        if i==q:
            if wcheck(): sols.append(list(lam)); return True
            bump('wleaf')
            return False
        a=order[i]
        for la in labs:
            if len(la)+degQ[a]>10: bump('R4deg'); continue
            ok=r1(a,la,a,la) and all(r1(a,la,b,lam[b]) for b in order[:i])
            if not ok: bump('R1'); continue
            lam[a]=la
            if rec(i+1): return True
            lam[a]=None
        return False
    rec(0)
    return sols[0] if sols else None
if __name__=='__main__':
    r=json.load(open('ext43.json')); sel=sys.argv_sel if False else None
    tot=cl=0; left=[]
    for name,F,_,bad in r:
        if not bad or F==[[1,2],[1,3],[2,3]]: continue
        q,cq=QD[name]
        for m in bad:
            tot+=1; w=check([tuple(e) for e in F],m,q,cq)
            if w is None: cl+=1
            else: left.append((name,F,m,[sorted(x) for x in w]))
            print(name,F,m,'CLOSED' if w is None else 'open',flush=True)
    print('vectors',tot,'closed',cl)
    print('REASONS',REASON)
