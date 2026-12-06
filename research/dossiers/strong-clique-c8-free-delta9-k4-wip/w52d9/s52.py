# s52.py (from w61d9/s61.py, N = 5, BASE = 5): (5,2) E-band tree at Δ = 9 with K4PCap (DESIGN_NU 1.3.5, 4-set and 3-set, capU = BASE + d_F) closers (native, Neon review pending).
# Base: s6_9.py. # Δ = 9 port (k4d9; native, Neon review 3 minors fixed): env NEED/CAP (s5_9) or NEED/BASE/DMAX (s6_9); K4P closers disabled (NOK4=1);
# NOK4=0 is refused unless ALLOW_D10_K4P=1 (only for reproducing the Δ = 10 tree). The docstring below is the Δ = 10 original.
"""Δ=10 cells (6,0)/(6,1) search (native, Neon review pending). Lean convention f=1: F (non-edge of G[U]).
Hyps: n antitone, n_i ≤ 5 + d_F(i), 32 + |F| ≤ Σ n (E = 3 covers both t = 0, 1). Closers: weight-8 cycles with an
F-step order (t+3 ≤ n at both ends of step o[t]); K4 + v (Lemma K4P, sum min(n_k,n_v)-2 > 10, all n ≥ 5)."""
import itertools, collections, pickle, sys
N=5; V=range(N); PAIRS=list(itertools.combinations(V,2)); IDX={e:i for i,e in enumerate(PAIRS)}; NP=len(PAIRS)
def ix(a,b): return IDX[(min(a,b),max(a,b))]
CYC=[]
for L in range(4,N+1):
    for S in itertools.combinations(V,L):
        for q in itertools.permutations(S[1:]):
            if q[0]<q[-1]:
                c=(S[0],)+q; CYC.append((c,tuple(ix(c[i],c[(i+1)%L]) for i in range(L))))
import os
DMAX_GUARD = os.environ.get("ALLOW_D10_K4P", "0") != "1"
NEED=int(os.environ.get("NEED","28")); BASE=int(os.environ.get("BASE","5")); DMAX=int(os.environ.get("DMAX","9")); NOK4=os.environ.get("NOK4","1")=="1"
if False: raise SystemExit("NOK4=0 uses the Δ = 10 Lemma K4P thresholds; not valid at Δ = 9")
def feas(bits):
    capf=[BASE+sum(1 for y in V if y!=x and bits[ix(x,y)]!=0) for x in V]
    cap=[min(DMAX,c) for c in capf]
    nd=NEED+sum(1 for e in range(NP) if bits[e]==1)
    out=[]
    def rec(i,prev,cur,s):
        if i==N:
            if s>=nd: out.append(tuple(cur))
            return
        hi=min(prev,cap[i])
        for v in range(0,hi+1):
            if s+v+sum(min(v,cap[j]) for j in range(i+1,N))<nd: continue
            rec(i+1,v,cur+[v],s+v)
    rec(0,99,[],0); return out
def closers(bits):
    cl=[]
    for c,ed in CYC:
        if any(bits[e] is None for e in ed): continue
        L=len(c); fpos=[i for i in range(L) if bits[ed[i]]==1]
        if L+len(fpos)!=8: continue
        for o in itertools.permutations(fpos):
            b=collections.defaultdict(int)
            for t,i in enumerate(o):
                for x in (c[i],c[(i+1)%L]): b[x]=max(b[x],t+3)
            cl.append(('cyc',(c,o),dict(b),None))
    for K in itertools.combinations(V,4):
        if not all(bits[ix(a,b)]==0 for a,b in itertools.combinations(K,2)): continue
        for v in V:
            if v in K: continue
            capv=BASE+sum(1 for y in V if y!=v and bits[ix(v,y)]!=0)   # upper bound on capU(v) (None counted as F)
            if all(bits[ix(v,k)]==1 for k in K):
                cl.append(('k4c',(K,v),{x:5 for x in K+(v,)},([(k,v) for k in K],capv)))
            for k0 in K:
                X=tuple(k for k in K if k!=k0)
                if all(bits[ix(v,k)]==1 for k in X):
                    cl.append(('k3c',(k0,X,v),{x:5 for x in X+(v,)},([(k,v) for k in X],capv)))
    return cl
def covers(cl,S):
    kind,args,b,ex=cl
    for x,lb in b.items():
        if min(n[x] for n in S)<lb: return None
    if ex is None: return ()
    prs,capv=ex
    rs=tuple(min(min(n[k]-2,n[v]-2) for n in S) for k,v in prs)
    return rs if sum(rs)>capv else None
def score(cl,n):
    kind,args,b,ex=cl
    if any(n[x]<lb for x,lb in b.items()): return False
    if ex is None: return True
    return sum(min(n[k]-2,n[v]-2) for k,v in ex[0])>ex[1]
def nbuild(S,CL):
    if not S: return ('empty',)
    for cl in CL:
        r=covers(cl,S)
        if r is not None: return ('close',cl,r)
    best=max(CL,key=lambda cl:sum(score(cl,n) for n in S),default=None)
    if best is None or sum(score(best,n) for n in S)==0: return ('OPEN',S[:3])
    kind,args,b,ex=best
    atoms=[(x,lb) for x,lb in b.items() if min(n[x] for n in S)<lb]
    if not atoms and ex is not None:
        for k,v in ex[0]:
            for x in (k,v):
                vals=sorted(set(n[x] for n in S))
                if len(vals)>1: atoms.append((x,vals[1]))
    x,c=atoms[0]
    S1=[n for n in S if n[x]>=c]; S0=[n for n in S if n[x]<c]
    if not S1 or not S0: return ('OPEN',S[:3])
    return ('nsplit',x,c,nbuild(S0,CL),nbuild(S1,CL))
ST=collections.Counter()
def solve(bits):
    S=feas(bits)
    if not S: ST['empty']+=1; return ('empty',)
    CL=closers(bits)
    for cl in CL:
        r=covers(cl,S)
        if r is not None: ST[cl[0]]+=1; return ('close',cl,r)
    unk=[e for e in range(NP) if bits[e] is None]
    if not unk:
        t=nbuild(S,CL); ST['nt']+=1; return t
    score=collections.Counter()
    for c,ed in CYC:
        u=[e for e in ed if bits[e] is None]
        if len(u)==1: score[u[0]]+=1
    e=max(unk,key=lambda x:(score[x],-x))
    res=[]
    for v in (0,1):
        bits[e]=v; res.append(solve(bits)); bits[e]=None
    return ('split',e,res[0],res[1])
def leaves(t):
    if t[0] in ('split','nsplit'): return leaves(t[2+ (t[0]=='nsplit')])+leaves(t[3+(t[0]=='nsplit')])
    return 1
def opens(t):
    if t[0] in ('split','nsplit'): k=t[0]=='nsplit'; return opens(t[2+k])+opens(t[3+k])
    return 1 if t[0]=='OPEN' else 0
if __name__=='__main__':
    sys.setrecursionlimit(10000)
    t=solve([None]*NP); print('leaves',leaves(t),'open',opens(t),dict(ST))
    pickle.dump(t,open(os.environ.get('OUT','tree52.pkl'),'wb'))
