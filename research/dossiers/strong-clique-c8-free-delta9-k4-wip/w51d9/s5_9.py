# Δ = 9 port (k4d9; native, Neon review 3 minors fixed): env NEED/CAP (s5_9) or NEED/BASE/DMAX (s6_9); K4P closers disabled (NOK4=1);
# NOK4=0 is refused unless ALLOW_D10_K4P=1 (only for reproducing the Δ = 10 tree). The docstring below is the Δ = 10 original.
"""Δ=10 cell (5,2) abstraction (native, Neon review pending). f=1: F. n antitone, n_i ≤ 6 + d_F(i), NEED + |F| ≤ Σ n.
Closers: weight-8 cycles + SDR; K4 + v (Lemma K4P); optional LQ 2-path (Lemma Q; only when a dense Q exists)."""
import itertools, collections, pickle, sys
N=5; V=range(N); PAIRS=list(itertools.combinations(V,2)); IDX={e:i for i,e in enumerate(PAIRS)}; NP=len(PAIRS)
def ix(a,b): return IDX[(min(a,b),max(a,b))]
CYC=[]
for L in range(4,N+1):
    for S in itertools.combinations(V,L):
        for q in itertools.permutations(S[1:]):
            if q[0]<q[-1]:
                c=(S[0],)+q; CYC.append((c,tuple(ix(c[i],c[(i+1)%L]) for i in range(L))))
THR={'k4':10,'k4p':9}
A_=sys.argv[1:] if __name__=="__main__" else ["0","0","0"]
NEED=int(A_[0]); LQ=int(A_[1]); RES=int(A_[2]) if len(A_)>2 else 0
import os
DMAX_GUARD = os.environ.get("ALLOW_D10_K4P", "0") != "1"
CAP=int(os.environ.get("CAP","5")); NOK4=os.environ.get("NOK4","1")=="1"
if not NOK4 and DMAX_GUARD: raise SystemExit("NOK4=0 uses the Δ = 10 Lemma K4P thresholds; not valid at Δ = 9")
def feas(bits):
    cap=[CAP+sum(1 for y in V if y!=x and bits[ix(x,y)]!=0) for x in V]
    nd=NEED+sum(1 for e in range(NP) if bits[e]==1)
    out=[]
    def rec(i,prev,cur,s):
        if i==N:
            if s>=nd: out.append(tuple(cur))
            return
        for v in range(0,min(prev,cap[i])+1):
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
    for K in ([] if NOK4 else itertools.combinations(V,4)):
        if not all(bits[ix(a,b)]==0 for a,b in itertools.combinations(K,2)): continue
        for v in V:
            if v in K: continue
            if all(bits[ix(v,k)]==1 for k in K):
                cl.append(('k4',(K,v),{x:5 for x in K+(v,)},[(k,v) for k in K]))
            nb=[k for k in K if bits[ix(v,k)]==0]
            if len(nb)==1:
                k0=nb[0]; rest=[k for k in K if k!=k0]
                for x,y,z in itertools.permutations(rest):
                    if y>z: continue
                    cl.append(('k4p',(k0,x,y,z,v),{x:5,z:5,v:5},[(y,v),(z,v)]))
    if RES and all(bits[e]==(1 if PAIRS[e] in ((0,1),(0,2),(1,2)) else 0) for e in range(NP)):
        cl.append(('res',(),{0:8,1:8,2:8,3:6,4:6},None))
    if LQ:
        for y in V:
            for x,z in itertools.combinations([w for w in V if w!=y],2):
                if bits[ix(x,y)]==0 and bits[ix(y,z)]==0: cl.append(('lq',(x,y,z),{x:3,z:3},None))
    return cl
def covers(cl,S):
    kind,args,b,ex=cl
    for x,lb in b.items():
        if min(n[x] for n in S)<lb: return None
    if ex is None: return ()
    rs=tuple(min(min(n[k]-2,n[v]-2) for n in S) for k,v in ex)
    return rs if sum(rs)>THR[kind] else None
def score(cl,n):
    kind,args,b,ex=cl
    if any(n[x]<lb for x,lb in b.items()): return False
    if ex is None: return True
    return sum(min(n[k]-2,n[v]-2) for k,v in ex)>THR[kind]
def nbuild(S,CL):
    if not S: return ('empty',)
    for cl in CL:
        r=covers(cl,S)
        if r is not None: return ('close',cl,r)
    best=max(CL,key=lambda cl:sum(score(cl,n) for n in S),default=None)
    if best is None or sum(score(best,n) for n in S)==0: return ('OPEN',S)
    kind,args,b,ex=best
    atoms=[(x,lb) for x,lb in b.items() if min(n[x] for n in S)<lb]
    if not atoms and ex is not None:
        for k,v in ex:
            for x in (k,v):
                vals=sorted(set(n[x] for n in S))
                if len(vals)>1: atoms.append((x,vals[1]))
    x,c=atoms[0]
    S1=[n for n in S if n[x]>=c]; S0=[n for n in S if n[x]<c]
    if not S1 or not S0: return ('OPEN',S)
    return ('nsplit',x,c,nbuild(S0,CL),nbuild(S1,CL))
ST=collections.Counter(); OPENS=[]
def solve(bits):
    S=feas(bits)
    if not S: ST['empty']+=1; return ('empty',)
    CL=closers(bits)
    for cl in CL:
        r=covers(cl,S)
        if r is not None: ST[cl[0]]+=1; return ('close',cl,r)
    unk=[e for e in range(NP) if bits[e] is None]
    if not unk:
        t=nbuild(S,CL); ST['nt']+=1
        def walk(t):
            if t[0]=='OPEN': OPENS.append((tuple(bits),t[1]))
            if t[0]=='nsplit': walk(t[3]); walk(t[4])
        walk(t); return t
    score_=collections.Counter()
    for c,ed in CYC:
        u=[e for e in ed if bits[e] is None]
        if len(u)==1: score_[u[0]]+=1
    e=max(unk,key=lambda x:(score_[x],-x))
    res=[]
    for v in (0,1):
        bits[e]=v; res.append(solve(bits)); bits[e]=None
    return ('split',e,res[0],res[1])
def leaves(t):
    if t[0]=='split': return leaves(t[2])+leaves(t[3])
    if t[0]=='nsplit': return leaves(t[3])+leaves(t[4])
    return 1
if __name__=='__main__':
    t=solve([None]*NP); print('NEED',NEED,'LQ',LQ,'leaves',leaves(t),dict(ST),'opens',len(OPENS))
    for b,S in OPENS: print(' F=',[PAIRS[e] for e in range(NP) if b[e]==1],S)
    pickle.dump(t,open(f'tree5_{NEED}_{LQ}_{RES}.pkl','wb'))
