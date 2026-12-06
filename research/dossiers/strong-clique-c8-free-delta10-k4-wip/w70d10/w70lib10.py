"""[Δ=10 port: base 4, n_P>=5] W70 tree search core (native, Neon review pending): weak abstraction n_P>=6, X deficits <= |F[P]|-1-|F[X]|, sorted.
Bit convention: 1 = G-edge, 0 = F (non-edge)."""
import itertools, sys, collections, functools
V=list(range(7)); PAIRS=list(itertools.combinations(V,2)); IDX={e:i for i,e in enumerate(PAIRS)}
CYC=[]
for L in range(4,8):
    for S in itertools.combinations(V,L):
        for q in itertools.permutations(S[1:]):
            if q[0]<q[-1]:
                c=(S[0],)+q; CYC.append((c,tuple(IDX[(min(c[i],c[(i+1)%L]),max(c[i],c[(i+1)%L]))] for i in range(L))))
def defvecs(nX,B):
    out=[]
    def rec(i,prev,rem,cur):
        if i==nX: out.append(tuple(cur)); return
        for v in range(prev,min(BASE,rem)+1): rec(i+1,v,rem-v,cur+[v])
    rec(0,0,max(B,0),[]); return out
def realizable(c,ed,bits,n):
    L=len(c); fe=[(c[i],c[(i+1)%L]) for i,e in enumerate(ed) if bits[e]==0]
    if L+len(fe)!=8: return False
    r=sorted(max(0,min(n[a],n[b])-2) for a,b in fe)
    return all(r[i]>=i+1 for i in range(len(r)))
def strict_ok(p,bits):
    # strict average on P={0..p-1}: needs 2*FPmin > (7-p)(p-1), p>=3
    return False
    FPmin=sum(1 for (a,b) in PAIRS if a<p and b<p and bits[IDX[(a,b)]]==0)
    return 2*FPmin>(7-p)*(p-1)
class T:
    def __init__(s,p): s.p=p; s.stats=collections.Counter()
    def nvec(s,dv):
        n=[BASE+1]*7
        for k,d in enumerate(dv): n[s.p+k]=BASE-d
        return n
    def solve(s,bits):
        p=s.p
        if strict_ok(p,bits): s.stats['strict']+=1; return ('strict',)
        FPmax=sum(1 for (a,b) in PAIRS if a<p and b<p and bits[IDX[(a,b)]]!=1)
        FXmin=sum(1 for (a,b) in PAIRS if a>=p and b>=p and bits[IDX[(a,b)]]==0)
        B=FPmax-1-FXmin
        if B<0: s.stats['infeas']+=1; return ('infeas',)
        DV=defvecs(7-p,B); NV=[s.nvec(dv) for dv in DV]
        known=[(c,ed) for c,ed in CYC if all(bits[e] is not None for e in ed)]
        good=[(c,ed) for c,ed in known if len(c)+sum(1 for e in ed if bits[e]==0)==8]
        for c,ed in good:
            if all(realizable(c,ed,bits,n) for n in NV): s.stats['cyc']+=1; return ('cyc',c)
        unk=[e for e in range(21) if bits[e] is None]
        if not unk:
            # n-split cover
            rem=list(range(len(NV))); chosen=[]
            while rem:
                best=max(good,key=lambda ce:sum(realizable(ce[0],ce[1],bits,NV[i]) for i in rem),default=None)
                cov=[i for i in rem if best and realizable(best[0],best[1],bits,NV[i])]
                if not cov: s.stats['FAIL']+=1; return ('FAIL',)
                chosen.append(best[0]); rem=[i for i in rem if i not in cov]
            s.stats['nsplit']+=1; s.stats['nsplit_parts']+=len(chosen); return ('nsplit',chosen)
        # choose bit: the one appearing in most cycles that are "one bit from known"
        score=collections.Counter()
        for c,ed in CYC:
            u=[e for e in ed if bits[e] is None]
            if len(u)==1: score[u[0]]+=1
        inner=[x for x in unk if (PAIRS[x][0]<p)==(PAIRS[x][1]<p)]
        if MODE=='inner' and inner: e=max(inner,key=lambda x:(score[x],-x))
        else: e=max(unk,key=lambda x:(score[x], -x))
        res=[]
        for v in (1,0):
            bits[e]=v; res.append(s.solve(bits)); bits[e]=None
        return ('split',e,res[0],res[1])
def leaves(t):
    if t[0]=='split': return leaves(t[2])+leaves(t[3])
    return 1
MODE='inner'
BASE=4
def leafinfo(c,bits,p):
    L=len(c); ed=[IDX[(min(c[i],c[(i+1)%L]),max(c[i],c[(i+1)%L]))] for i in range(L)]
    fpos=[i for i in range(L) if bits[ed[i]]==0]
    FPmax=sum(1 for (a,b) in PAIRS if a<p and b<p and bits[IDX[(a,b)]]!=1)
    FXmin=sum(1 for (a,b) in PAIRS if a>=p and b>=p and bits[IDX[(a,b)]]==0)
    tr=T(p); NV=[tr.nvec(dv) for dv in defvecs(7-p,FPmax-1-FXmin)]
    for o in itertools.permutations(fpos):
        if all(all(min(n[c[o[t]]],n[c[(o[t]+1)%L]])-2>=t+1 for t in range(len(o))) for n in NV):
            # normalize: rotate so o[0] at position 0
            r=o[0]; c2=c[r:]+c[:r]; o2=tuple((x-r)%L for x in o)
            return c2,o2
    raise Exception('noord')
