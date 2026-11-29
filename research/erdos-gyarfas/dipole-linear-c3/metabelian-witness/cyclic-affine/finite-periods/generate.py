"""Generate exact certificates for the order-three and order-four strips."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,permutations
from pathlib import Path
from sympy.polys.domains import ZZ
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import hermite_normal_form
import json
import sys

def fmt(d):return tuple(sorted((p,c) for p,c in d.items() if c))
def diff(a,b):
    C=Counter(dict(a));C.subtract(dict(b));return fmt(C)
@lru_cache(maxsize=100000)
def hnf(rows):
    v=sorted({k for r in rows for k,c in r})
    if not v:return ()
    idx={p:j for j,p in enumerate(v)}
    A=[[0]*len(v) for _ in rows]
    for i,r in enumerate(rows):
        for p,c in r:A[i][idx[p]]=c
    H=hermite_normal_form(DomainMatrix(A,(len(rows),len(v)),ZZ).transpose())
    return tuple(tuple((p,c) for p,c in zip(v,col) if c) for col in H.transpose().to_list())
def reduce(H,f):
    C=Counter(dict(f))
    for row in reversed(H):
        p,c=row[-1];s=C.get(p,0)//c
        if s:
            for i,t in row:C[i]-=s*t
    return fmt(C)
def xp(j):return j%D if D else j

def step(s,l,k):
    u,e,f=s;d=1-2*u
    if l==0:return 1-u,e,f
    if l==1:return 1-u,e+d,f
    C=Counter({(a,xp(b+d)):c for (a,b),c in f})
    C[e if d==1 else e-k,0 if d==1 else xp(-1)]+=d
    return 1-u,e+k*d,fmt(C)

W32=(1,0,1,0,1,2,0,1,2,1,0,1,0,2,1,0,2,0,1,2,1,0,2,1,0,1,0,2,0,1,2,0)
WAB=(0,1,0,1,0,1,2,0,1,0,2,0,1,2,1,2)
WPL=(0,1,0,1,2,0,1,2,1,0,1,0,2,1,0,2)
WMI=(0,1,0,1,0,1,2,0,1,2,1,0,2,0,1,2)
from math import gcd
MAX_LEVEL=2
D=0

def prof(word,k,origin=0):
    st=[(0,origin,())]
    for a in word:
        st.append(step(st[-1],a,k))
        if not 0<=st[-1][1]<=MAX_LEVEL:return None
    if st[0][:2]!=st[-1][:2]:return None
    U=set()
    span=0
    for (u,x,a),(v,y,b) in combinations(st[:-1],2):
        if u!=v:continue
        span=max(span,abs(x-y))
        if x!=y:continue
        d=diff(a,b)
        if not d:return None
        if d[0][1]<0:d=tuple((p,-c) for p,c in d)
        U.add(d)
    return (len(word),span,len(U),origin,word,st[-1][-1],tuple(sorted(U)))
def seeds(k):
    seen=set()
    for w in (W32,WAB,WPL,WMI):
        for p in permutations(range(3)):
            for rot in range(len(w)):
                word=tuple(p[x] for x in w[rot:]+w[:rot])
                if word in seen:continue
                seen.add(word)
                F=prof(word,k)
                if F:yield F
def mitm(k,H,L,origin):
    start=(0,origin,());S=[start];seen={start};w=[];ends=defaultdict(list)
    @lru_cache(maxsize=400000)
    def key(s):return s[:2]+(reduce(H,s[2]),)
    def rec():
        for x in range(3):
            t=step(S[-1],x,k)
            if not 0<=t[1]<=MAX_LEVEL: continue
            d=key(t)
            if d in seen:continue
            if len(w)+1==L//2:
                for a,b in ends[d]:
                    if not any(x in seen for x in b):
                        p=prof(tuple(w)+(x,)+a[::-1],k,origin)
                        if p is not None and not reduce(H,p[-2]) and all(reduce(H,e) for e in p[-1]):return p
                ends[d].append((tuple(w)+(x,),tuple(key(r) for r in S[1:])))
            else:
                S.append(t);w.append(x);seen.add(d)
                p=rec()
                if p:return p
                seen.remove(d);S.pop();w.pop()
    return rec()
def orbit_terminal(H, origins):
    A=[]
    for row in H:
        C=Counter()
        for (e,j),c in row:C[e,0]+=c
        A.append(fmt(C))
    HA=hnf(tuple(A))
    R={}
    for e in origins:
        q=reduce(HA,(((e,0),1),))
        if not q:return ('augmentation-parallel',e)
        # Projection to T=1 is a necessary (not sufficient) test.
        if not reduce(HA,(((e,0),16),)):
            R[e]=q
    if not R:return None
    for m in (2,4,8,16):
        cand=[e for e,q in R.items() if not reduce(HA,(((e,0),m),))]
        if not cand:continue
        Q=gcd(D,m) if D else m
        L=set()
        for z in range(Q):
            for row in H:
                C=Counter()
                for (e,j),c in row:C[e,(j+z)%Q]+=c
                v=fmt(C)
                if v:L.add(v)
        HM=hnf(tuple(sorted(L)))
        for e in cand:
            if not reduce(HM,tuple(((e,j),m//Q) for j in range(Q))):
                return ('orbit',e,m)
    return None

def universal_seed_words():
    """Path-pair enumeration in the unrestricted formal two-lamp window."""
    global D
    previous=D
    D=0
    try:
        words=set()
        for origin in range(MAX_LEVEL+1):
            start=(0,origin,())
            path=[start]; colors=[]; used={start}; ends=defaultdict(list)
            def half():
                if len(colors)==16:
                    ends[path[-1]].append((tuple(colors),frozenset(path[1:-1])))
                    return
                for edge in range(3):
                    nxt=step(path[-1],edge,0)
                    if not 0<=nxt[1]<=MAX_LEVEL or nxt in used:
                        continue
                    path.append(nxt); colors.append(edge); used.add(nxt)
                    half()
                    path.pop(); colors.pop(); used.remove(nxt)
            half()
            for ways in ends.values():
                for (p,X),(q,Y) in combinations(ways,2):
                    if not X & Y:
                        words.add((origin,p+q[::-1]))
        return words
    finally:
        D=previous

def verify_all(k,budget):
    origins=tuple(range(MAX_LEVEL+1))
    Ps=set()
    for e,w in universal_seed_words():
        q=prof(w,k,e)
        if q:Ps.add(q)
    for p in seeds(k):
        for e in origins:
            q=prof(p[4],k,e)
            if q:Ps.add(q)
    P=sorted(Ps); seen={}
    COMM = [fmt({(e,0):1,(e,1):-1,(e+1,0):-1,(e+1,1):1}) for e in (0,1)]
    print("seed profiles",len(P),flush=True)
    def descend(H,depth=0):
        if H in seen:return True
        if len(seen)>=budget:
            print('budget',k,len(seen),depth,flush=True);return False
        seen[H]=None
        if len(seen)%100==0:print('nodes',len(seen),depth,flush=True)
        if k==0:
            if all(not reduce(H,z) for z in COMM):
                seen[H]=('commuting',0),[]
                return True
            t=orbit_terminal(H,tuple(dict.fromkeys(origins + tuple(sorted({e for row in H for (e,_),_ in row})))))
            if t:
                if t[0]=='orbit':print('orbit terminal',len(seen),t,flush=True)
                seen[H]=t,[]
                return True
        for origin in origins:
            s0=(0,origin,())
            for j,l in combinations(range(3),2):
                a,b=step(s0,j,k),step(s0,l,k)
                if a[:2]==b[:2] and not reduce(H,diff(a[2],b[2])):
                    seen[H]=("parallel",origin,j,l),[]
                    return True
        p=next((p for p in P if not reduce(H,p[-2]) and all(reduce(H,d) for d in p[-1])),None)
        if p is None:
            for L in (4,8,16,32):
                for origin in origins:
                    p=mitm(k,H,L,origin)
                    if p:break
                if p:break
            if p is None:
                print('stalled',k,depth,len(seen),H,flush=True);return False
            P.append(p);P.sort()
            print('fallback',k,depth,len(seen),p[:3],flush=True)
        ds=[]
        for r in p[-1]:
            assert reduce(H,r)
            translations=tuple(tuple(((e,xp(t+z)),c) for (e,t),c in r) for z in (range(D) if D else range(-2,3)))
            new=hnf(H+translations)
            assert new!=H
            ds.append(new)
        seen[H]=p,ds
        return all(descend(z,depth+1) for z in ds)
    complete=descend(())
    ids={H:i for i,H in enumerate(seen)}
    for entry in seen.values():
        if entry is None:continue
        p,ds=entry
        for K in ds:
            if K not in ids:ids[K]=len(ids)
    d=[]
    for H in ids:
        entry=seen.get(H)
        if entry is None:
            d.append(['frontier'])
            continue
        p,ds=entry
        d.append(list(p) if isinstance(p[0],str) else [p[3],list(p[4]),[ids[K] for K in ds]])
    Path(f'affine-strip-width2-{D}-{"full" if complete else "partial"}-{k}.json').write_text(json.dumps(d,separators=(',',':'))+'\n')
    if not complete:
        raise RuntimeError('partial certificate only')
    print('certified',k,len(d),max(p[1] for p,_ in seen.values() if not isinstance(p[0],str)),flush=True)
if __name__=='__main__':
    D=int(sys.argv[1])
    assert D in (3,4)
    verify_all(0,int(sys.argv[2]) if len(sys.argv)>2 else 45000)
