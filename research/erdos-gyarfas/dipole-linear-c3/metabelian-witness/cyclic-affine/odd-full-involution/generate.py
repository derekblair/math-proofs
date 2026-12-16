"""Generate exact collision certificates for cyclic strips. D=0 allows any T."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,permutations
from pathlib import Path

D = 1

def exp(v): return v if D == 0 else v % D
def shifts(): return range(-2, 3) if D == 0 else range(D)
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
@lru_cache(maxsize=100000)
def sat2(rows):
    H=hnf(rows)
    while True:
        keys=sorted({i for r in H for i,c in r})
        ids={k:j for j,k in enumerate(keys)}
        seen={}
        changed=False
        for j,row in enumerate(H):
            x=sum((1<<ids[k]) for k,c in row if c%2)
            mask=1<<j
            while x:
                p=x.bit_length()-1
                if p not in seen:
                    seen[p]=x,mask
                    break
                y,another=seen[p];x^=y;mask^=another
            if not x:
                v=Counter()
                for i,t in enumerate(H):
                    if mask>>i&1:
                        v.update(dict(t))
                assert all(c%2==0 for c in v.values())
                q=fmt({k:c//2 for k,c in v.items()})
                HH=hnf(H+(q,))
                assert HH!=H
                H=HH
                changed=True
                break
        if not changed:
            return H
def reduce(H,f):
    C=Counter(dict(f))
    for row in reversed(H):
        p,c=row[-1];s=C.get(p,0)//c
        if s:
            for i,t in row:C[i]-=s*t
    return fmt(C)
def step(s,l,k):
    u,e,f=s;d=1-2*u
    if l==0:return 1-u,e,f
    if l==1:return 1-u,e+d,f
    C=Counter({(a,exp(b+d)):c for (a,b),c in f})
    C[e if d==1 else e-k,0 if d==1 else exp(-1)]+=d
    return 1-u,e+k*d,fmt(C)

W32=(1,0,1,0,1,2,0,1,2,1,0,1,0,2,1,0,2,0,1,2,1,0,2,1,0,1,0,2,0,1,2,0)
WAB=(0,1,0,1,0,1,2,0,1,0,2,0,1,2,1,2)
WPL=(0,1,0,1,2,0,1,2,1,0,1,0,2,1,0,2)
WMI=(0,1,0,1,0,1,2,0,1,2,1,0,2,0,1,2)
def prof(word,k,origin=0):
    st=[(0,origin,())]
    for a in word:st.append(step(st[-1],a,k))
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
def verify_all(k,budget):
    P=sorted(seeds(k));seen={}
    origins=(0,-1,1,-2,2,-3,3)
    def descend(H,depth=0):
        if H in seen:return True
        if len(seen)>=budget:
            print('budget',k,len(seen),depth,flush=True);return False
        seen[H]=None
        if len(seen)%200==0:print('nodes',len(seen),depth,flush=True)
        if k==0:
            aug=[]
            for row in H:
                F=Counter()
                for (e,j),a in row:F[e,0]+=a
                aug.append(fmt(F))
            HA=hnf(tuple(aug))
            for origin in origins:
                if not reduce(HA,(((origin,0),1),)):
                    seen[H]=("augmentation-parallel",origin),[]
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
            residue=reduce(H,r)
            assert residue
            if D!=0:r=residue
            translations=tuple(tuple(((e,exp(t+z)),c) for (e,t),c in r) for z in shifts())
            new=sat2(H+translations)
            assert new!=H
            ds.append(new)
        seen[H]=p,ds
        return all(descend(z,depth+1) for z in ds)
    if not descend(()):
        raise RuntimeError('incomplete search; no certificate written')
    ids={H:i for i,H in enumerate(seen)}
    d=[list(p) if isinstance(p[0],str) else [p[3],list(p[4]),[ids[K] for K in ds]] for p,ds in seen.values()]
    Path(f'other-odd-period-{D}-{k}.json').write_text(json.dumps(d,separators=(',',':'))+'\n')
    print('certified',k,len(d),max(p[1] for p,_ in seen.values() if not isinstance(p[0],str)),flush=True)
if __name__=='__main__':
    D,k=map(int,sys.argv[1:3])
    assert D>=0
    verify_all(k,int(sys.argv[3]) if len(sys.argv)>3 else 20000)
