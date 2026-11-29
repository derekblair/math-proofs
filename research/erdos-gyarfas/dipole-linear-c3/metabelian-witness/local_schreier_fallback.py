"""Scout: exact lattice branching for locally unwrapped nonregular metabelian covers."""
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
from pathlib import Path
import json,sys

W32=(1,0,1,0,1,2,0,1,2,1,0,1,0,2,1,0,2,0,1,2,1,0,2,1,0,1,0,2,0,1,2,0)
WAB=(0,1,0,1,0,1,2,0,1,0,2,0,1,2,1,2)
WPL=(0,1,0,1,2,0,1,2,1,0,1,0,2,1,0,2)
WMI=(0,1,0,1,0,1,2,0,1,2,1,0,2,0,1,2)
def fmt(x):return tuple(sorted((p,c) for p,c in x.items() if c))
def diff(a,b):
    q=Counter(dict(a));q.subtract(dict(b));return fmt(q)
def states(w,x=0,y=0):
    p=Counter();out=[(0,x,y,())]
    x0,y0=x,y
    for t,a in enumerate(w):
        q=1 if t%2==0 else -1
        if a==1:
            j=min(x,x+q)
            for z in range(min(0,y),max(0,y)):
                p[j,z]+=q*(-1 if y>0 else 1)
            x+=q
        elif a==2:y+=q
        out.append(((t+1)%2,x,y,fmt(p)))
    return out
def profile(w,x,y):
    st=states(w,x,y)
    if st[0][:3]!=st[-1][:3]:return None
    close=st[-1][3]
    wind=defaultdict(list)
    for side,a,b,f in st[:-1]:wind[side,a,b].append(f)
    U=set()
    for group in wind.values():
        for a,b in combinations(group,2):
            t=diff(a,b)
            if not t:return None
            if t[0][1]<0:t=tuple((p,-c) for p,c in t)
            U.add(t)
    # All same-side winding pairs, not just the equal ones.
    width=max(abs(a-c)+abs(b-d) for (u,a,b) in wind for (v,c,d) in wind if u==v)
    return (len(w),width,len(U),x,y,w,close,tuple(sorted(U)))
def choices(radius):
    seen=set()
    for w in (WAB,WPL,WMI,W32):
        for a in (w,w[::-1]):
            for n in range(len(w)):
                for P in permutations(range(3)):
                    s=tuple(P[t] for t in a[n:]+a[:n])
                    if s in seen:continue
                    seen.add(s)
                    for x,y in product(range(-radius,radius+1),repeat=2):
                        pr=profile(s,x,y)
                        if pr:yield pr
@lru_cache(maxsize=100000)
def HNF(rows):
    cs=sorted({c for r in rows for c,_ in r})
    if not cs:return ()
    M=hermite_normal_form(Matrix([[dict(r).get(c,0) for c in cs] for r in rows]).T)
    return tuple(tuple((c,int(M[k,i])) for k,c in enumerate(cs) if M[k,i]) for i in range(M.cols))
def reduce(H,q):
    z=Counter(dict(q))
    for r in reversed(H):
        p,c=r[-1]
        m=z.get(p,0)//c
        if m:
            for k,b in r:z[k]-=m*b
    return fmt(z)
def fallback(H,roots):
    @lru_cache(maxsize=200000)
    def step(z,l):
        side,x,y,f=z
        q=1-2*side
        if l==1:
            p=Counter(dict(f));row=min(x,x+q)
            for j in range(min(0,y),max(0,y)):p[row,j]+=q*(-1 if y>0 else 1)
            x+=q
            f=reduce(H,fmt(p))
        elif l==2:y+=q
        return 1-side,x,y,f
    def half(length,pos):
        origin=(0,*pos,());states=[origin];seen={origin};walk=[];ends=defaultdict(list)
        def dfs():
            for l in range(3):
                v=step(states[-1],l)
                if v in seen:continue
                if len(walk)+1==length//2:
                    for p,s in ends[v]:
                        if not any(z in seen for z in s):
                            return tuple(walk)+(l,)+p[::-1]
                    ends[v].append((tuple(walk)+(l,),tuple(states[1:])))
                else:
                    walk.append(l);states.append(v);seen.add(v)
                    w=dfs()
                    if w is not None:return w
                    seen.remove(v);states.pop();walk.pop()
        return dfs()
    for length in (4,8,16,32):
        for xy in roots:
            w=half(length,xy)
            if w is not None:
                print("fallback",length,xy,flush=True)
                pr=profile(w,*xy)
                assert pr is not None
                return pr
    return None

radius=int(sys.argv[1]) if len(sys.argv)>1 else 1
origins=sorted(product(range(-radius,radius+1),repeat=2),key=lambda q:abs(q[0])+abs(q[1]))
P=sorted(choices(radius))
print("candidates",len(P),flush=True)
wanted={}
max_seen=int(sys.argv[2]) if len(sys.argv)>2 else 2000
def check(H,depth=0):
    if H in wanted:return True
    i=len(wanted);wanted[H]=None
    if i>=max_seen:
        print("budget",depth,flush=True)
        return False
    for length,width,_,x,y,w,c,U in P:
        if c and reduce(H,c):continue
        if any(not reduce(H,f) for f in U):continue
        kids=[HNF(H+(reduce(H,f),)) for f in U]
        assert all(k!=H for k in kids)
        wanted[H]=(x,y,w,kids)
        return all(check(K,depth+1) for K in kids)
    candidate=fallback(H,origins)
    if candidate is not None:
        length,width,_,x,y,w,c,U=candidate
        assert not reduce(H,c) and not any(not reduce(H,f) for f in U)
        P.append(candidate);P.sort()
        kids=[HNF(H+(reduce(H,f),)) for f in U]
        wanted[H]=(x,y,w,kids)
        return all(check(K,depth+1) for K in kids)
    print("stalled",depth,"lattice",H,flush=True)
    return False
ok=check(())
print("result",ok,"nodes",len(wanted),flush=True)
if ok:
    ids={H:i for i,H in enumerate(wanted)}
    out=[]
    for x,y,w,kids in wanted.values():
        out.append([x,y,list(w),[ids[K] for K in kids]])
    print("max witness winding L1",max(profile(tuple(r[2]),r[0],r[1])[1] for r in out),flush=True)
    Path("local-schreier-cert.json").write_text(json.dumps(out,separators=(",",":"))+"\n")
