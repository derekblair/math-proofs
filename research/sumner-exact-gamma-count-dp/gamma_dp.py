#!/usr/bin/env python3
"""Count exact two-directional minima, with grouped original leaf signs."""
from collections import Counter
from functools import lru_cache
def histogram(A, edges=None, leaves=None):
    edges={} if edges is None else edges
    leaves={} if leaves is None else leaves
    n=len(A)
    assert n>=3
    H=[u for u in range(n) if len(A[u])>1]
    root=H[0]
    heart=lambda u:[v for v in A[u] if len(A[v])>1]
    first=next(((u,v) for u in H for v in sorted(heart(u)) if u<v),None)
    @lru_cache(None)
    def dp(u,p,eParent):
      kids=[v for v in heart(u) if v!=p]
      k=len(A[u])-len(heart(u))
      out=Counter()
      for guessI in (0,1):
       for guessO in (0,1):
        profile=Counter()
        for inward in ((leaves[u],) if u in leaves else range(k+1)):
         assert 0<=inward<=k
         outward=k-inward
         profile[min(inward,2),min(outward,2),2*inward,2*outward,
                 -(1+guessI) if inward else 0,-(1+guessO) if outward else 0]+=1
        for v in kids:
          nprof=Counter()
          for e in (1,-1):
            pair=tuple(sorted((u,v))); sign=e if u<v else -e
            if pair==first and sign!=1:continue
            if edges.get(pair,sign)!=sign:continue
            for (vi,vo,Fv,Gv,fv,gv),t in dp(v,u,e).items():
              df=(1+vi) if e==1 else -(1+guessI)
              dg=-(1+guessO) if e==1 else 1+vo
              for (ii,oo,Fu,Gu,fu,gu),w in profile.items():
                nprof[min(2,ii+int(e==-1)),min(2,oo+int(e==1)),Fu+Fv,Gu+Gv,
                      min(fu,df+fv),min(gu,dg+gv)]+=t*w
          profile=nprof
        for (i,o,F,G,f,g),w in profile.items():
         if guessI!=int(i+int(eParent==1)>=2) or guessO!=int(o+int(eParent==-1)>=2):continue
         isDown=eParent==-1;isUp=eParent==1
         cF=int(isDown)+int(isDown and not i)-int(not isDown and i>0)
         cG=int(isUp)+int(isUp and not o)-int(not isUp and o>0)
         out[guessI,guessO,F+cF,G+cG,f,g]+=w
      return out
    h=Counter()
    for (_,_,F,G,f,g),w in dp(root,-1,0).items():h[F+f,G+g]+=w
    return h

def rejecting_masks(E,M):
    """Yield gamma rejection masks in the original edge-list convention."""
    n=len(E)+1
    A=[[] for _ in range(n)]
    for u,v in E:A[u].append(v);A[v].append(u)
    H=[u for u in range(n) if len(A[u])>1]
    He=sorted((u,v) for u in H for v in A[u] if u<v and len(A[v])>1)
    L={u:[v for v in A[u] if len(A[v])==1] for u in H}
    jobs=[(0,p,(-1,1)) for p in He[1:]]+[(1,u,range(len(L[u])+1)) for u in H if L[u]]
    ep={He[0]:1} if He else {}
    lp={}
    goal=M-(n+sum(map(len,L.values()))-1)
    def reject_count():
        return sum(c for (f,g),c in histogram(A,ep,lp).items() if min(f,g)>goal)
    def walk(i):
        if not reject_count():return
        if i==len(jobs):
            for u in H:
                for k,v in enumerate(L[u]):
                    lp_key=tuple(sorted((u,v)))
                    ep[lp_key]=1 if (v if k<lp.get(u,0) else u)==lp_key[0] else -1
            mask=sum((ep[tuple(sorted((u,v)))]==(1 if u<v else -1))<<j for j,(u,v) in enumerate(E))
            for u in H:
                for v in L[u]:del ep[tuple(sorted((u,v)))]
            yield mask
            return
        typ,k,vals=jobs[i]; D=(lp if typ else ep)
        for v in vals:
            D[k]=v
            yield from walk(i+1)
        del D[k]
    yield from walk(0)
