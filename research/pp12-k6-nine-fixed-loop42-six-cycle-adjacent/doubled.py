from itertools import combinations,permutations
import collections
V=tuple(range(6)); E=tuple(combinations(V,2)); I={e:i for i,e in enumerate(E)}
def pairings(V):
    if not V:
        yield ()
        return
    u,*R=V
    for i,v in enumerate(R):
        for M in pairings(R[:i]+R[i+1:]):yield ((u,v),)+M
matchings=tuple(pairings(V));X={m:i for i,m in enumerate(matchings)}
assert len(matchings)==15
def image(M,p):return tuple(sorted(tuple(sorted((p[u],p[v])))for u,v in M))
P=[tuple(X[image(M,p)]for M in matchings)for p in permutations(V)]
def covers():
    bins=[[i for i,M in enumerate(matchings)if e in M]for e in E]
    masks=[sum(1<<I[e]for e in M)for M in matchings]
    maybe=[2]*15; mult=[0]*15
    out=[]
    def rec(missing):
      if not missing:
        out.append(tuple(mult));return
      e=-1;opts=None
      for j in range(15):
        if not missing>>j&1:continue
        o=[i for i in bins[j]if masks[i]&missing==masks[i]]
        if opts is None or len(o)<len(opts):e=j;opts=o
      assert opts is not None
      # Complete this edge's residual degree once, choosing a nondecreasing list.
      from itertools import combinations_with_replacement
      for t in combinations_with_replacement(opts,maybe[e]):
        acc=collections.Counter(j for i in t for j in range(15)if masks[i]>>j&1)
        if any(maybe[j]<m for j,m in acc.items()):continue
        nxt=missing
        for j,m in acc.items():
          maybe[j]-=m
          if maybe[j]==0:nxt^=1<<j
        for i in t:mult[i]+=1
        rec(nxt)
        for i in t:mult[i]-=1
        for j,m in acc.items():maybe[j]+=m
    rec((1<<15)-1)
    assert len(out)==len(set(out))
    return out

def parts():
    A=set(covers())
    n=len(A);R=[]
    while A:
      x=min(A)
      lst=[tuple(sorted(p[i]for i in range(15)for j in range(x[i])))for p in P]
      SS={tuple(s.count(i)for i in range(15))for s in lst}
      assert SS<=A
      A-=SS; R.append((x,len(SS)))
    print('labeled quotient multisets',n,'classes',len(R))
    for i,(x,s)in enumerate(R):print(i,x,s,'doubled',x.count(2))
    return R
if __name__=='__main__':parts()
