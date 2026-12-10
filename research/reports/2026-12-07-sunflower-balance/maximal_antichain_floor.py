from itertools import product, permutations
from functools import lru_cache
from math import factorial
def parts(n, low=1):
    if n==0:yield ()
    for j in range(low,n+1):
        for rest in parts(n-j,j):yield (j,)+rest
def count(p):
    n=len(p)
    @lru_cache(None)
    def f(s):
        if s==(1<<n)-1:return 1
        return sum(f(s|1<<i) for i,q in enumerate(p) if not(s>>i&1) and not(q&~s))
    return f(0)
def run(k):
    best=(0,0,None); cases=0; tests=0
    for t in range(1,k+1):
      for sizes in parts(t):
        m=len(sizes); M=(1<<k)-1
        masks=[]; pos=0
        for s in sizes:masks.append(((1<<s)-1)<<pos);pos+=s
        for signs in product([0,1],repeat=m):
          if t==k and m==1:continue # neutral all-antichain handled separately
          optional=(m==2 and t==k and signs[0]!=signs[1])
          for force in range(2 if optional else 1):
            p=[0]*(k+m)
            for i,s in enumerate(signs):
              comps=M^masks[i]
              if s:p[k+i]|=comps
              else:
                for a in range(k):
                  if comps>>a&1:p[a]|=1<<(k+i)
            for i,s in enumerate(signs):
              for j,u in enumerate(signs):
                if not s and u and ((M^masks[i])&(M^masks[j]) or force):p[k+j]|=1<<(k+i)
            for i in range(k+m):
              for j in range(k+m):
                if p[j]>>i&1:p[j]|=p[i]
            assert all(not(p[i]>>i&1) for i in range(k+m))
            deg=[sum(i!=j and not(p[i]>>j&1) and not(p[j]>>i&1) for j in range(k+m)) for i in range(k+m)]
            assert max(deg)<=k
            N=count(p);cases+=1
            for perm in permutations(range(k)):
              q=p[:]
              for i in range(1,k):q[perm[i]]|=1<<perm[i-1]
              g=count(q);tests+=1
              assert g>0 and N*2*k<=g*factorial(k+2)
              if best[1]==0 or N*best[1]>g*best[0]:best=(N,g,(sizes,signs,force,perm))
    print(k,cases,tests,best, 'floor', 2*k, '/', factorial(k+2),flush=True)
for k in range(2,6):run(k)
