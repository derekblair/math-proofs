from itertools import combinations,permutations
from functools import cache
from fractions import Fraction as F
from random import Random
from math import inf

def cover(w,V,S,T):
    meet=set(S)&set(T)
    V=tuple(x for x in V if x not in meet)
    S=tuple(x for x in S if x not in meet)
    T=set(T)-meet
    if not S:return 0 if not V else inf
    W=frozenset(V)-set(S)
    def seam(u,v,c):return (w[S[c]][v] if c<len(S) else inf) if u in T else w[u][v]
    def path(W,a,b,c):
        q=len(W)
        if q==1:return 0 if a==b else inf
        if a==b:return inf
        ans=inf
        for more in combinations(sorted(W-{a,b}),q//2-1):
            L=frozenset([a,*more]);R=W-L;c2=c+len(L&T)
            for x in L:
              for y in R:
                v=path(L,a,x,c)+seam(x,y,c2)+path(R,y,b,c2)
                ans=min(ans,v)
        return ans
    return min((w[S[0]][a]+path(W,a,b,0) for a in W for b in T),default=inf)

def literal_cover(w,V,S,T):
    S=tuple(S);T=set(T);D=set(S)&T
    S=tuple(x for x in S if x not in D);T-=D
    Q=tuple(x for x in V if x not in D and x not in S)
    if not S:return 0 if not Q else inf
    a=inf
    for q in permutations(Q):
        if not q or q[-1] not in T:continue
        c=0;u=S[0];s=0
        for i,v in enumerate(q):
            s+=w[u][v]
            if v in T:
                c+=1
                if i+1==len(q):break
                if c==len(S):s=inf;break
                u=S[c]
            else:u=v
        if c==len(S):a=min(a,s)
    return a

def literal_tour(w):
    n=len(w)
    if n<=1:return 0
    return min(sum(w[u][v] for u,v in zip((0,)+x,x+(0,))) for x in permutations(range(1,n)))

def solve(w,B,U):
    n=len(w);m=len(B);p=len(U)
    if not m:return 0
    ans=inf
    if p<=m:
      # d=0 case: every additive-core vertex singleton. Restrict adjacency within U;
      # tiny replay computes this branch literally instead of switch to Gurevich–Shelah.
      V=set(U); z=[[inf if i in V and j in V else w[i][j] for j in range(n)] for i in range(n)]
      ans=literal_tour(z)
    for d in range(1,min(m,p//2)+1):
      for s in range(min(m-d,p-2*d)+1):
       for C in combinations(U,s):
        avail=tuple(x for x in U if x not in C)
        for S in combinations(B,d):
         for T in combinations(B,d):
          # Exact enumerator for testing the matching objective; production uses min-cost matching.
          ends=min(sum(w[T[i]][u[i]]+w[u[i+d]][S[i]] for i in range(d)) for u in permutations(avail,2*d))
          ans=min(ans,ends+cover(w,B+C,S,T))
    return ans

g=Random(913)
tests=0;ct=0
for n in range(2,8):
 for p in range(n+1):
  U=tuple(range(p));B=tuple(range(p,n))
  for rep in range(11):
    w=[[0 if i==j or (i<p and j<p) else g.randrange(-20,21) for j in range(n)] for i in range(n)]
    assert solve(w,B,U)==literal_tour(w),(w,B,U)
    tests+=1
for n in range(1,9):
 for rep in range(80):
    d=g.randrange(1,n+1);V=tuple(range(n));S=tuple(sorted(g.sample(V,d)));T=tuple(sorted(g.sample(V,d)))
    w=[[0 if i==j else g.randrange(-20,21) for j in range(n)] for i in range(n)]
    assert cover(w,V,S,T)==literal_cover(w,V,S,T)
    ct+=1
A,B=F(169,4),F(185,121)
assert A**289*B**711 < F(399,100)**1000
assert A**2897*B**7103 < 4**10000
print(tests,ct,'exact tour and path-cover comparisons; exact bounds 3.99 and sub-4 verified')
