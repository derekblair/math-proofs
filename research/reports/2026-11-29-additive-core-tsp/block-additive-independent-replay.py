from itertools import combinations, permutations, product
from collections import Counter
from fractions import Fraction as F
from random import Random
from functools import cache
from math import inf

def cover_profiles(w,V,S,T,st,tt,a,b):
    nrows=a; ncols=b
    S,T=tuple(S),frozenset(T)
    M=set(S)&T
    zero=[0]*(a*b)
    for v in M:zero[st[v]*a+tt[v]]+=1
    S=tuple(x for x in S if x not in M);T=T-M
    W=frozenset(V)-set(S)-M
    if not S:return {tuple(zero):0} if not W else {}
    def seam(u,v,c):return (w[S[c]][v] if c<len(S) else inf) if u in T else w[u][v]
    @cache # tiny replay only; the main solver uses nonmemoized polynomial-space recursion
    def path(W,a,b,c):
        if len(W)==1:
            if a!=b or (a in T and c>=len(S)):return {}
            X=[0]*(nrows*ncols)
            if a in T:X[st[S[c]]*nrows+tt[a]]=1
            return {tuple(X):0}
        if a==b:return {}
        ans={};q=len(W)
        for more in combinations(sorted(W-{a,b}),q//2-1):
            L=frozenset([a,*more]);R=W-L;c2=c+len(L&T)
            for x in L:
              for y in R:
                s=seam(x,y,c2)
                if s==inf:continue
                for A,u in path(L,a,x,c).items():
                  for B,v in path(R,y,b,c2).items():
                    C=tuple(x+y for x,y in zip(A,B))
                    ans[C]=min(ans.get(C,inf),u+s+v)
        return ans
    ans={}
    for a in W:
      for b in T:
        for X,z in path(W,a,b,0).items():
            V=tuple(x+y for x,y in zip(X,zero))
            ans[V]=min(ans.get(V,inf),w[S[0]][a]+z)
    return ans

def cost_euler(Q,a,b,pro,ent,ex,mid):
    fixed=[]
    for j in range(b):
        for i in range(a):
            if mid[i,j] or pro[j*a+i]:fixed.append((a+j,i))
    left=[i for i in range(a) for _ in range(ent[i]+sum(mid[i,j] for j in range(b)))]
    right=[j for j in range(b) for _ in range(ex[j]+sum(mid[i,j] for i in range(a)))]
    assert len(left)==len(right)
    cnt=Counter(right);rightvals=sorted(cnt)
    ans=inf
    def go(z,E,w):
        nonlocal ans
        if z==len(left):
            active=set(x for uv in fixed+E for x in uv)
            if not active:return
            seen={min(active)}
            while True:
                next_=seen|{v for u,v in fixed+E if u in seen}|{u for u,v in fixed+E if v in seen}
                if next_==seen:break
                seen=next_
            if seen==active:ans=min(ans,w)
            return
        i=left[z]
        for j in rightvals:
            if cnt[j]:
                cnt[j]-=1;go(z+1,E+[(i,a+j)],w+Q[i][j]);cnt[j]+=1
    go(0,[],0)
    return ans

def tour(w):
    n=len(w)
    if n<=1:return 0
    return min(sum(w[u][v] for u,v in zip((0,)+x,x+(0,))) for x in permutations(range(1,n)))

def solve(w,U,B,ty,Q,a,b):
    n=len(w);p=len(U);m=len(B);ans=inf
    if not m:return tour(w) # tiny branch; proof uses balanced type flow
    if p<=m:
        X=set(U)
        wg=[[inf if i in X and j in X else w[i][j] for j in range(n)] for i in range(n)]
        ans=tour(wg)
    for d in range(1,min(m,p//2)+1):
      for s in range(min(m-d,p-2*d)+1):
       for C in combinations(U,s):
        rest=tuple(u for u in U if u not in C)
        for S in combinations(B,d):
         for T in combinations(B,d):
          ans_by_types={}
          for chosen in permutations(rest,2*d):
            ts=tuple(ty[x][1] for x in chosen[d:]);tt_=tuple(ty[x][0] for x in chosen[:d])
            k=(ts,tt_,tuple(sorted(Counter(ty[x] for x in chosen).items())))
            c=sum(w[T[i]][chosen[i]]+w[chosen[d+i]][S[i]] for i in range(d))
            ans_by_types[k]=min(ans_by_types.get(k,inf),c)
          for (ts,tt_,g),matching in ans_by_types.items():
            st=dict(zip(S,ts));tt=dict(zip(T,tt_))
            ent=Counter(tt_);exit=Counter(ts);mid=Counter(ty[u] for u in rest)
            mid.subtract(dict(g))
            for pth,v in cover_profiles(w,B+C,S,T,st,tt,a,b).items():
                z=v+matching+cost_euler(Q,a,b,pth,ent,exit,mid)
                ans=min(ans,z)
    return ans

rng=Random(791111);tests=0
for n in range(2,8):
 for p in range(1,n):
  m=n-p
  for a,b in [(1,1),(1,2),(2,1),(2,2),(2,3),(3,2),(3,3)]:
   for rep in range(7):
    Q=[[rng.randrange(-11,12) for _ in range(b)] for _ in range(a)]
    ty={u:(rng.randrange(a),rng.randrange(b)) for u in range(p)}
    w=[[0 if i==j else Q[ty[i][0]][ty[j][1]] if i<p and j<p else rng.randrange(-11,12) for j in range(n)] for i in range(n)]
    assert solve(w,tuple(range(p)),tuple(range(p,n)),ty,Q,a,b)==tour(w),(w,Q,ty)
    tests+=1
print(tests,'rectangular block-additive exact comparisons')

for cap,t,k in [(2,F(16,5),731),(3,F(7,2),745),(4,F(19,5),755),
                (8,F(19,4),781),(16,F(6),805)]:
    A=(2*t+cap)**2
    D=1+4/t**2
    assert A**(1000-k)*D**k < F(3999,1000)**1000
print("five exact sub-four threshold comparisons")
