from itertools import combinations,permutations,product
from collections import Counter
from random import Random
from math import inf
from fractions import Fraction as Q

def trees(active):
    if len(active)<=1:
        yield ();return
    for E in combinations(combinations(active,2),len(active)-1):
        S={active[0]}
        for _ in range(len(active)):
            S|={x for u,v in E for x,y in ((u,v),(v,u)) if y in S}
        if len(S)==len(active):yield E

def witnesses(active,M,E,T):
    for tree in trees(active):
        families=[]
        for i,j in tree:
            L=[]
            for i,j in ((i,j),(j,i)):
                L += [('M',i,j,u) for u in M]
                L += [('P',i,j,e,y,u) for e in E for y in T for u in M]
            families.append(L)
        for pins in product(*families):
            src={};sink={};pair={};rev={};middle={};last={};ok=True
            for tag,i,j,u,*tail in pins:
                if tag=='M':
                    if u in last:ok=False;break
                    middle[u]=i;last[u]=j
                else:
                    y,z=tail
                    if u in src or y in sink or z in last:ok=False;break
                    src[u]=i;sink[y]=z;pair[u]=y;rev[y]=u;last[z]=j
            if ok:yield src,sink,pair,rev,middle,last

def path_cover(w,B,C,E,T,pin,pinr):
    E=tuple(E);T=frozenset(T);C=frozenset(C);B=frozenset(B)
    def first(e,y):return w[e][y] if y in B else inf
    def cross(x,y,h):
        if x in C and y in C:return inf
        if x in T:return first(E[h],y) if h<len(E) else inf
        return w[x][y]
    def go(W,a,b,h):
        q=len(W)
        if q==1:
            if a!=b:return inf
            if a in T:
                if h>=len(E): return inf
                e=E[h]
                if pin.get(e,a)!=a or pinr.get(a,e)!=e:return inf
            return 0
        if a==b:return inf
        ans=inf
        for f in combinations(sorted(W-{a,b}),q//2-1):
            L=frozenset([a,*f]);R=W-L;g=h+len(L&T)
            for x in L:
              for y in R:
                u=cross(x,y,g)
                if u==inf:continue
                ans=min(ans,go(L,a,x,h)+u+go(R,y,b,g))
        return ans
    W=B|C
    return min(first(E[0],x)+go(W,x,y,0) for x in B for y in T)

def match(w,F,K,M,E,T,active,pr,pt,mids,last):
    # Exact polynomial min-cost circulation using unit lower bounds and
    # shifted nonnegative priced arcs, then SSAP on the transformed network.
    M=set(M); E=set(E); T=set(T); source_own={u:y for y,u in pt.items()}
    D=[]; b=[]
    def node():D.append([]);b.append(0);return len(D)-1
    def edge(u,v,l,h,c):
        x=[v,len(D[v]),h-l,c];D[u].append(x)
        D[v].append([u,len(D[u])-1,0,-c])
        b[u]-=l;b[v]+=l
    # shifts apply to exactly |M|+|E| incoming choices and |M| F choices
    vals=[K[i][u] for i in active for u in M|E]+[F[u][j] for u in M for j in active]+[w[y][u] for y in T for u in M]
    shift=max(0,-min(vals,default=0))
    ports={i:node() for i in active};re=node();entry={y:node() for y in T}
    for v in entry.values():edge(re,v,1,1,0)
    for u in E:
        v=node();edge(v,re,1,1,0)
        for i in active:
            if pr.get(u,i)==i:edge(ports[i],v,0,1,K[i][u]+shift)
    for u in M:
        x=node();y=node();edge(x,y,1,1,0)
        if u not in source_own:
            for i in active:
                if mids.get(u,i)==i:edge(ports[i],x,0,1,K[i][u]+shift)
        if u not in mids:
            for z in T:
                if source_own.get(u,z)==z and pt.get(z,u)==u:
                    edge(entry[z],x,0,1,w[z][u]+shift)
        for j in active:
            if last.get(u,j)==j:edge(y,ports[j],0,1,F[u][j]+shift)
    st=node();en=node();k=0
    for v,h in enumerate(b[:st]):
        if h>0:edge(st,v,0,h,0);k+=h
        if h<0:edge(v,en,0,-h,0)
    total=0
    for _ in range(k):
        dist=[inf]*len(D);pred=[None]*len(D);dist[st]=0
        for _ in range(len(D)-1):
            change=False
            for v,l in enumerate(D):
                if dist[v]==inf:continue
                for j,(u,_,cap,c) in enumerate(l):
                    if cap and dist[v]+c<dist[u]:
                        change=True;dist[u]=dist[v]+c;pred[u]=v,j
            if not change:break
        if pred[en] is None:return inf
        v=en;steps=0
        while v!=st:
            u,j=pred[v];p=D[u][j];p[2]-=1;D[v][p[1]][2]+=1;v=u;steps+=1
            assert steps<=len(D)
        total+=dist[en]
    return total-shift*(2*len(M)+len(E))

def literal(w):
    n=len(w)
    if n<=1:return 0
    return min(sum(w[i][j] for i,j in zip((0,)+x,x+(0,))) for x in permutations(range(1,n)))

def solve(w,U,B,F,K,a):
    n=len(w);m=len(B);p=len(U)
    if n<=1:return 0
    U=set(U);ans=inf
    if p<=m:
      ans=literal([[inf if i in U and j in U else w[i][j] for j in range(n)] for i in range(n)])
    active_sets=[S for k in range(1,a+1) for S in combinations(range(a),k)]
    if not m:
      for active in active_sets:
        for pr,pt,pin,pinr,mids,last in witnesses(active,U,(),()):
          ans=min(ans,match(w,F,K,U,(),(),active,pr,pt,mids,last))
      return ans
    for d in range(1,min(m,p//2)+1):
      for s in range(min(m-d,p-2*d)+1):
       for C in combinations(sorted(U),s):
        rem=sorted(U-set(C))
        for E in combinations(rem,d):
          M=set(rem)-set(E)
          for T in combinations(B,d):
            for active in active_sets:
              for pr,pt,pin,pinr,mids,last in witnesses(active,M,E,T):
                z=match(w,F,K,M,E,T,active,pr,pt,mids,last)
                if z==inf:continue
                val=path_cover(w,B,C,E,T,pin,pinr)
                ans=min(ans,val+z)
    return ans

def trial(n,p,a,reps,rng):
    for _ in range(reps):
        F=[[rng.randrange(-30,31) for _ in range(a)] for u in range(p)]
        K=[[rng.randrange(-30,31) for _ in range(p)] for i in range(a)]
        w=[[0 if i==j else min(F[i][t]+K[t][j] for t in range(a)) if i<p and j<p else rng.randrange(-30,31) for j in range(n)] for i in range(n)]
        ans=solve(w,range(p),tuple(range(p,n)),F,K,a)
        assert ans==literal(w),(ans,w,F,K,p,a)
    return reps
rng=Random(951)
count=sum(trial(n,p,a,4,rng) for n in range(2,8) for p in range(n+1) for a in [1,2,3])
print(count,'exact signed min-plus-factor hybrid tests')
F=[[0,5],[0,5]];K=[[0,0],[5,5]];w=[[0,0],[0,0]]
assert match(w,F,K,{0,1},(),(),(1,),{},{},{},{})==20
assert solve(w,range(2),(),F,K,2)==literal(w)==0
print('targeted nonminimizing-factor branch overpays; min remains exact')
