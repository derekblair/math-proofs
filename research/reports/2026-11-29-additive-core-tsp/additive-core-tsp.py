"""Deterministic exact directed TSP with a supplied additive core.

See additive-core-tsp.md. Only the literal reference checks store tour lists.
The algorithm uses an integer rectangular Hungarian assignment and a
nonmemoized, polynomial-space fixed-endpoint path-cover recursion.
"""
from fractions import Fraction as F
from itertools import combinations, permutations
from random import Random

def add(*x):
    return None if any(a is None for a in x) else sum(x)

def best(old,new):
    return new if old is None or (new is not None and new<old) else old

def assignment(w):
    # Shortest-augmenting-path Hungarian algorithm for a rectangular matrix.
    if not w:return 0
    r,c=len(w),len(w[0])
    assert 0<r<=c and all(len(row)==c for row in w)
    u=[0]*(r+1);v=[0]*(c+1)
    p=[0]*(c+1);way=[0]*(c+1)
    for i in range(1,r+1):
        p[0]=i
        j0=0
        minv=[None]*(c+1)
        used=[False]*(c+1)
        while True:
            used[j0]=True
            delta=None;j1=0
            i0=p[j0]
            for j in range(1,c+1):
                if used[j]:continue
                cur=w[i0-1][j-1]-u[i0]-v[j]
                if minv[j] is None or cur<minv[j]:
                    minv[j]=cur;way[j]=j0
                if delta is None or minv[j]<delta:delta=minv[j];j1=j
            assert delta is not None
            for j in range(c+1):
                if used[j]:u[p[j]]+=delta;v[j]-=delta
                elif minv[j] is not None:minv[j]-=delta
            j0=j1
            if p[j0]==0:break
        while j0:
            j1=way[j0];p[j0]=p[j1];j0=j1
    return sum(w[i-1][j-1] for j,i in enumerate(p) if j>0 and i>0)

def path_cover(w, X, src, sink):
    # Overlapping endpoints are isolated one-vertex paths.
    src,sink=set(src),set(sink)
    both=src&sink
    src=tuple(sorted(src-both));sink=sink-both
    Q=tuple(sorted(set(X)-both-set(src)))
    if not Q:return 0 if not src else None
    if not src:return None

    def seam(x,y,qseen):
        if x not in sink:return w[x][y]
        return w[src[qseen]][y] if qseen<len(src) else None

    def G(A,qseen,first,last):
        if len(A)==1:return 0 if first==last==A[0] else None
        if first==last:return None
        h=len(A)//2
        answer=None
        mid=tuple(x for x in A if x!=first and x!=last)
        for a in combinations(mid,h-1):
            L=(first,*a)
            R=tuple(x for x in A if x not in L)
            qb=qseen+sum(x in sink for x in L)
            for x in L:
                if len(L)>1 and x==first:continue
                a_cost=G(L,qseen,first,x)
                if a_cost is None:continue
                for y in R:
                    if len(R)>1 and y==last:continue
                    s_cost=seam(x,y,qb)
                    if s_cost is not None:
                        answer=best(answer,add(a_cost,s_cost,G(R,qb,y,last)))
        return answer
    ans=None
    for a in Q:
        for b in sink:
            ans=best(ans,add(w[src[0]][a],G(Q,0,a,b)))
    return ans

def solve(w,core,row=None,col=None):
    n=len(w)
    if n<=1:return 0
    U=tuple(sorted(core))
    V=tuple(x for x in range(n) if x not in U)
    if len(U)<=len(V):raise ValueError("this implementation requires a majority additive core")
    row=[0]*n if row is None else row
    col=[0]*n if col is None else col
    c=[[None if a==b else w[a][b]-row[a]-col[b] for b in range(n)] for a in range(n)]
    if any(c[a][b]!=0 for a in U for b in U if a!=b):
        raise ValueError("the supplied decomposition is not additive")
    shift=sum(row)+sum(col)
    if not V:return shift
    p,m=len(U),len(V)
    answer=None
    for d in range(1,m+1):
        for s in range(min(m-d,p-2*d)+1):
            for single in combinations(U,s):
                rem=tuple(x for x in U if x not in single)
                X=(*V,*single)
                cw=[row.copy() for row in c]
                for a in single:
                    for b in single:cw[a][b]=None
                for src in combinations(V,d):
                    for sink in combinations(V,d):
                        cover=path_cover(cw,X,src,sink)
                        if cover is None:continue
                        W=([[c[b][a] for a in rem] for b in sink]+
                           [[c[a][b] for a in rem] for b in src])
                        answer=best(answer,cover+assignment(W))
    assert answer is not None
    return answer+shift

def direct_tour(w):
    n=len(w)
    return min(sum(w[a][b] for a,b in zip((0,*p),(*p,0)))
               for p in permutations(range(1,n)))

def main():
    rng=Random(0x9a47)
    tested=match=0
    for n in range(2,10):
        for m in range((n-1)//2+1):
            p=n-m
            for trial in range(8):
                U=tuple(sorted(rng.sample(range(n),p)))
                big=2**(rng.randrange(1,130))
                row=[rng.randrange(-big,big) for _ in range(n)]
                col=[rng.randrange(-big,big) for _ in range(n)]
                w=[[row[a]+col[b] if a in U and b in U else rng.randrange(-big,big)
                    for b in range(n)] for a in range(n)]
                ans=solve(w,U,row,col)
                assert ans==direct_tour(w),(n,m,U,ans,direct_tour(w))
                tested+=1
    for r in range(1,6):
        for c in range(r,8):
            for _ in range(7):
                w=[[rng.randrange(-10**20,10**20) for j in range(c)] for i in range(r)]
                assert assignment(w)==min(sum(w[i][j] for i,j in enumerate(p))
                                          for p in permutations(range(c),r))
                match+=1
    a,b=F(169,4),F(185,121)
    assert a**289*b**711 < F(399,100)**1000
    assert a**2897*b**7103 < 4**10000
    assert 169*F(10,9)**9 < F(46,25)**10
    assert 144**117*F(137,121)**883 < F(1997,1000)**1000
    print(tested,"full tour comparisons;",match,"Hungarian vs literal assignments; four exact bases")

if __name__=="__main__":
    main()
