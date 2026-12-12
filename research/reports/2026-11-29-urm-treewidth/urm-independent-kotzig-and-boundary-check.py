from itertools import combinations
import random
from functools import lru_cache

def check_all(n):
    edges=list(combinations(range(n),2))
    cnt=0
    for mask in range(1<<len(edges)):
        A=[0]*n
        for i,(u,v) in enumerate(edges):
            if mask>>i&1:
                A[u]|=1<<v;A[v]|=1<<u
        @lru_cache(None)
        def numpm(V):
            if not V: return 1
            a=V&-V; i=a.bit_length()-1
            total=0
            opts=A[i]&(V^a)
            while opts:
                b=opts&-opts;opts^=b
                total+=numpm(V^a^b)
                if total>=2:return 2
            return total
        def bridge(V,u,v):
            reached=1<<u; cur=reached
            while cur:
                a=cur&-cur;cur^=a
                x=a.bit_length()-1
                nxt=A[x]&V&~reached
                if x==u:nxt&=~(1<<v)
                cur|=nxt;reached|=nxt
                if reached>>v&1:return False
            return True
        def audit(M,V):
            nonlocal cnt
            cnt+=1
            unique=(numpm(V)==1)
            cur=V
            left=M.copy()
            while left:
                e=next(((u,v) for u,v in left if bridge(cur,u,v)),None)
                if e is None:break
                left.remove(e)
                cur^=(1<<e[0])|(1<<e[1])
            assert unique==(not left),(n,mask,M)
        def visit(V,M,X):
            if not V:
                audit(M,X);return
            a=V&-V;u=a.bit_length()-1;W=V^a
            visit(W,M,X)
            opts=A[u]&W
            while opts:
                b=opts&-opts;opts^=b;v=b.bit_length()-1
                M.append((u,v));visit(W^b,M,X|a|b);M.pop()
        visit((1<<n)-1,[],0)
    return (1<<len(edges)),cnt

def closure(n, edges):
    L=[[-99]*n for _ in range(n)]
    for i in range(n):L[i][i]=99
    for i,j,w in edges:L[i][j]=L[j][i]=max(L[i][j],w)
    for k in range(n):
        for i in range(n):
            for j in range(n):L[i][j]=max(L[i][j],min(L[i][k],L[k][j]))
    return L
def matrix_on(A, B):
    return [[A[i][j] for j in B] for i in B]
def kruskal(M):
    n=len(M);p=list(range(n));F=[]
    def root(x):
        while x!=p[x]:x=p[x]
        return x
    for w,i,j in sorted(((M[i][j],i,j) for i,j in combinations(range(n),2)),reverse=True):
        if w==-99: break
        a,b=root(i),root(j)
        if a!=b:p[a]=b;F.append((i,j,w))
    return F
def randomized(seed=42, trials=4000):
    gen=random.Random(seed)
    for rep in range(trials):
        n=gen.randrange(1,18);k=gen.randrange(1,min(7,n+1));B=list(range(k))
        side=[gen.randrange(2) for _ in range(n)]
        rank=[gen.randrange(-7,8) for _ in range(n)]
        E=[[],[]]
        for i,j in combinations(range(n),2):
            if i>=k and j>=k and side[i]!=side[j]:continue
            if gen.random()<.24:
                s= side[j] if j>=k else gen.randrange(2)
                E[s].append((i,j,min(rank[i],rank[j])))
        I,O= (matrix_on(closure(n,e),B) for e in E)
        assert closure(k,kruskal(I))==I
        assert closure(k,kruskal(O))==O
        assert closure(k,kruskal(I)+kruskal(O))==matrix_on(closure(n,E[0]+E[1]),B)
    return trials
if __name__=='__main__':
    G,M=zip(*(check_all(n) for n in range(7)))
    print('exhaustive graphs',sum(G),'matchings',sum(M), 'randomized boundary glues',randomized())
