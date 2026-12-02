from collections import deque
from itertools import combinations
import random

def is_d(x):return x>=4 and x&(x-1)==0
def add(G,u,v):
    assert u!=v and v not in G[u]
    G[u].add(v);G[v].add(u)

def cap_control():
    witnesses=0
    for k in range(3,16):
        G=[set() for i in range(k+1)]
        for i in range(k):add(G,i,(i+1)%k)
        for i in range(k):add(G,i,k)
        assert all(len(s)>=3 for s in G) and len(G[k])==k
        def dfs(P):
            if len(P)>=3 and k in G[P[-1]] and is_d(len(P)):yield P
            for u in G[P[-1]]-set(P):yield from dfs(P+[u])
        W=list(dfs([k]))
        assert W
        for P in W:
            u,v=P[1],P[-1]
            assert u!=v and k not in P[1:]
            for a,b in ((k+1,k+2),(k+1,k+1)):
                E={tuple(sorted((x,y))) for x in range(k) for y in G[x] if y<k}
                E|={tuple(sorted((u,a))),tuple(sorted((v,b)))}
                R=[a]+P[1:]+[b]
                assert all(tuple(sorted(z)) in E for z in zip(R,R[1:]))
                assert len(R)-1==len(P)
                assert len(set(R))==len(R)-(a==b)
                witnesses+=1
    print('Arbitrary-degree cap literal lift controls',witnesses)

def dist(G,u):
    D={u:0};Q=deque([u])
    while Q:
        x=Q.popleft()
        for y in G[x]-D.keys():
            D[y]=D[x]+1;Q.append(y)
    return D
def metric_control():
    rng=random.Random(20261202)
    N=0
    for _ in range(2000):
        n=rng.randrange(3,20);k=rng.randrange(2,10)
        G=[set() for _ in range(n)]
        for i in range(1,n):add(G,i,rng.randrange(i))
        DD=[dist(G,u) for u in range(n)]
        X=[rng.randrange(n) for _ in range(k)]
        P=[0]
        for i in range(1,k):P.append(P[-1]+2+DD[X[i-1]][X[i]]+rng.randrange(7))
        delta=lambda i,j:P[j]-P[i]-2-DD[X[i]][X[j]]
        S={0}|{delta(i,j) for i,j in combinations(range(k),2)}
        for i,j,u in combinations(range(k),3):
            a=delta(i,u)-delta(i,j)-delta(j,u)
            assert a>=2 and a%2==0
        assert min(S)==0 and k<=len(S)+1
        if any(d%2 for d in S):assert k<=len(S)
        N+=1
    # Saturated examples without the parity condition.
    for k in range(3,16):
        D=lambda i,j:3*(j-i)-2-(j-i)
        S={D(i,j) for i,j in combinations(range(k),2)}
        assert len(S)==k-1 and all(d%2==0 for d in S)
    print('Tree-metric strict-rank/parity controls',N,'plus 13 saturation examples')
def dfs_control():
    rng=random.Random(20261202)
    checked=0
    for n in list(range(8,34,2))*5:
        G=[set() for _ in range(n)]
        for i in range(n):add(G,i,(i+1)%n)
        while True:
            perm=list(range(n));rng.shuffle(perm)
            M=list(zip(perm[::2],perm[1::2]))
            if all(v not in G[u] for u,v in M):break
        start,target=M[0]
        for u,v in M[1:]:add(G,u,v)
        for u,v in combinations(range(n),2):
            if u not in (start,target) and v not in (start,target) and v not in G[u] and rng.randrange(8)==0:add(G,u,v)
        parent={start:None};children={u:[] for u in range(n)};spine={};sub={}
        def visit(x,A):
            spine[x]=list(A)+[x]
            S={x}
            for y in sorted(G[x]):
                if y not in parent:
                    parent[y]=x;children[x].append(y);S|=visit(y,spine[x])
            sub[x]=S
            return S
        assert len(visit(start,[]))==n
        for v in range(n):
            CC=children[v];A=spine[v]
            for child in CC:
                assert all(G[u]-sub[child]<=set(A) for u in sub[child])
            outside=set(range(n))-(sub[v]-{v})
            chosen={child for child in CC if target in sub[child]}
            alive=outside.union(*(sub[child] for child in chosen))
            for u in A:
                threshold=2 if u in (start,target) else 3
                while len(G[u]&alive)<threshold:
                    ch=next(ch for ch in CC if ch not in chosen and G[u]&sub[ch])
                    chosen.add(ch);alive|=sub[ch]
            assert len(chosen)<=len(A)+2 and target in alive
            assert all(len(G[u]&alive)>=(2 if u in (start,target) else 3) for u in alive)
            checked+=1
    print('DFS prune preservation controls',checked)
cap_control();metric_control();dfs_control()
for s in range(2,100):
    e=s-2;p=s-1
    cap=p*(s-1)*(2*(e+1)+s*(e+2))
    assert cap==(s-1)**2*(s*s+2*s-2)<s**4
assert [3*4*(2*(e+1)+5*(e+2)) for e in (3,2)]==[396,312]
print('General and exact-five bound algebra verified')
