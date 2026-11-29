from itertools import combinations
import json,sys
for n in (16,17):
    C=json.load(open('verified-four-'+str(n)+'.json')); assert len(C)==3
    G=[set() for _ in range(4*n)]
    for i,E in enumerate(C):
        assert len(E)==2*n and len(set(map(tuple,E)))==2*n
        assert all(0<=a<n and 0<=b<n for a,b in E)
        assert all(sum(a==k for a,b in E)==2 and sum(b==k for a,b in E)==2 for k in range(n))
        for a,b in E:
            x=i*n+a;y=(i+1)*n+b;G[x].add(y);G[y].add(x)
    for L in (4,8):
        for s in range(len(G)):
            def dfs(u,k,S):
                if k==L-1:return s in G[u]
                return any(v>s and not S>>v&1 and dfs(v,k+1,S|1<<v) for v in G[u])
            assert not dfs(s,0,1<<s)
    print('Literal four-layer graph s='+str(n)+': regular interfaces, no actual M C4/C8')
