from itertools import combinations, product
from collections import Counter
HES=(( (0,1),(2,3),(0,2),(0,2),(1,3),(1,3)),tuple(combinations(range(4),2)))
P=(4,8,16,32,64)
all_edges=[]
for a in range(4):
    all_edges.extend((10*a+i,10*a+(i+1)%9) for i in range(9))
    all_edges.extend((10*a+i,10*a+9) for i in (0,3,6))

def get(H,bits):
    rep=list(range(40))
    def root(i):
        while rep[i]!=i:i=rep[i]
        return i
    def union(i,j):
        a,b=root(i),root(j)
        if a!=b:rep[max(a,b)]=min(a,b)
    indices=[[] for _ in range(4)]
    for i,(a,b) in enumerate(H):
        indices[a].append(i); indices[b].append(i)
    marked=set(); contact=set()
    for i,(a,b) in enumerate(H):
        x=10*a+3*indices[a].index(i)+1
        y=10*b+3*indices[b].index(i)+1
        X=(bits>> (2*i))&1; Y=(bits>>(2*i+1))&1
        union(x+X,y+Y);union(x+1-X,y+1-Y)
        marked.add(x+X);contact|={(x,x+1),(y,y+1)}
    V={root(i) for i in range(40)}
    M={root(i) for i in marked}
    def e(x,y):return tuple(sorted((root(x),root(y))))
    E={e(x,y) for x,y in all_edges}; B={e(x,y) for x,y in all_edges if y%10!=9 and (x,y) not in contact}
    assert len(V)==28 and len(E)==42 and len(B)==24 and len(M)==6
    G={v:[] for v in V}; D={v:[] for v in V}
    for u,v in E:G[u].append(v);G[v].append(u)
    for u,v in B:D[u].append(v);D[v].append(u)
    assert all(len(ns)==3 for ns in G.values()) and all(len(ns) in (0,2) for ns in D.values())
    W=set(); bd=[]
    for v,ns in D.items():
        if v in W or not ns:continue
        A={v}; a,b=v,ns[0]
        while b!=v:
            A.add(b)
            a,b=b,next(x for x in D[b] if x!=a)
        W|=A
        bd.append((len(A),len(A&M)))
    return G,M,tuple(sorted(bd))

def power(n,k):
    return next((q for q in P if n+k<=q<=n+2*k),None)

def cycle(G,M):
    for s in G:
        def dfs(u,path,seen,k):
            for v in G[u]:
                if v==s:
                    if len(path)>2 and path[1]<u:
                        q=power(len(path),k)
                        if q:return q,tuple(path),k
                elif v>s and not (seen>>v)&1:
                    r=dfs(v,path+[v],seen|1<<v,k+(v in M))
                    if r:return r
        r=dfs(s,[s],1<<s,int(s in M))
        if r:return r

for idx,H in enumerate(HES):
    count=Counter(); bad=Counter(); survivors=[]
    for bits in range(1<<12):
        G,M,B=get(H,bits)
        if len(B)<3:count['genus']+=1;continue
        if any(power(*x) for x in B):count['boundary forbidden']+=1;continue
        r=cycle(G,M)
        if r:count['interior forbidden']+=1;bad[r[0]]+=1
        else:count['survive']+=1;survivors.append((bits,B))
    assert not survivors
    assert [(3328,708,60),(3584,466,46)][idx] == tuple(count[x] for x in ("genus","boundary forbidden","interior forbidden"))
    assert bad=={32:count["interior forbidden"]}
    print(H, sorted(count.items()), sorted(bad.items()), 'first survivors', survivors[:6])
