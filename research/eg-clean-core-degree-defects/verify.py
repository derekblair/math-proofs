from itertools import combinations
H=list(combinations(range(4),2)); N=4
G=[set()for _ in range(4*N)]
def add(u,v):G[u].add(v);G[v].add(u)
W=[{i} for i in range(N)]
for i,(x,y) in enumerate(H):
    s,t=N+2*i,N+2*i+1
    W[x].add(s);W[y].add(t)
    add(x,s);add(s,t);add(t,y)
assert len(set().union(*W))==sum(map(len,W))==len(G)
assert all(len(x)==4 for x in W)
assert sum(len(x)==2 for x in G)==3*len(G)//4
C=set()
def visit(s,path):
    for y in G[path[-1]]:
        if y==s and len(path)>=3:C.add(len(path))
        elif y>s and y not in path:visit(s,path+[y])
for s in range(len(G)):visit(s,[s])
assert C=={9,12}
for k in range(1,len(G)//2+1):
    for I in combinations(range(len(G)),k):
        S=set(I); cut=sum(len(G[x]-S)for x in S)
        P={i for i,B in enumerate(W) if B&S and not B<=S}
        T={i for i,B in enumerate(W) if B<=S}
        assert len(P)<=cut and len(T)<=N//2
        assert 2*len(T)<=cut+3*len(P)
        assert len(S)<=4*(len(T)+len(P))<=12*cut
print('Triple-subdivision K4 control: all half cuts; exact cycles 9,12; defects 12/16')
