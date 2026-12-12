from itertools import combinations
def check(l,r,paths):
    G=[set()for _ in range(l)]
    def add(x,y):G[x].add(y);G[y].add(x)
    for x in range(l):add(x,(x+1)%l)
    mapping={}
    for P in paths:
        T=[]
        for x in P:
            if isinstance(x,int):T.append(x)
            else:
                if x not in mapping:
                    mapping[x]=len(G);G.append(set())
                T.append(mapping[x])
        assert 2<=len(T)<=r+1
        for x,y in zip(T,T[1:]):add(x,y)
    L=set()
    def visit(s,P):
        for x in G[P[-1]]:
            if x==s:
                if len(P)>=3:L.add(len(P))
            elif x>s and x not in P:visit(s,P+[x])
    for s in range(len(G)):visit(s,[s])
    g=min(L)
    if g>=8*r and len(paths)==2:
        assert min(x for x in L if x%2==0)*4<=4*l-g,(paths,L)
    return g>=8*r
sc=0
for L in range(24,42,4):
    P=list(combinations(range(0,L,4),2))
    for A,B in combinations(P,2):
        sc+=check(L,1,[A,B])
print(sc,'literal chord-pair controls at girth ≥8r')
P=[(0,36),(18,54),(36,60),(0,24)]
for A,B in combinations(P,2):
    check(72,2,[(A[0],'u',A[1]),(B[0],'v',B[1])])
check(72,2,[(0,'u',24),(0,'u',48)])
print('literal off-C interior and shared-endpoint controls: PASS')
