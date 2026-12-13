from itertools import combinations
N=59
def data(l,r,t,i):
    e=l+r
    R=[(A,B) for A in combinations(range(5),t)
       for B in combinations(range(19),3-t)
       if [x for x in B if x>=10-e]==list(range(10-e,10-e+sum(x>=10-e for x in B)))]
    a,b=R[i]
    G=[set() for _ in range(N)]
    def add(u,v):G[u].add(v);G[v].add(u)
    for x in range(6):add(x,(x+1)%6);add(x,x+6)
    add(6,9)
    B=[[12],[13,14],[15,16],[17],[18,19],[20,21]]
    for x in range(6):
        for y in B[x]:add(x+6,y)
    for x,y in list(zip(B[1],B[2]))[:l]+list(zip(B[4],B[5]))[:r]:add(x,y)
    bp=[x for j in range(0,6,2) for x in B[j]]
    bm=[x for j in range(1,6,2) for x in B[j]]
    port={bp[x] for x in a};P=[];L=[];n=22
    for M,O in [(bm,P),(bp,L)]:
        for x in M:
            while len(G[x])<(2 if x in port else 3):
                add(x,n);O.append(n);n+=1
    X=list(range(n,n+e+9));n+=len(X)
    Y=list(range(n,n+e+t+8));n+=len(Y)
    assert n==N and (len(P),len(L))==(10-e,10-e-t)
    ext=P+X;port|={ext[x] for x in b}
    base_color={*range(0,6,2),*range(7,12,2),*bp,*P,*X}
    assert all((u in base_color)!=(v in base_color) for v,row in enumerate(G) for u in row)
    assert port<=base_color
    return G,port,base_color
def find(G,P,C,t):
    def saturated(v):return len(G[v])==(2 if v in P else 3)
    def rows(q):
        p=set(q)
        if len(q)==6:
            if q[0] not in G[q[-1]] or q[1]>q[-1]:return
            out=[G[x]-p for x in q]
            if any(len(z)!=1 for z in out):return
            off=[next(iter(z)) for z in out];L1=set(off)
            if len(L1)!=6 or P&(p|L1):return
            # Full graph contains the fixed path edges and may add only
            # edges joining unsaturated vertices of opposite color.
            possible={v for v in P if G[v]&L1 or
                      (not saturated(v) and any(x not in C and not saturated(x) for x in L1))}
            if len(possible)<t:yield list(q),off,sorted(P),sorted(possible)
            return
        for x in sorted(G[q[-1]]):
            if x>q[0] and x not in p and saturated(x):yield from rows(q+[x])
    for x in range(N):
        if saturated(x):
            yield from rows([x])
if __name__=='__main__':
 import json
 for row in open('PORT-ORBITS59.log'):
    l,r,t,n,c,*ks=map(int,row.split())
    assert c==len(ks)
    if not t:continue
    for k in ks:
        G,P,C=data(l,r,t,k)
        cert=next(find(G,P,C,t),None)
        if cert:
            print(json.dumps({'key':[l,r,t,k],'proof':cert},separators=(',',':')))
