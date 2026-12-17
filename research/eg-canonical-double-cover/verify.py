def check(q,r,L):
    G=[set()for _ in range(q+r)]
    def add(u,v):G[u].add(v);G[v].add(u)
    P=[0,1]; Q=[0,*range(2,q+1),1];R=[0,*range(q+1,q+r),1]
    for W in (P,Q,R):
        for a,b in zip(W,W[1:]):add(a,b)
    tape=P[:-1]+Q[::-1][:-1]+P[:-1]+R[::-1][:-1]
    C=[(u,i%2) for i,u in enumerate(tape)]
    assert len(C)==len(set(C))==L and all(v in G[u] and i!=j for (u,i),(v,j) in zip(C,C[1:]+C[:1]))
    cnt={}
    def go(s,x,P):
        for y in G[x]:
            if y==s:
                if len(P)>2:cnt[len(P)]=cnt.get(len(P),0)+1
            elif y>s and y not in P:go(s,y,P+[y])
    for u in range(len(G)):go(u,u,[u])
    target={}
    for j in (q+1,r+1,q+r):target[j]=target.get(j,0)+2
    assert cnt==target and not any(j&(j-1)==0 for j in cnt)
    print('path lengths (1,%d,%d), exact base cycle multiset %s, upstairs simple C%d'%(q,r,sorted(j for j,n in cnt.items() for _ in range(n//2)),L))
check(2,4,8)
for k in range(4,9):
    L=2**k
    check(L//2-2,L//2,L)
