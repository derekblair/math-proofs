from itertools import combinations
S=[0,0,0]
def check(q,r,A):
    n=q*q+q+1-r
    assert len(A)==n
    z=[q+1-len(v) for v in A]
    L=[i for i,x in enumerate(z) if x>0]
    U=[i for i,x in enumerate(z) if x<=0]
    W=[i for i,x in enumerate(z) if x==0]
    R=[i for i,x in enumerate(z) if x<0]
    az=[sum(z[v] for v in a) for a in A]
    dr=[0]*n
    for i,j in combinations(range(n),2):
        c=len(A[i]&A[j]); assert c<=1
        if not c:dr[i]+=1;dr[j]+=1
    assert all(dr[i]==q*z[i]+az[i]-r for i in range(n))
    assert all(az[i]>=r for i in W)
    V=sum(z[i]*(z[i]-1)+z[i]*sum(z[j]>0 for j in A[i]) for i in L)
    V+=sum(-z[i]*sum(z[j]<=0 for j in A[i]) for i in R)
    assert V+sum(az[i]-r for i in W)+sum(dr[i]for i in R)==q*sum(z)-r*len(U)
    S[0]+=1;S[1]+=n;S[2]+=len(R)
for q in [3,5,7,11,13]:
    P=[(1,a,b)for a in range(q)for b in range(q)]+[(0,1,b)for b in range(q)]+[(0,0,1)]
    ns=[{j for j,v in enumerate(P) if i!=j and sum(a*b for a,b in zip(u,v))%q==0} for i,u in enumerate(P)]
    for r in range(1,5):
        for off in [0,1,3,7]:
            V=[i for i in range(len(P)) if (i-off)%len(P)>=r]
            rank={i:j for j,i in enumerate(V)}
            G=[{rank[j]for j in ns[i] if j in rank} for i in V]
            check(q,r,G)
        n=len(P)-r
        G=[set()for i in range(n)]
        G[0]=set(range(1,q+4))
        for j in G[0]:G[j].add(0)
        check(q,r,G)
print('graphs',S[0],'vertices',S[1],'surplus rows',S[2])
