def involutions(I):
    if not I:
        yield []
        return
    x,*R=I
    for p in involutions(R): yield [(x,x)]+p
    for j,y in enumerate(R):
        for p in involutions(R[:j]+R[j+1:]): yield [(x,y),(y,x)]+p
def covered(p):
    n=len(p)
    # Edge IDs 0..n-2 denote rail edges.  n+i denotes chord i~p[i], i<p[i].
    A=[[] for _ in p]
    def edge(x,y,k):
        A[x].append((y,k)); A[y].append((x,k))
    for i in range(n-1): edge(i,i+1,i)
    for i,y in enumerate(p):
        if i<y: edge(i,y,n+i)
    def go(x,S,used):
        if x==n-1:return S==(1<<n)-1 and used
        return any(go(y,S|1<<y,used or k>=n) for y,k in A[x] if not S>>y&1)
    return go(0,1,False)
for n in range(2,13):
    ct=[0,0,0]
    for P in involutions(list(range(n))):
        p=[dict(P)[i] for i in range(n)]
        a=0;b=n
        while a<b and p[a]==a:a+=1
        while a<b and p[b-1]==b-1:b-=1
        if a==b:ct[2]+=1;continue # identity: direct adjacent switch
        t=[p[i]-a for i in range(a,b)]
        F=[i for i,j in enumerate(t) if i==j]
        if not F: k=0
        elif len(F)==1 and all(i==j or (i-j)%2 for i,j in enumerate(t)):k=1
        else:continue
        ct[k]+=1
        assert covered(t),(n,p,t,k)
    print(n,*ct)
