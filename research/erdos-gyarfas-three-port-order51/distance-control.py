from collections import deque
import random
r=random.Random(9331)
q=0;yes=0
L={3,7,15}
for n in (12,18,26,34):
 for b in range(9):
    G=[set() for _ in range(n)]
    E=[(i,j) for i in range(n//2) for j in range(n//2,n)]
    r.shuffle(E)
    for i,j in E:
        if len(G[i])<3 and len(G[j])<3 and r.randrange(5):
            G[i].add(j);G[j].add(i)
    def check(u,v,fast):
        dist=[-1]*n
        if fast:
            f=deque([v]);dist[v]=0
            while f:
                a=f.popleft()
                if dist[a]>=15:continue
                for w in G[a]:
                    if dist[w]<0:
                        dist[w]=dist[a]+1;f.append(w)
            if dist[u]<0:return False
            if dist[u] in L:return True
        def rec(a,d,S):
            if fast and (dist[a]<0 or d+dist[a]>15):return False
            if a==v:return d in L
            if d==15:return False
            return any(rec(x,d+1,S|(1<<x)) for x in G[a] if not (S>>x)&1)
        return rec(u,0,1<<u)
    for i,j in r.sample(E,min(80,len(E))):
        if j in G[i]:continue
        original=check(i,j,False);optimized=check(i,j,True)
        assert original==optimized
        q+=1;yes+=original
print(q,'literal endpoint comparisons;',yes,'positives;',q-yes,'negatives')
