from collections import deque
from construct_cap import E0,W2,H

def cappedflow(V,E,source,target,split):
    def arc(u,v,c):
        k=len(to)
        to.extend((v,u));left.extend((c,0));A[u].append(k);A[v].append(k+1)
    idx={x:i for i,x in enumerate(sorted(V))}
    s,t=idx[source],idx[target]
    A=[[] for _ in range(len(V)*(2 if split else 1))];to=[];left=[]
    if split:
        for x in idx.values():arc(2*x,2*x+1,5 if x in (s,t) else 1)
        for u,v in E:
            i,j=idx[u],idx[v];arc(2*i+1,2*j,1);arc(2*j+1,2*i,1)
        s,t=2*s+1,2*t
    else:
        for u,v in E:
            i,j=idx[u],idx[v];arc(i,j,1);arc(j,i,1)
    for q in range(5):
        parents=[-1]*len(A)
        parents[s]=-2;todo=deque([s])
        while todo:
            u=todo.popleft()
            if u==t:break
            for a in A[u]:
                v=to[a]
                if left[a] and parents[v]==-1:parents[v]=a;todo.append(v)
        if parents[t]<0:return q
        v=t
        while v!=s:
            a=parents[v];left[a]-=1;left[a^1]+=1;v=to[a^1]
    return 5

for name,V,E in [('parent',range(90),E0),('joined',W2,H)]:
    roots=sorted(V)[:5]
    assert all(cappedflow(V,E,s,t,True)==5 for s in roots for t in V if s!=t)
    assert all(cappedflow(V,E,roots[0],t,False)==5 for t in V if roots[0]!=t)
    print(name,'connectivities 5 by independent unit-capacity flow')
