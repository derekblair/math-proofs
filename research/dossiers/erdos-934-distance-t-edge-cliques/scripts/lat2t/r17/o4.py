import itertools, collections
V=[frozenset(c) for c in itertools.combinations(range(7),3)]
adj={v:[w for w in V if not (v&w)] for v in V}
E=[(a,b) for a in V for b in adj[a] if sorted(a)<sorted(b)]
def bfs(s):
    d={s:0};q=collections.deque([s])
    while q:
        x=q.popleft()
        for y in adj[x]:
            if y not in d: d[y]=d[x]+1;q.append(y)
    return d
D={v:bfs(v) for v in V}
ok=all(min(D[x][y] for x in e for y in f)+1<=3 for e,f in itertools.combinations(E,2))
print(len(V),len(E),max(len(adj[v]) for v in V),"lineDiam<=3:",ok)
t,Dl=3,4; j=4
print("R6.1 bound t=3,Delta=4:", j+Dl*sum((Dl-1)**r for r in range(1,t))+j*(Dl-1)**(t-1)/2)
for (t,Dl) in [(4,5),(4,6),(3,4),(3,5),(5,3)]:
    print(t,Dl,"R6.1:",Dl+Dl*sum((Dl-1)**r for r in range(1,t))+Dl*(Dl-1)**(t-1)/2,"CCJK-remark:",sum(Dl*(Dl-1)**(m-1) for m in range(1,t))+1.5*Dl*(Dl-1)**(t-1),"Delta^t",Dl**t)
