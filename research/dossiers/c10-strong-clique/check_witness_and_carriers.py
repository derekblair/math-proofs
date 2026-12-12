from itertools import combinations, combinations_with_replacement

def edge(a,b):
    return tuple(sorted((a,b)))

def connected_cycle(edges,n,required=None):
    adj=[set() for _ in range(n)]
    for a,b in edges:
        adj[a].add(b)
        adj[b].add(a)
    def dfs(start,u,used,rem):
        if rem==0:
            return start in adj[u]
        return any(dfs(start,v,used|{v},rem-1) for v in adj[u]-used)
    if required is None:
        return any(dfs(s,s,{s},9) for s in range(n))
    return dfs(required,required,{required},9)

def carrier(i,mask):
    return {(j+6 if mask>>j&1 else j,i) for j in range(6)}

base=set(combinations(range(6),2))|{(j,j+6) for j in range(6)}
tests=0
for mask1,mask2 in combinations_with_replacement(range(1,64),2):
    if (mask1|mask2).bit_count()<2:
        continue
    assert connected_cycle(base|carrier(12,mask1)|carrier(13,mask2),14,12),(mask1,mask2)
    tests+=1
assert tests==2010

selected={(i,j) for i in range(7) for j in range(7,11)}
selected|={(0,j) for j in range(11,14)} | {(1,j) for j in range(14,17)}
ambient=selected|{(i,j) for i in range(11,14) for j in range(14,17)}
assert len(selected)==34 and len(ambient)==43
assert max(sum(v in e for e in ambient) for v in range(17))==7
assert all(set(e)&set(f) or any(edge(u,v) in ambient for u in e for v in f) for e,f in combinations(selected,2))
assert not connected_cycle(ambient,17)
print("2010 minimal carrier pairs force C10; 17-vertex witness has 43 ambient and 34 selected edges, cap 7, 561 strong pairs and no C10")
