from collections import Counter
G=[set() for _ in range(22)]
def add(a,b):G[a].add(b);G[b].add(a)
for j in range(20):add(j,(j+1)%20)
a,x,y,b,c,u=0,2,12,16,20,21
for v,w in [(c,x),(c,y),(u,a),(u,b),(u,c)]:add(v,w)
def cycles():
    counts=Counter()
    def dfs(start, previous, seen):
        for w in G[previous]:
            if w==start and len(seen)>=3:
                counts[len(seen)]+=1
            elif w>start and w not in seen:
                dfs(start,w,seen|{w})
    for start in range(22):dfs(start,start,{start})
    return {n:v//2 for n,v in sorted(counts.items())}
d=cycles()
assert set(d)=={5,6,7,9,10,11,12,15,17,18,19,20,21}
assert all(k&(k-1) for k in d)
def valid(path):
    assert len(path)==len(set(path))
    assert all(v in G[u] for u,v in zip(path,path[1:]))
long_ab=list(range(17));short_ab=[0,19,18,17,16]
p=[a,x,c];valid([a,1,x,c])
valid(list(range(b,x-1,-1))+[c])
for one in (long_ab,short_ab):valid(one)
# Pairwise disjoint cycle arcs giving total lengths six and fourteen.
valid(list(range(0,3)));valid(list(range(12,17)))
valid(list(range(2,13)));valid(short_ab)
need=[0,0]
for v in range(20):
    need[v%2]+=3-len(G[v])
assert need==[6,10]
print(d,need)
