from ast import literal_eval
from itertools import combinations
from collections import Counter
lines=open("CENSUS.log").read().strip().splitlines()
edges=[]; nxt=4
def rec(t):
    global nxt
    if type(t)==int:return t
    i=nxt;nxt+=1
    for x in t:edges.append(tuple(sorted((i,rec(x)))))
    return i
edges.append(tuple(sorted(tuple(map(rec,map(literal_eval,lines[-2:]))))))
edges.sort()
A=[[] for _ in range(nxt)]
for i,(a,b) in enumerate(edges):
    A[a].append(i);A[b].append(i)
assert nxt==14 and len(edges)==len(set(edges))==21 and all(len(a)==3 for a in A)
seen={0}
while True:
    t=seen|{b for a,b in edges if a in seen}|{a for a,b in edges if b in seen}
    if t==seen:break
    seen=t
assert len(seen)==nxt
cuts=[99]*16
for M in range(1<<nxt):
    c=sum(((M>>a)^(M>>b))&1 for a,b in edges)
    cuts[M&15]=min(cuts[M&15],c)
assert all(cuts[M]>=(3 if M.bit_count() in (1,3) else 4) for M in range(1,15))
col=[0]*nxt
def solve(es):
    if not es:return True
    k=min(es,key=lambda k:(7 & ~(col[edges[k][0]]|col[edges[k][1]])).bit_count())
    a,b=edges[k]
    for v in (1,2,4):
        if (col[a]|col[b])&v:continue
        col[a]^=v;col[b]^=v
        if solve(es-{k}):return True
        col[a]^=v;col[b]^=v
    return False
assert not solve(set(range(len(edges))))
tris=[(a,b,c) for a,b,c in combinations(range(nxt),3) if all(e in edges for e in ((a,b),(a,c),(b,c)))]
print("EDGES",edges)
print("CUTS",cuts)
assert not tris
small=[M for M in range(1,1<<nxt) if 1<M.bit_count()<=nxt//2 and sum(((M>>a)^(M>>b))&1 for a,b in edges)<=3]
assert small==[sum(1<<i for i in [2,10,11,12,13])]
assert all(sum(((M>>a)^(M>>b))&1 for a,b in edges)>=3 for M in range(1,(1<<nxt)-1))
print("TRIANGLES",tris)
print("UNIQUE NONSTAR 3-SHORE", [2,10,11,12,13])
print("PASS literal quotient connected simple cubic on 14; direct exact non-3-edge-colorable; cuts >=3/4")
