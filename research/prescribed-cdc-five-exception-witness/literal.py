from ast import literal_eval
from itertools import combinations
from collections import Counter
T=[literal_eval(x) for x in open('WITNESS.txt').read().splitlines()]
edges=[]; nxt=5
def rec(t):
    global nxt
    if type(t)==int:return t
    i=nxt;nxt+=1
    for x in t:edges.append(tuple(sorted((i,rec(x)))))
    return i
edges.append(tuple(sorted(tuple(map(rec,T)))))
edges.sort()
A=[[] for _ in range(nxt)]
for i,(a,b) in enumerate(edges):A[a].append(i);A[b].append(i)
assert nxt==18 and len(edges)==len(set(edges))==27 and all(len(a)==3 for a in A)
seen={0}
while True:
    t=seen|{b for a,b in edges if a in seen}|{a for a,b in edges if b in seen}
    if t==seen:break
    seen=t
assert len(seen)==nxt
cuts=[99]*32
reps=[None]*32
mins=99;small=[]
for M in range(1<<nxt):
    c=sum(((M>>a)^(M>>b))&1 for a,b in edges)
    if c<cuts[M&31]:cuts[M&31]=c;reps[M&31]=M
    if M not in (0,(1<<nxt)-1):mins=min(mins,c)
    if 1<M.bit_count()<=nxt//2 and c<=3:small.append([i for i in range(nxt) if M>>i&1])
assert mins==3
assert all(cuts[M]>=(3 if M.bit_count() in (1,4) else 4) for M in range(1,31))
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
assert not tris
def profile(t,p):
    if type(t)==int:return {p<<(2*t)}
    a,b=[i for i in (1,2,3) if i!=p]
    return ({x^y for x in profile(t[0],a) for y in profile(t[1],b)} |
            {x^y for x in profile(t[0],b) for y in profile(t[1],a)})
P,Q=[profile(t,1) for t in T]
assert not (P&Q)
print("EDGES",edges)
print("CUTS",cuts)
print("CUT MASK WITNESSES",reps)
print("TRIANGLES",tris)
print("NONSTAR 3-SHORES",small)
print("PROFILE SIZES",len(P),len(Q))
print("PASS literal 18-vertex simple cubic connected 3-edge-connected quotient; no proper 3-edge-coloring; each of its five singleton exceptions is necessary")
