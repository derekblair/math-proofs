# Round 22 (my own): test of the counting step in neon28's Moon-Moser charge (R10.4.3) on 6-regular girth-6 graphs.
# R10 bounds #{v : C in H[V2(v), V4(v)]} by N_{>=4}, picking "y1 in C" with k(y1) = 4. But which three vertices of C
# are the k = 4 ones depends on v. If both parities of C can be the k = 4 side (for different v), the provable
# bound is 2 * N_{>=4} (each v makes c1 or c2 a k = 4 vertex), not N_{>=4}.
# Here we count, for each 6-cycle C and each v with C inside N_4(v) and k alternating between 2 and 4 around C,
# which parity is the k = 4 side.
import random, sys
from collections import deque, Counter
from rowid6 import pg_inc, lift, girth_ok
def bfs(adj,s):
    d={s:0};q=deque([s])
    while q:
        a=q.popleft()
        for b in adj[a]:
            if b not in d: d[b]=d[a]+1;q.append(b)
    return d
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 5)
n0,E0=pg_inc(5); adj=lift(n0,E0,int(sys.argv[2]) if len(sys.argv)>2 else 6,rng); assert girth_ok(adj)
N=len(adj); D=[bfs(adj,v) for v in range(N)]
def kk(v,x): return sum(1 for u in adj[v] if D[u].get(x)==3)
# Enumerate the 6-cycles: start at their minimum vertex s; a path s-a-b-c and s-a'-b'-c with the two halves disjoint.
cyc=set()
for s in range(N):
    for a in adj[s]:
        if a<s: continue
        for b in adj[a]:
            if b<=s or b==s: continue
            for c in adj[b]:
                if c<=s or c in (a,): continue
                for a2 in adj[s]:
                    if a2<=a: continue
                    for b2 in adj[a2]:
                        if b2<=s or b2 in (a,b,c): continue
                        if c in adj[b2] and b2!=b:
                            C=(s,a,b,c,b2,a2)
                            if len(set(C))==6: cyc.add(frozenset(C) if False else C)
cyc=list(cyc)[:4000]
par=Counter(); both=0
for C in cyc:
    seen=set()
    for v in range(N):
        if all(D[v].get(x)==4 for x in C):
            ks=[kk(v,x) for x in C]
            if all(ks[i] in (2,4) for i in range(6)) and all(ks[i]!=ks[(i+1)%6] for i in range(6)):
                seen.add(0 if ks[0]==4 else 1)
    for s in seen: par[s]+=1
    if len(seen)==2: both+=1
print("n",N,"6-cycles tested",len(cyc),"cycles with an alternating 2/4 root, by parity",dict(par),"cycles with both parities",both)
