"""Check the actual 32-cycle witnesses for normalized Q3 lifts."""
from itertools import permutations
from pathlib import Path

G=[]
for p in permutations(range(5)):
    if sum(p[i]>p[j] for i in range(5) for j in range(i+1,5))%2==0:G.append(p)
one=tuple(range(5))
def mult(a,b):return tuple(a[b[i]] for i in range(5))
def inv(x):return tuple(x.index(i) for i in range(5))

def check(n,labels,walk):
    assert len(walk)==33 and walk[0]==walk[-1] and n==8
    forest=[{u} for u in range(n)]; arcs={}; k=0
    for s in range(n):
        for t in range(s+1,n):
            if (s^t).bit_count()!=1: continue
            c,d=(next(c for c in forest if u in c) for u in (s,t))
            if c is d:
                a=G[labels[k]];k+=1
            else:
                a=one;forest.remove(c);forest.remove(d);forest.append(c|d)
            arcs[s,t]=a;arcs[t,s]=inv(a)
    assert k==5
    used={(walk[0],one)}; h=one
    for j,e in enumerate(zip(walk,walk[1:])):
        h=mult(h,arcs[e])
        x=(e[1],h)
        if j==31:assert x==(walk[0],one)
        else:
            assert x not in used
            used.add(x)
    assert len(used)==32

def no_short(n,labels):
    forest=[{u} for u in range(n)]; adj=[{} for _ in range(n)]; k=0
    for s in range(n):
        for t in range(s+1,n):
            if (s^t).bit_count()!=1:continue
            c,d=(next(c for c in forest if u in c) for u in (s,t))
            a=one
            if c is d:a=G[labels[k]];k+=1
            else:forest.remove(c);forest.remove(d);forest.append(c|d)
            adj[s][t]=a;adj[t][s]=inv(a)
    for L in (4,8,16):
        for root in range(n):
            seen={(root,one)}
            def go(u,h,k):
                if k==1:return root in adj[u] and mult(h,adj[u][root])==one
                for v,b in adj[u].items():
                    if v<root:continue
                    z=(v,mult(h,b))
                    if z in seen:continue
                    seen.add(z)
                    if go(*z,k-1):return True
                    seen.remove(z)
                return False
            assert not go(root,one,L)
    present={one};todo=[one]
    while todo:
        a=todo.pop()
        for j in labels:
            x=mult(a,G[j])
            if x not in present:
                present.add(x);todo.append(x)
    return len(present)==60

seen=set()
connected=[]
for line in Path('a5-witnesses.txt').read_text().splitlines():
    tag,n,w,*tail=line.split()
    n=int(n);w=int(w);assert tag=='witness' and n==8 and w==60
    labels, walk=tuple(map(int,tail[:5])),tuple(map(int,tail[5:]))
    orbit={tuple(G.index(mult(mult(h,G[j]),inv(h))) for j in labels) for h in G}
    assert len(orbit)==w and labels==min(orbit)
    assert labels not in seen;seen.add(labels)
    check(n,labels,walk)
    if no_short(n,labels):connected.append(labels)
assert len(seen)==16 and connected
print('Q3:',len(seen),'witnesses checked; connected:',len(connected),'example:',connected[0])
