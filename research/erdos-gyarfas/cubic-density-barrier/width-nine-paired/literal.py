import sys
from itertools import combinations

def graph(arcs):
    n=max(max(e) for e in arcs)+1
    incoming=[[] for _ in range(n)]
    g=[set() for _ in range(n+len(arcs))]
    def ed(i,j):g[i].add(j);g[j].add(i)
    for i,(u,v) in enumerate(arcs):
        x=n+i; assert u!=v
        ed(u,x);ed(v,x);incoming[v].append(x)
    for a in incoming:
        assert len(a)<=2
        if len(a)==2: ed(*a)
    return g

def find(g,L):
    def p(r,u,q,seen):
        if len(q)==L: return q if r in g[u] else None
        for v in sorted(g[u]):
            if v>r and not (seen>>v&1):
                z=p(r,v,q+(v,),seen|1<<v)
                if z:return z
    return next((z for r in range(len(g)) if (z:=p(r,r,(r,),1<<r))),None)

P=[tuple(map(int,s.split())) for s in open(sys.argv[1])]
count=[1]*9; E=[]
for u,v in P:
    i=len(count)
    assert 0<=u<v<i and count[u] and count[v]
    count[u]-=1;count[v]-=1;count.append(2)
    E.extend([(u,i),(v,i)])
assert len(P)==18
G=graph(E)
for L in [4,8,16]: assert find(G,L) is None
print('Literal width-nine 18-step full graph: no C4/C8/C16')
arcs=[(1,0),(0,2),(1,2),(0,3),(3,4),(5,4),(6,5),(6,0),(7,3),(8,5)]
G=graph(arcs)
assert find(G,4) is None and find(G,8) is None
c=find(G,16); assert c
# Independently walk every simple auxiliary cycle and verify exact size/sink census.
M=[set() for _ in range(9)]
for x,y in arcs:M[x].add(y);M[y].add(x)
stats=set()
for r in range(len(M)):
    def walk(x,p):
        if len(p)>=3 and r in M[x]:
            L=len(p);k=sum((p[i-1],h) in arcs and (p[(i+1)%L],h) in arcs for i,h in enumerate(p))
            stats.add((L,k))
        for y in M[x]:
            if y>r and y not in p:walk(y,p+[y])
    walk(r,[r])
assert stats=={(3,1),(5,1)}
print('Pure incoming figure-eight: no dyadic simple-M window; actual C16',','.join(map(str,c)))
