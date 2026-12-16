from itertools import combinations
from collections import defaultdict
import subprocess,sys
p=sys.argv[1] if len(sys.argv)>1 else None
D=open('n9-e13.g6').read().splitlines()
assert len(D)==9 and len(set(D))==9
if p:
    z=subprocess.run([p,'-q','-f','-D4','9','13:13'],capture_output=True,check=True)
    assert sorted(z.stdout.decode().splitlines())==sorted(D)
    # Any >14-edge witness has a 14-edge subgraph with the same upper degree and forbidden-C4 constraints.
    z=subprocess.run([p,'-q','-f','-D4','9','14:14'],capture_output=True,check=True)
    assert not z.stdout
for g in D:
    assert ord(g[0])-63==9
    b=''.join(f'{ord(c)-63:06b}' for c in g[1:])
    A=[set()for _ in range(9)]
    for k,(i,j) in zip(b,((i,j)for j in range(9)for i in range(j))):
        if k=='1':A[i].add(j);A[j].add(i)
    assert sum(map(len,A))==26 and all(len(a)<=4 for a in A)
    assert all(len(A[i]&A[j])<=1 for i,j in combinations(range(9),2))
    E={(a,b) for a,b in combinations(range(9),2) if b in A[a]}
    def legal(S):
        Q=[set()for _ in range(9)]
        for x,y in S:Q[x].add(y);Q[y].add(x)
        return len(S)==13 and all(len(B)<=4 for B in Q) and all(
            len(Q[a]&Q[b])<=1 for a,b in combinations(range(9),2))
    for a,b,c,d in combinations(range(9),4):
        K=[{(a,b),(c,d)},{(a,c),(b,d)},{(a,d),(b,c)}]
        for P in K:
            if P<=E:
                assert not all(legal((E-P)|R) for R in K)
    def cycle():
        for r in range(9):
            B=defaultdict(list)
            def go(v,d,S):
                if d==4:
                    if any(Q&S==((1<<r)|(1<<v)) for Q in B[v]):return True
                    B[v].append(S)
                    return False
                return any(z>r and not S>>z&1 and go(z,d+1,S|1<<z) for z in A[v])
            if go(r,0,1<<r):return True
        return False
    assert cycle()
print('All nine projected 9-site 13-edge types contain C8 and forbid triple pairing switches; max edge bound 13 with geng')
# Literal nonlifting seed: merge owners of the first and fourth projected C8 edges.
owners=[8,9,10,8,11,12,13,14]
G=[set()for _ in range(15)]
for i,h in enumerate(owners):
    for v in (i,(i+1)%8):
        G[v].add(h);G[h].add(v)
def spectrum():
    L=set()
    for r in range(len(G)):
        def back(v,d,S):
            if d>=3 and r in G[v]:L.add(d)
            for x in G[v]:
                if x>r and not S>>x&1:back(x,d+1,S|1<<x)
        back(r,1,1<<r)
    return L
assert spectrum()=={6,10}
assert len(set(owners))==7 and all(len(G[v])==2 for v in range(8))
print('Merged-owner C8 seed: exact actual simple cycle spectrum {6, 10}')
