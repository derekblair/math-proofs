#!/usr/bin/env python3
from collections import Counter, defaultdict
from itertools import combinations, product
from fractions import Fraction

target=(4,8,16,32)
def allowed(d,m):
    return not any(d+m<=k<=d+2*m for k in target)
F={(d,m) for d in range(5,8) for m in range(d+1) if allowed(d,m)}
P0,P1,P4,P5=(5,0),(5,1),(5,4),(5,5)
H0,H3,H4=(6,0),(6,3),(6,4)
B0,B2,B3,B4=(7,0),(7,2),(7,3),(7,4)
assert F=={P0,P1,P4,P5,H0,H3,H4,B0,B2,B3,B4}
def contacts(A,B):
    d,m=A;e,n=B
    return {a for a in range(3) if a<=min(m,n) and
            2-a<=min(d-m,e-n) and allowed(d+e-2,m+n-a)}
assert {x:contacts(P4,x) for x in F if contacts(P4,x)}=={B4:{1}}
assert {x:contacts(P5,x) for x in F if contacts(P5,x)}=={B4:{2}}
assert all(2 not in contacts(H3,x) for x in F)
assert {x for x in F if 1 in contacts(H3,x)}=={P1,B4}
assert {x for x in F if 2 in contacts(H4,x)}=={B4}
assert not contacts(H0,H3) and not contacts(P0,P0)
assert {x for x in F if x[0]<7 and contacts(H0,x)}=={P0,P1,H0}

def mm(w):
    return sum(a==b==1 for a,b in zip(w,w[1:]+w[:1]))
def slots(d,m):
    return [mm(w) for w in product((0,1),repeat=d) if sum(w)==m]
assert min(slots(5,4))>0 and min(slots(6,4))==2
assert min(slots(7,4))==1 and max(slots(7,4))==3

def adj(i,j,n=6):
    return (i-j)%n in (1,n-1)
hc=0
for n in range(4,7):
    for S in combinations(range(6),n):
        assert any(sum(adj(i,j) for i,j in combinations(T,2))==1
                   for T in combinations(S,3))
        hc+=1
assert hc==22
for P in combinations(range(6),2):
    assert sum(all(adj(i,j) for j in P) for i in range(6))<=1
assert 2*(9+9+(6+9)//3+6-1)==56
assert 2*(9+18+6-1)==64
assert 2*(9+18+6+1-1)==66
assert 2*6==12 and 2+4+4+3==13

T=[tuple(map(int,x)) for x in "012 013 024 035 045 125 134 145 234 235".split()]
edges=defaultdict(list)
link=defaultdict(lambda:defaultdict(set))
for q,t in enumerate(T):
    for p in combinations(t,2):
        edges[p].append(q)
    for c in t:
        a,b=[i for i in t if i!=c]
        link[c][a].add(b);link[c][b].add(a)
def reachable(G,x):
    seen={x}
    todo=[x]
    while todo:
        u=todo.pop()
        for v in G[u]:
            if v not in seen:
                seen.add(v);todo.append(v)
    return seen
assert len(edges)==15 and all(len(L)==2 for L in edges.values())
for l in link.values():
    assert len(l)==5 and all(len(L)==2 for L in l.values())
    assert len(reachable(l,min(l)))==5
assert 6-len(edges)+len(T)==1
G=defaultdict(set)
for a,b in edges.values():
    G[a].add(b);G[b].add(a)
assert len(reachable(G,0))==10 and set(map(len,G.values()))=={3}
assert all(set(t)&set(s) for t,s in combinations(T,2))
# Verify Petersen identity by a small exact isomorphism to KG(5,2).
K=list(combinations(range(5),2))
used=[False]*10
def iso(images):
    a=len(images)
    if a==10:return images
    for b in range(10):
        if used[b] or any(((i in G[a]) != (not(set(K[b])&set(K[j]))))
                          for i,j in enumerate(images)):
            continue
        used[b]=True
        ans=iso(images+[b])
        if ans:return ans
        used[b]=False
assert iso([])

def cycles8(G):
    for a in G:
        def dfs(path):
            if len(path)==8:
                if path[-1] in G[a] and path[1]<path[-1]:
                    yield tuple(path)
                return
            for b in G[path[-1]]:
                if b>a and b not in path:
                    yield from dfs(path+[b])
        yield from dfs([a])
base8=list(cycles8(G))
assert len(base8)==15

def truncation(M):
    Q=defaultdict(set)
    def add(a,b):
        Q[a].add(b);Q[b].add(a)
    for a in G:
        if a in M:
            for u,v in combinations(G[a],2):add((a,u),(a,v))
        for b in G[a]:
            add((a,b) if a in M else (a,-1),(b,a) if b in M else (b,-1))
    return Q

num=0
for MM in combinations(range(10),3):
    M=set(MM)
    assert all(allowed(8,len(M.intersection(c))) for c in base8)
    assert not all(allowed(5,sum(a in T[m] for m in M)) for a in range(6))
    Q=truncation(M)
    assert len(Q)==16 and set(map(len,Q.values()))=={3}
    assert next(cycles8(Q),None)
    num+=1
assert num==120
print(f"PASS 11 face palettes; exact contact/slot bounds; {hc} six-seat masks; "
      f"Petersen {len(base8)} core 8-cycles, {num} three-mark truncations")
