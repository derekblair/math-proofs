"""Standard-library direct graph verification; D=8, R=8."""
from collections import deque

def add(G,a,b):
    assert a != b and b not in G[a]
    G[a].add(b); G[b].add(a)

def extend(G,n):
    a=len(G); G.extend(set() for _ in range(n)); return list(range(a,a+n))
def path(G,a,b,length):
    L=[a]+extend(G,length-1)+[b]
    for x,y in zip(L,L[1:]): add(G,x,y)
    return L
def foster():
    G=[set() for _ in range(90)]; steps=(17,-9,37,-37,9,-17)
    for i in range(90): add(G,i,(i+1)%90)
    for i in range(90):
        j=(i+steps[i%6])%90
        if i<j: add(G,i,j)
    assert set(map(len,G))=={3}
    return G
def transplant(G,H):
    z=len(G); G.extend({y+z for y in neighbors} for neighbors in H)
    return z
def visited(G, omit=-1):
    a=0 if omit else 1
    S={a}; Q=deque([a])
    while Q:
        v=Q.popleft()
        for w in G[v]-S-{omit}: S.add(w); Q.append(w)
    return len(S)
def distances(G,a,b,r):
    vals=set()
    def dfs(v,seen,length):
        if v==b: vals.add(length); return
        if length==r: return
        for w in G[v]-seen: dfs(w,seen|{w},length+1)
    dfs(a,{a},0); return vals
def has_cycle(G,k):
    for x in range(len(G)):
        def dfs(v,seen,length):
            if length==k-1: return x in G[v]
            return any(dfs(w,seen|{w},length+1) for w in G[v]-seen if w>x)
        if dfs(x,{x},0): return True
    return False
def no_three_core(G, removed):
    d=list(map(len,G)); Q=deque([removed])
    while Q:
        v=Q.popleft()
        if d[v]<0: continue
        d[v]=-1
        for w in G[v]:
            if d[w]>=0:
                d[w]-=1
                if d[w]<3: Q.append(w)
    return max(d)==-1

D=8; R=8; K=foster(); assert all(not has_cycle(K,k) for k in (4,8))
A=[set(),set()]
P=path(A,0,1,D-1)
path(A,0,1,D)
path(A,P[1],P[3],10)
stubs=[i for i in range(2,len(A)) if len(A[i])==2]
assert len(stubs)%2==0
for p,q in zip(stubs[::2],stubs[1::2]):
    z=transplant(A,K)
    A[z].remove(z+1); A[z+1].remove(z)
    add(A,p,z); add(A,q,z+1)
assert [i for i,S in enumerate(A) if len(S)!=3]==[0,1]
assert all(visited(A,i)==len(A)-1 for i in range(len(A)))
assert distances(A,0,1,R)=={D-1,D}
H=[]; transplant(H,A); z=transplant(H,A); c=len(H); extend(H,1)
for v in (0,1,z,z+1): add(H,c,v)
assert [i for i in range(len(H)) if visited(H,i)<len(H)-1]==[c]
assert all(no_three_core(H,i) for i in range(len(H)))
assert all(not has_cycle(H,k) for k in (4,8))
join=[s.copy() for s in A]; add(join,0,1)
assert has_cycle(join,D)
merge=[{(0 if w==1 else w) for w in s} for s in A]
merge[0]|=merge[1]; merge[1]=set()
assert len(merge[0])==4 and has_cycle(merge,D)
seam=[]; transplant(seam,A); z=transplant(seam,A)
add(seam,0,z); add(seam,1,z+1)
assert has_cycle(seam,2*D)
print(f'|A|={len(A)}, |H|={len(H)}, P[1,{R}]={sorted(distances(A,0,1,R))}, unique cut c, critical, C4/C8 absent; closures D/D/2D present')

def finish(G,L):
    stubs=[i for i in range(2,len(G)) if len(G[i])==2]
    if len(stubs)%2:
        path(G,stubs[0],stubs[-1],L)
    stubs=[i for i in range(2,len(G)) if len(G[i])==2]
    for p,q in zip(stubs[::2],stubs[1::2]):
        z=transplant(G,K); G[z].remove(z+1); G[z+1].remove(z)
        add(G,p,z); add(G,q,z+1)
    assert [i for i,S in enumerate(G) if len(S)!=3]==[0,1]
    assert all(visited(G,i)==len(G)-1 for i in range(len(G)))
    return G

S=[set(),set()]; path(S,0,1,3); path(S,0,1,4); finish(S,14)
T=[set(),set()]; path(T,0,1,7)
M=path(T,0,1,8); path(T,M[3],M[4],5); finish(T,14)
assert distances(S,0,1,12)=={3,4}
assert distances(T,0,1,12)=={7,8,12}

G=[]; transplant(G,S); z=transplant(G,T); add(G,0,z); add(G,1,z+1)
assert set(map(len,G))=={3}
assert all(visited(G,i)==len(G)-1 for i in range(len(G)))
assert not has_cycle(G,4) and not has_cycle(G,8)

def contract(G,a,b):
    assert b in G[a]
    for w in G[b]-{a}:
        assert w not in G[a]
        G[w].remove(b); G[w].add(a); G[a].add(w)
    G[a].remove(b); G[b].clear()

G1=[s.copy() for s in G]; contract(G1,0,z); assert has_cycle(G1,16)
G2=[s.copy() for s in G1]; contract(G2,1,z+1); assert has_cycle(G2,16)
print(f'two-cut shores {len(S)}/{len(T)}, P/Q rooted spectra literal through 12, cubic and biconnected, C4/C8 absent, each seam contraction C16 present')
def path_of_length(G,a,b,k):
    def go(P):
        v=P[-1]
        if v==b: return P if len(P)==k+1 else None
        if len(P)==k+1: return None
        for w in G[v]-set(P):
            ans=go(P+[w])
            if ans is not None: return ans
    return go([a])

def check_cyclic(G,V,k):
    return len(V)==len(set(V))==k and all(b in G[a] for a,b in zip(V,V[1:]+V[:1]))
p3=path_of_length(S,0,1,3); p4=path_of_length(S,0,1,4)
q12=[z+x for x in reversed(path_of_length(T,0,1,12))]
assert check_cyclic(G,p3+q12,17) and check_cyclic(G,p4+q12,18)
assert check_cyclic(G1,p3+q12[:-1],16)
assert check_cyclic(G2,p4+q12[1:-1],16)
assert 14 not in {i+j for i in distances(S,0,1,14) for j in distances(T,0,1,14)}
print('explicit seam-using 17→16 and 18→16 witnesses, no seam-using C16 before contraction')
