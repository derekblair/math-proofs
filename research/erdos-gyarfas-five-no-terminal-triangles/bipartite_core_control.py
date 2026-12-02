from itertools import combinations

def add(G,u,v):
    G.setdefault(u,set()).add(v); G.setdefault(v,set()).add(u)

def direct_paths(G,s,t):
    def go(u,P):
        if u==t:yield P;return
        for v in G[u]:
            if v not in P:yield from go(v,(*P,v))
    return go(s,(s,))

def c4(G):
    return any(len(G[x]&G[y])>=2 for x,y in combinations(G,2))

# Direct independent seam/deficit controls on tiny bipartite blocks.
checked=0
for nleft in (2,3):
 for nright in (2,3):
  E=[(x,y) for x in range(nleft) for y in range(nleft,nleft+nright)]
  for mask in range(1<<len(E)):
   G={i:set() for i in range(nleft+nright)}
   for j,(u,v) in enumerate(E):
    if mask>>j&1:add(G,u,v)
   for k in range(2,len(G)):
    for seq in combinations(G,k):
     X=set(seq);B=set().union(*(G[x] for x in X))-X
     if len(B)>3 or any(len(G[x])<3 for x in X):continue
     K=X|{v for v in B if len(G[v]&X)>=2}
     assert sum(max(0,3-len(G[v]&K)) for v in K)<=len(B)
     checked+=1
assert checked

# Literal obstruction to the heuristic that bipartite C4-free
# nonplanarity with four degree-two roots suffices for linkage.
# Parent graph is C6; attach two Heawood copies at nonroots 2 and 5.
G={}
for i in range(6):add(G,i,(i+1)%6)
for r,base in ((2,6),(5,21)):
    P=[r,*range(base,base+6)]
    L=list(range(base+6,base+13))
    for i,q in enumerate(L):
        for d in (0,1,3):add(G,P[(i+d)%7],q)
assert set(v for v in G if len(G[v])==2)=={0,1,3,4}
assert not c4(G)
color={0:0}; todo=[0]
while todo:
 v=todo.pop()
 for u in G[v]:
  if u in color:assert color[u]!=color[v]
  else:color[u]=1-color[v];todo.append(u)
assert len(color)==len(G)
P=list(direct_paths(G,0,3)); R=list(direct_paths(G,1,4))
assert P and R and all(set(x)&set(y) for x in P for y in R)
# Check it is explicitly NOT an all-dyadic-free control: the first block has C8.
def find8(o,u,P):
 if len(P)==8:return o in G[u]
 return any(find8(o,v,(*P,v)) for v in G[u] if v not in P)
assert any(find8(i,i,(i,)) for i in G)
print(f'seam trimming: {checked} exact local controls')
print('literal nonplanar bipartite C4-free four-low no-linkage obstruction has C8 (not a theorem counterexample)')
