from collections import defaultdict
from residue41_compact import B, OUTER_PHASE

def bit(x,j):
 h,r=divmod(j,B)
 return (x+h+OUTER_PHASE[r])&1
L=-99 # a formal column label of odd parity
G=defaultdict(set)
def add(u,v):G[u].add(v);G[v].add(u)
for j in range(2*B,4*B):
 for x in (L,*range(-B-2,0)):
  add((0,x,j),(1,x,j))
  if j%2==0:add((1,x,j),(1,x,j+1))
 for x in range(-B-2,-1):
  if bit(x,j):add((0,x,j),(0,x+1,j))
 if bit(L,j):add((0,L,j),(0,-B-2,j))
for j in range(2*B,5*B):
 if bit(-1,j):add((0,-1,j),(0,L,j-B))
a={(0,L,j-B) for j in range(2*B,3*B) if bit(-1,j)}
b={(0,-1,j) for j in range(4*B,5*B) if bit(-1,j)}
assert len(a)==len(b)
assert all(len(z)==(1 if x in a|b else 2) for x,z in G.items())
used=set()
pairs=[]
for x in sorted(a):
 prev=None;u=x
 while True:
  assert u not in used;used.add(u)
  nxt=G[u]-{prev}
  if not nxt:break
  (v,)=nxt
  prev,u=u,v
 assert u==(0,-1,x[2]+3*B),(x,u)
 pairs.append((x[2],u[2]))
assert used==set(G)
print(len(G),len(pairs),pairs)
