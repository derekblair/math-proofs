"""Exhaustive labeled seven-vertex fixture; no dependencies."""
from itertools import combinations, permutations
V=tuple(range(7));ports=tuple(range(5))
E={tuple(sorted((u,v))) for u in (5,6) for v in (0,1,2)}|{(3,4),(3,6),(4,6)}
assert all(sum(v in e for e in E)%2 == int(v not in ports) for v in V)
def forests(ends):
 vals={}
 for edges in combinations(E,len(V)-len(ends)//2):
  N=[[] for _ in V]
  for a,b in edges:N[a].append(b);N[b].append(a)
  if any(len(N[x])!=(1 if x in ends else 2) for x in V):continue
  seen=set();pair=[]
  for x in V:
   if x in seen:continue
   C={x};q=[x]
   for y in q:
    for z in N[y]:
     if z not in C:C.add(z);q.append(z)
   p=tuple(sorted(C&ends))
   if len(p)!=2:break
   pair.append(p);seen.update(C)
  else:
   p=tuple(sorted(pair));vals[p]=vals.get(p,0)+1
 return vals
assert all(forests(set(ab))=={} for ab in combinations(ports,2))
assert sorted(forests({0,1,2,4}).values()) == [1,1,1]
def hc(N,E):
 adj=[set() for _ in range(N)]
 for a,b in E:adj[a].add(b);adj[b].add(a)
 def f(x,left,second):
  if not left:return int(0 in adj[x] and second<x)
  return sum(f(y,left-{y},second)for y in adj[x]&left)
 return sum(f(y,set(range(1,N))-{y},y)for y in adj[0])
for o in permutations(ports):
 ed=E|{(i,7+i)for i in ports}|{tuple(sorted((7+a,7+b)))for a,b in zip(o,o[1:]+o[:1])}
 pred=0
 for i,j in enumerate(o):
  ext=tuple(sorted((tuple(sorted((o[i-1],o[(i+1)%5]))),tuple(sorted((o[(i+2)%5],o[(i+3)%5]))))))
  pred+=sum(z for p,z in forests(set(ports)-{j}).items() if p!=ext)
 assert pred==hc(12,ed) and pred%2==0
print("13 sharpness counts and all 120 tester orders verified")
