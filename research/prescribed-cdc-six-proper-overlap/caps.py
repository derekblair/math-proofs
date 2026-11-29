"""Direct palette and direct graph cut control for three replacement caps."""
from itertools import product

def colors(t,c):
 if isinstance(t,int):return {c<<(2*t)}
 a,b=t;other=[i for i in (1,2,3) if i!=c]
 return {u^v for x,y in [other,other[::-1]] for u in colors(a,x) for v in colors(b,y)}

def mincut(T,j):
 leaf=0;inside=0;edges=[]
 def des(t):
  nonlocal inside
  if isinstance(t,int):return ('label',t)
  i=('inner',inside);inside+=1
  for a in t:edges.append((i,des(a)))
  return i
 edges.append((('virtual',0),des(T)))
 def s(v,assignment):
  if v[0]=='virtual':return 0
  if v[0]=='label':return int(v[1]==j)
  return assignment[v[1]]
 return min(sum(s(a,p)!=s(b,p) for a,b in edges) for p in product((0,1),repeat=inside))
H=(1,0)
C=[(H,{2,3},(1,1)),((H,1),{0,2,3},(1,2)),((H,0),{1,2,3},(2,1))]
for t,profile,c in C:
 assert {v>>2&3 for v in colors(t,1)}==profile
 assert (mincut(t,0),mincut(t,1))==c
 print(t,sorted(profile),c)
