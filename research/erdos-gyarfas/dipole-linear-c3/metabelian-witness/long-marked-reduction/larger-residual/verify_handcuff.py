"""Independent exact checker; no search, no non-stdlib imports."""
import json
from pathlib import Path
COUNTS={2:0,10:0}
W='012012'
K=[(19,7,1),(4,0,5),(4,1,5),(5,3,4),(10,2,2),(7,2,3),(21,4,1),(11,2,2),(11,3,2),(8,2,3),(12,5,2)]
assert all(a*d>=19 and 0<=b<a for a,b,d in K)
data=json.loads(Path(__file__).with_name('HANDCUFF.json').read_text())
assert [tuple(row[0]) for row in data]==K
for (a,b,d),first,rows in data:
 def quot(p):
  shore,x,y=p
  return shore,(x-b*(y//d))%a,y%d
 def flow(shore,x,y,tape):
  P=[(shore,x,y)]
  for c in tape:
   assert c in '012'
   x+=(1-2*shore)*(c=='1');y+=(1-2*shore)*(c=='2')
   shore^=1
   P.append((shore,x,y))
  return P
 def hexagon(p):
  C=flow(0,*p,W)
  assert C[0]==C[-1] and len({quot(u) for u in C[:-1]})==6
  return C[:-1]
 def residue(p):return quot((0,*p))[1:]
 def contour(hexes):
  assert len(hexes)==len({residue(p) for p in hexes})==4
  e={}
  for p in hexes:
   H=hexagon(p)
   for u,v in zip(H,H[1:]+H[:1]):
    k=tuple(sorted((u,v)));e[k]=e.get(k,0)+(1 if k==(u,v) else -1)
  D={}
  for (u,v),c in e.items():
   if c==0:continue
   assert abs(c)==1
   if c<0:u,v=v,u
   assert u not in D
   D[u]=v
  assert len(D)==16 and len(set(D.values()))==16 and D.keys()==set(D.values())
  s=next(iter(D));p=s;U=[]
  for _ in range(16):U.append(quot(p));p=D[p]
  assert p==s and len(set(U))==16
 contour(first)
 assert len(rows)==4
 for p,(other,bridges) in zip(first,rows):
  contour(other)
  assert len(bridges)==4
  P=hexagon(residue(p));X={quot(u) for u in P}
  for q,(i,w) in zip(other,bridges):
   Y={quot(u) for u in hexagon(residue(q))}
   assert not X&Y and 0<=i<6 and len(w) in COUNTS
   B=flow(*P[i],w);Z={quot(u) for u in B[1:-1]}
   assert quot(B[-1]) in Y and not Z&(X|Y) and len(Z)==len(B)-2
   COUNTS[len(w)]+=1
 print((a,b,d),'PASS: 5 contours, 16 handcuffs')
assert sum(COUNTS.values())==176
print('all checks PASS; bridge lengths',COUNTS)
