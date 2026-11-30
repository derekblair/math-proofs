from explore import *
x=(0,0,0,1)
def glues(a,b):
  for q in combinations_with_replacement(sorted(set(a)),2):
    A=diff(a,q)
    if A is None:continue
    for r in product(sorted(set(b)),repeat=2):
      B=diff(b,r)
      if B is None:continue
      ts=tuple(third(q[i],r[i]) for i in range(2))
      if None in ts:continue
      yield q,r,A,B,ts

def three(F,G,H,u,v,w,z):
    L=[]
    for a,b,_,_ in meeting(F,G,v,u,w):
      c=third(a,b)
      left=diff(F,(u,v,a))
      ml=diff(G,(v,w,b))
      for e,f,_,_ in meeting(G,H,w,v,z):
        h=third(e,f)
        mid=diff(ml,(e,))
        if mid is None:continue
        right=diff(H,(w,z,f))
        for qa,qb,al,ar,ts in glues(left,right):
          P=diff(F,qa)+diff(H,qb)+ts
          if not ok(P):continue
          Q=diff(F,(u,v)+qa)+diff(H,(w,z)+qb)+ts+x
          if not ok(Q):continue
          V=al+mid+ar+(c,h)+ts+(u,v,w,z)
          W=al+mid+ar+(c,h)+ts+(u,z)
          if ok(V) and ok(W):L.append((qa,qb,ts,bounds(P),bounds(Q),bounds(V),bounds(W)))
    return L
for only in ((6,7),(5,6,7)):
 aggregate=0
 for i in range(4):
  u,v,w,z=[x[(i+j)%4] for j in range(4)]
  sides=[tuple(sorted(e)) for e in ((u,v),(v,w),(w,z))]
  found=[]
  for d0,d1,d2 in product(only,repeat=3):
   for F,G,H in product(cand(d0,sides[0]),cand(d1,sides[1]),cand(d2,sides[2])):
    out=three(F,G,H,u,v,w,z)
    if out:found.append(((d0,d1,d2),F,G,H,out))
  print('only',only,'start',i,'survivor count',len(found))
  aggregate+=len(found)
  for row in found[:3]:print(row)
 assert aggregate==0
 print('total',only,aggregate)
