from explore import *
x=(0,0,0,1)
def match(d,a):
  if (r:=diff(d,a)) is not None:return r
  return None
def triple(F,G,H,u,v,w,z):
 R=[]
 for a,b in product(set(diff(F,(u,v))),set(diff(G,(v,w)))):
  c=third(a,b)
  if c is None:continue
  left=diff(F,(u,v,a))
  mid1=diff(G,(v,w,b))
  if not [(aa,bb) for aa,bb,_,_ in meeting(F,G,v,u,w) if (aa,bb)==(a,b)]:continue
  for e,f in product(set(mid1),set(diff(H,(w,z)))):
   h=third(e,f)
   if h is None:continue
   if not [(aa,bb) for aa,bb,_,_ in meeting(G,H,w,v,z) if (aa,bb)==(e,f)]:continue
   mid=diff(mid1,(e,));right=diff(H,(w,z,f))
   X=left+mid+right+(c,h)
   V=X+(u,v,w,z)
   W=X+(u,z)
   assert len(V)==len(F)+len(G)+len(H)-4
   assert len(W)==len(F)+len(G)+len(H)-6
   if ok(V) and ok(W):R.append(((a,b),(e,f),bounds(V),bounds(W)))
 return R
for i in range(4):
 u,v,w,z=[x[(i+j)%4] for j in range(4)]
 sides=[tuple(sorted(e)) for e in ((u,v),(v,w),(w,z))]
 print('START',i,sides)
 for d0,d1,d2 in product((5,6,7), repeat=3):
  R=[]
  for F,G,H in product(cand(d0,sides[0]),cand(d1,sides[1]),cand(d2,sides[2])):
   S=triple(F,G,H,u,v,w,z)
   if S:R.append((''.join(map(str,F)),''.join(map(str,G)),''.join(map(str,H)),S))
  assert not R, (i,d0,d1,d2,R)
