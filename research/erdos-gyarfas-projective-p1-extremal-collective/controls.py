from local import *
R=set(face_edge(P[1],0,0,0,0,high=7))
assert R=={A,P[0],P[1],(0,)*6,(0,)*7}
X=[]
for d in (4,5,6,7):
 for F in H[d]:
  if diff(F,(0,1,0)) is None:continue
  if ok(diff(F,(0,1))+P[1]) and ok(diff(F,(1,))+(0,)*5):X.append(F)
assert X==[P[1],(0,0,0,1,1,1),(0,0,0,0,0,1,1),(0,0,0,1,3,3,3)]
print('ordinary P1 adjacency low tags',sorted(R))
print('marked double contact low tags',X)
