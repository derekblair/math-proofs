from itertools import product
W=0
for a,b in product(range(3),repeat=2):
 for p0,p1,p2,e in product(range(3),repeat=4):
  P=[p0,p1,p2]
  if e==p0:continue
  H=[[0]*3 for _ in range(3)]
  for u,v in product(range(3),repeat=2):
   if (u,v)==(a,b):
    h=[1,1,1];h[e]=0
   else:
    h=[1,1,1];h[(P[(u-a)%3]+2*(v-b))%3]=2
   for row,shift in enumerate((0,u,v)):
    for color,t in enumerate(h): H[row][(color-shift)%3]+=t
  assert all(sorted(row)==[11,11,12] for row in H)
  W+=1
assert W==486
print('prefix phase tuples',W,'all three profiles',11,11,12)
