from itertools import product

def match(A,B,q):
 banned=[set().union(*(B[i] for i in range(len(A)) if a in A[i])) for a in range(q)]
 image={}
 def aug(a,seen):
  for b in range(q):
   if b in seen or b in banned[a]: continue
   seen.add(b)
   if b not in image or aug(image[b],seen):
    image[b]=a
    return True
  return False
 return sum(aug(a,set()) for a in range(q))

for t in range(1,5):
 q=20-t
 possible=[(s,u) for s,u in product(range(1,q+1),repeat=2) if s+u>=q+1 and max(s,u)<=3*t and s*u<=9*t]
 assert not possible,(t,possible)
q=15
possible=[(s,u) for s,u in product(range(1,15),repeat=2)
          if s+u==q+1 and s*u<=45
          and s*((u+2)//3)<=15 and u*((s+2)//3)<=15]
assert possible==[(2,14),(3,13),(13,3),(14,2)],possible
assert not any(s>=4 and u>=4 for s,u in possible)
A=[{0,1,2+i} for i in range(5)]
B=[{0,1,2},{3,4,5},{6,7,8},{9,10,11},{11,12,13}]
assert set.intersection(*A)=={0,1}
assert len(set.union(*B))==14
assert match(A,B,q)==14
print('STRONG-20-CUT-ARITHMETIC-PASS: no t<=4 obstruction; t=5 2/14 or 3/13 only; frozen split-marker matching obstruction realized')
