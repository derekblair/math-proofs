from itertools import combinations_with_replacement
def hit(d,j):
 return any(2*d-j<=p<=3*d-2*j for p in (4,8,16))
short=[(6,3),(7,5),(8,6),(8,7)]
C=0
for (d,j),(e,k) in combinations_with_replacement(short,2):
 for s in (0,1):
  if j+k-1-s>8:continue
  assert hit(d+e-3,j+k-2-s)
  C+=1
assert all(hit(10,j) for j in range(4,8))
assert hit(11,8) and not hit(10,8)
assert [j for j in range(9) if not hit(9,j) and not hit(10,j)]==[0,1,8]
assert 6*3+1==19 and 2*(19-10)>3*5
for h4,h5 in [(h,0) for h in range(1,5)]+[(h,1) for h in range(3)]:
 h=h4+h5
 for S in range(8):
  for R in range(5):
   V=21-4*h4-5*h5-3*S-5*R
   if V>=0:assert -12+2*(V//2)-S-4*R+2+h*(h-1)<7
for h in range(4):
 maxrhs=-99; heptagon_rhs=-99
 for S in range(5):
  V=(12-2*h if h<3 else 4)-3*S
  if V>=0:
   rhs=-4+2*(V//2)-S+2+h*(h-1)
   maxrhs=max(maxrhs,rhs)
   if S:heptagon_rhs=max(heptagon_rhs,rhs)
 assert maxrhs==[10,8,8,8][h]
 assert heptagon_rhs==[5,3,3,3][h]
assert 4+2+2==8<14
print('T=1: feasible short-pair/overlap cases at X checked',C)
print('Q=0,1,2: exact occupancy and dual bounds pass')
