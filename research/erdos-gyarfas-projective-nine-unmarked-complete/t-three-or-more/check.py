from itertools import combinations_with_replacement
P=(4,8,16)
def hit(d,j):return any(2*d-j<=p<=3*d-2*j for p in P)
for (d,j),(e,k) in combinations_with_replacement([(6,3),(7,5),(8,6),(8,7)],2):
 for s in (0,1):
  if j+k-1-s<=9:assert hit(d+e-3,j+k-2-s)
assert hit(12,8) and hit(9,5)
for d,cap in [(9,1),(10,3),(11,5)]:
 assert max(j for j in range(min(9,d)+1)
  if not hit(d,j) and any(1<=t<=min(j,3,d-j) and j-t<=6
  and all(not hit(d+r,j) for r in range(1,t+1)) for t in range(1,4)))==cap
B=lambda q,i,b,a=0,s=0,r=0:4+8*q+2*(i+b+a)-s-4*r
assert B(2,3,0)==26 and (26-21)//3==1
assert B(1,0,2,a=1)==18 and B(1,3,1)==20 and B(1,3,4)==26
assert B(1,3,2)==22 and B(1,3,3,s=1)==23
assert B(0,3,5,r=1)==16 and B(0,2,5,r=1)==14 and B(0,2,2,r=1)==8
assert B(0,0,6)==16 and B(0,0,3,s=4)==6
assert B(0,2,6)==B(0,0,8)==20 and B(0,0,6)==16
print("nine-unmarked T3: port/corner palettes and dual arithmetic controls pass")
