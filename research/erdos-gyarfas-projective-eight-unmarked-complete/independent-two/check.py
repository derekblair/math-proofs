P=(4,8,16)
def hit(d,j):return any(2*d-j<=p<=3*d-2*j for p in P)
assert hit(9,5) and hit(10,6)
for h in (2,3):
 assert -4+2*((18-4*h)//2)+h*(h-1)==8
assert -4+2*7==10 and 7+3==10
for S in range(7):
 for R in range(5):
  a=2+2*S-2*R
  b=18-4*S-9*R
  assert not (b>=14 and a>=12)
  assert not (b>=10 and a>=10)
assert 12+2*2<17 and 4+2*(2+4)<20
assert 4+2*(2+3)-1==13 and 4+2*(2+2)-1==11
assert 4+2*(2+3)<17 and 4+2*2+2<14
print("T2: exact square, occupancy, contact and long-degree arithmetic passed")
