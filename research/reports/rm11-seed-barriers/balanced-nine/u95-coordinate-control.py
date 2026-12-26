def dot(x,y):return (x&y).bit_count()&1
basis=(6,10,1,2,16,32,64)
A={0,1,2,4,8,16,30,32,33,64}
def back(x):
  t=0
  for j,b in enumerate(basis):
    if x>>j&1:t^=b
  return t
assert set(map(back,range(128)))==set(range(128))
assert {back(x) for x in (0,4,8,9,10,16,27,32,36,64)}==A
assert back(36)==33
Q=[set() for _ in range(4)]
for y in range(128):
  if sum((1-2*(s==33))*(1-2*dot(y,s)) for s in A)%3==0:
    z=sum(dot(y,b)<<i for i,b in enumerate(basis))
    Q[z&3].add(z>>2)
H={2,3,6,7,10,13,14,16,17,24,27,31}
J={6,7,9,11,13,14,31}
assert Q==[H,J,J,{x^2 for x in J}]
assert 128-sum(map(len,Q))==95
print('u95 coordinate control: principal target of size twelve; three size-seven targets, fourth shifted by 2')
