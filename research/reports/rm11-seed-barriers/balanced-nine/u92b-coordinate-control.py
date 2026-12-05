def dot(x,y):return (x&y).bit_count()&1
basis=(6,66,1,2,8,16,32)
A={0,1,2,4,8,16,32,57,64,71}
def back(x):
 t=0
 for i,b in enumerate(basis):
  if x>>i&1:t^=b
 return t
assert set(map(back,range(128)))==set(range(128))
assert {back(x) for x in (0,4,8,9,10,15,16,32,64,116)}==A
assert back(116)==57
Q=[set() for _ in range(4)]
for y in range(128):
 if sum((1-2*(x==57))*(1-2*dot(x,y)) for x in A)%3==0:
  q=sum(dot(y,b)<<i for i,b in enumerate(basis));Q[q&3].add(q>>2)
H={1,2,6,10,18,31}
J={1,12,14,20,22,24,26,28,30,31}
assert Q==[H,J,J,{x^2 for x in J}]
assert 128-sum(map(len,Q))==92
print('second u92 coordinate control: principal target of size six; three size-ten targets, fourth shifted by 2')
