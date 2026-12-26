def fieldmul(a,b,R,poly):
 c=0
 while b:
  if b&1:c^=a
  b>>=1
  a<<=1
  if a&(1<<R):a^=poly
 return c

def rank(rows):
 basis={}
 for row in rows:
  while row:
   h=row.bit_length()-1
   if h not in basis:
    basis[h]=row
    break
   row^=basis[h]
 return len(basis)

for R,poly in [(2,7),(3,11),(4,19),(5,37),(6,67)]:
 M=lambda a,b:fieldmul(a,b,R,poly)
 def tr(a):
  t=0
  for _ in range(R):
   t^=a
   a=M(a,a)
  assert t in (0,1)
  return t
 for alpha in range(1,1<<R):
  assert len({M(alpha,b) for b in range(1<<R)})==1<<R
  B=[sum(tr(M(alpha,M(1<<i,1<<j)))<<j for j in range(R)) for i in range(R)]
  assert rank(B)==R
  assert rank([x<<R for x in B]+B)==2*R
 print("TRACE-POLAR",R,(1<<R)-1,2*R)
