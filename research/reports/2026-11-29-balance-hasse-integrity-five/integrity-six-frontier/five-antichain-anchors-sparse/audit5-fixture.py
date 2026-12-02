from check import *
import sys
M=20
t,s=next((t,s) for t,s in (tuple(map(int,l.split())) for l in open(sys.argv[1])) if s.bit_count()==10)
out=list(bits(t))+list(bits(s)); pred=[0]*20
for j,A in enumerate(out,5):
 if j<10:pred[j]=A
 else:
  for a in bits(A):pred[a]|=1<<j
def total(p):
 @cache
 def f(mask):
  if not mask:return 1
  return sum(f(mask^(1<<i)) for i in bits(mask) if not mask&p[i])
 return f((1<<20)-1)
z=total(pred)
for a,b in combinations(range(5),2):
 p=pred.copy();p[b]|=1<<a
 w=total(p)
 if z<=3*w<=2*z:
  print('maximum-order fixture',t,s,a,b,w,z)
  break
else:raise AssertionError
