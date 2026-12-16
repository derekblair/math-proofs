from itertools import product
C=(1,2,3);n=0
for a,b,c in product(range(3),repeat=3):
 if a+b+c==0:continue
 steps=a+b+c+2;i=a+1;j=a+b+2
 for s,t in product(C,repeat=2):
  good=False
  for v in product(C,repeat=steps-1):
   w=(s,*v,t)
   if all(u!=z for u,z in zip(w,w[1:])) and (w[i-1]^w[i])!=(w[j-1]^w[j]):
    good=True;break
  assert good
  n+=1
assert n==234
print('234 boundary/gap cases verified by full trunk-walk enumeration')
