from itertools import product
from collections import Counter
checked=Counter();minimum={}
for K in range(3):
 b=int(K==1)
 for p2,p3 in product(range(11),repeat=2):
  if (18+K)-2*p2-3*p3<0:continue
  for R in range(p2+1):
   for z in range((2 if K==2 else 2*K)+1):
    lower=48-2*K-R-2*z+(z if K==2 else 0)
    upper=36+2*K+b-2*p2-6*p3
    assert lower>upper,(K,p2,p3,R,z)
    checked[K]+=1
    minimum[K]=min(minimum.get(K,1000),lower-upper)
assert minimum=={0:12,1:3,2:2}
print(dict(checked),minimum)
