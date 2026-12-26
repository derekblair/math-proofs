from itertools import product
def zeros(xs,signs):
 return sum((xs[0]+sum(x*s for x,s in zip(xs[1:],ss)))%3==0
            for ss in product((-1,1),repeat=signs))
for x in product(range(3),repeat=3):
 assert zeros(x,2)==(4,0,2,1)[sum(v!=0 for v in x)]
for x in product(range(3),repeat=2):
 assert zeros(x,1)==(2,0,1)[sum(v!=0 for v in x)]
minima=[28,28,29]
weight_classes=[list(range(m,65,3)) for m in minima]
good={}
for t in product(*weight_classes):
 if sum(t)>88:continue
 for k0 in range(4):
  for k2 in range(7):
   for k3 in range(13):
    k1=64-k0-k2-k3
    zz=4*k0+2*k2+k3
    if k1>=0 and zz<=12 and k1+2*k2+3*k3==sum(t):
     good.setdefault(t,[]).append((k0,k1,k2,k3,zz))
assert good=={(28,28,29):[(0,53,1,10,12)],(28,28,32):[(0,52,0,12,12)],
 (28,31,29):[(0,52,0,12,12)],(31,28,29):[(0,52,0,12,12)]}
for a,b in good.items():print(a,b)
