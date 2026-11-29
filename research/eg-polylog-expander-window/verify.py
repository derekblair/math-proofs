from itertools import combinations
from random import Random
for p in range(1,11):
    D=2**p
    mask=1
    for d in (2**i for i in range(1,p+1)):
        mask|=mask<<d
    for j in range(21):
        hi=(j+2)*D-2
        assert mask==sum(1<<k for k in range(0,hi+1,2))
        mask|=mask<<D
print('210 exact binary-increment and repeated-shift windows')
rng=Random(61974)
for rep in range(1200):
    D=2**rng.randrange(2,10);V=2*rng.randrange(1,5*D);j0=(V+2)//D
    A=2*rng.randrange(100*D,220*D)
    E=A
    W=[(E,E+(j0+2)*D-2)]
    enough=(2*A+2)//D+2
    for j in range(j0+1,enough+1):
        E+=2*rng.randrange(-V//2,V//2+1)
        W.append((E,E+(j+2)*D-2))
    assert all(max(a,c)<=min(b,d) for (a,b),(c,d) in zip(W,W[1:]))
    assert min(x for x,_ in W)<=A and max(y for _,y in W)>=2*A
print('1,200 exact overlapping prefix tapes, including nonmonotone baselines')
