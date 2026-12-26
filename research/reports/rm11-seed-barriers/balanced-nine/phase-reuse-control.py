from random import Random
from functools import reduce
from operator import xor
R=Random(928803)
def walsh(a):
    a=a[:]
    for bit in range(7):
        d=1<<bit
        for y in range(128):
            if y&d:
                x=y^d
                a[x],a[y]=a[x]+a[y],a[x]-a[y]
    return a
def algebraic(values):
    z=values[:]
    for bit in range(7):
        d=1<<bit
        for y in range(128):
            if y&d: z[y]^=z[y^d]
    return z
for _ in range(2400):
    a=[0]*128
    for i in R.sample(range(128),R.randint(1,23)):
        a[i]=R.choice((-3,-2,-1,1,2,3))
    odd_xor=reduce(xor,(i for i in range(128) if a[i]%2),0)
    a[odd_xor]+=1
    a[0]+=(2-sum(a))%4
    w=walsh(a)
    assert all(v%4==2 for v in w)
    phase=[int(v%8==2) for v in w]
    q=algebraic(phase)
    assert all(not q[i] for i in range(128) if i.bit_count()>2)
    low=[(i,q[i]) for i in range(128) if i.bit_count()<=2 and q[i]]
    for i in range(128):
        assert phase[i]==sum(1 for j,_ in low if j&i==j)%2
    y=R.choice([i for i in range(128) if i.bit_count()>2])
    phase[y]^=1
    assert any(algebraic(phase)[i] for i in range(128) if i.bit_count()>2)
print('terminal 2400 exact weighted Walsh controls and 2400 cubic-or-higher negative controls')
