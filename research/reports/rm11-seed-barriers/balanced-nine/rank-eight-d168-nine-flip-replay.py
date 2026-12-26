from itertools import product

def char(a,x):
    return (-1)**((a&x).bit_count()%2)

def H(v):
    return [sum(t*char(a,x) for x,t in enumerate(v)) for a in range(len(v))]

F={1,2,3,4,8,12,16,32,48}
W={a for a in range(256) if sum(char(a,x) for x in F)%3}
assert len(W)==144 and 0 not in W
assert {sum((a&c).bit_count()%2 for a in W) for c in F}=={56}
assert [i for i in range(1,10) if i*(19-i)>=56 and 171-i*(19-i)>=88]==[4,5,6]

def xor(xs):
    v=0
    for x in xs:
        v^=x
    return v

projected={0,1,2,4,6,8,16,24}
u=1
assert xor(projected)==u
assert {(x,x^u) for x in projected if x<x^u and x^u in projected}=={(0,1)}

for delta,j,k in product((-1,1),range(2),range(2)):
    T=delta*(4*(j+k)-2)
    sigma=delta*(-1)**(j+k)
    assert -6*T*sigma in {12,-36}
    assert 6*T*sigma not in {12,-4,-20,-36}

A=H([((6-2*x.bit_count()+1)%3)-1 for x in range(32)])
P={a for a,v in enumerate(A) if abs(v)==9}
assert P=={31} | {31^(1<<i) for i in range(5)}
assert 4*9==18+3*6
print("Nine-flip cut, forced XOR, sign table and peak-basis checks passed.")
