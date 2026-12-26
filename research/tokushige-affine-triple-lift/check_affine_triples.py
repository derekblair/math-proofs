from itertools import permutations, product

def literal(cols):
    return next((w for w in permutations(range(3)) if all(
        len({(w[t]-row[t]) % 3 for t in range(3)}) == 3 for row in zip(*cols))), None)

def affine(cols):
    for i,j,l in permutations(range(3)):
        if all((y-x)%3 in (0,1) and (z-x)%3 == 2*((y-x)%3)
               for x,y,z in zip(cols[i],cols[j],cols[l])):
            return True
    return False

def unit(w,i):
    return tuple(int(j==i) for j in range(w))

D = tuple((0,)+x for x in product(range(3),repeat=3))
num = 0
for cols in product(D,repeat=3):
    assert affine(cols) == (literal(cols) is not None)
    num += int(affine(cols))
assert not affine(((0,0,0),(0,1,2),(0,2,1)))
print(f"all {len(D)**3} normalized triples checked; {num} accepted; mixed direction rejected")

for k in (1,2,10,11,30,100):
    n=3*k+1
    w=[]
    cols=[]
    for i in range(2,k+2):
        group=tuple(tuple(int(j==i)+t*int(j==1) for j in range(n)) for t in range(3))
        fill=literal(group)
        assert fill is not None
        w.extend(fill); cols.extend(group)
    cols.append((0,)*n); w.append(0)
    assert len(set(cols))==n
    for i,row in enumerate(zip(*cols),start=1):
        c=[0,0,0]
        for choice,z in zip(w,row):
            c[(choice-z)%3]+=1
        assert all(k+1-i<=x<=k+i for x in c)
    cap=[(0,)*n]+[unit(n,i) for i in range(1,n)]
    # Each column other than zero has a private nonzero coordinate.
    assert len(set(cap))==n and all(sum(col)==1 for col in cap[1:])
    if k<=11:
        assert all(literal((cap[i],cap[j],cap[l])) is None
                   for i in range(n) for j in range(i+1,n) for l in range(j+1,n))
    print(f"n={n}: distinct-column construction satisfies all bands; separate cap control")
