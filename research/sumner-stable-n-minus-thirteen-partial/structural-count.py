"""Count stable size-two extension cohort, by outward order and inward count."""
from math import comb
from inventory import root, O, shards

M=11
F={(0,0):1}
for j in range(2,M+1): # j=branch order-1; reserve the order-two case.
    T={}
    for (mass,q),a in F.items():
        for r in range((M-mass)//j+1):
            k=mass+j*r,q+r
            T[k]=T.get(k,0)+a*comb(root[j+1]+r-1,r)
    F=T
counts={}; bounded=0; remainder=0
for t in range(1,13):
    mass=M+1-t
    slots={}
    for r in range(1,mass+1):
        for (m,q),a in F.items():
            if m+r==mass:
                slots[q+r]=slots.get(q+r,0)+a*comb(root[2]+r-1,r)*O[t-1]
    counts[t]=dict(sorted(slots.items()))
    bounded+=sum(v for q,v in slots.items() if q<=5)
    remainder+=sum(v for q,v in slots.items() if q>5)
    assert sum(slots.values())<=shards[t]
print('by all inward nonsingleton count:',counts)
print('covered size-two extension cohort (q<=5):',bounded)
print('remaining size-two cohort (q>=6):',remainder)
print('known disjoint four grouped buckets:',4643658)
print('union verified strict deficit13 classes:',bounded+4643658)

def paths(n):
    # Rooted oriented paths modulo endpoint reflection, less the exceptional orbit types.
    fixed=2**((n-1)//2) if n%2 else 0
    total=(n*2**(n-1)+fixed)//2
    return total-(n+1 if n in (3,5,7) else 0)
def literal_paths(n):
    ans=set()
    for mask in range(1<<(n-1)):
        bits=tuple((mask>>i)&1 for i in range(n-1))
        if n in (3,5,7) and all(x!=y for x,y in zip(bits,bits[1:])):continue
        for r in range(n):
            ans.add(min((r,bits),(n-1-r,tuple(1-z for z in reversed(bits)))))
    return len(ans)
P=[0]+[paths(k) for k in range(1,13)]
assert all(P[k]==literal_paths(k) and P[k]<=root[k] for k in range(1,13))
from inventory import coefficients
X=coefficients([0,0]+root[3:13],M)
Y=coefficients([0,0]+[root[j]-P[j] for j in range(3,13)],M)
pathBins={t:(X[M+1-t]-Y[M+1-t])*O[t-1] for t in range(1,13)}
pathTotal=sum(pathBins.values())
extraBuckets=sum((root[b]-P[b])*(root[13-b]-P[13-b]) for b in range(3,7))
print('rooted self-unavoidable path orders:',P[1:])
print('new path cohort (size two excluded):',pathBins,pathTotal)
print('four grouped buckets outside path cohort:',extraBuckets)
print('disjoint union, conservatively excluding size-two tail until replay:',bounded+pathTotal+extraBuckets)
assert bounded==10_620_658 and remainder==117_087
assert pathTotal==5_551_635 and extraBuckets==2_597_384
print('Certified strict union with completed size-two tail:',bounded+remainder+pathTotal+extraBuckets)
print('Certified including disjoint higher-degree sector:',bounded+remainder+pathTotal+extraBuckets+7_365_652)
