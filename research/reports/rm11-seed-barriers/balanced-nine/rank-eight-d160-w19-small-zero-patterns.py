from itertools import combinations,product
def H(a):return [sum(t*(-1)**((y&x).bit_count()%2) for x,t in enumerate(a)) for y in range(len(a))]
B=set()
for r,s,b in [(3,6,(48,)),(4,6,(72,)),(4,7,(56,)),(5,6,(84,)),(5,7,(68,80,92,104)),(6,7,(86,))]:
    L=1<<r
    for E in combinations([x for x in range(L) if x.bit_count()>=2],s-r-1):
        for S in product((-1,1),repeat=len(E)):
            v=[0]*L;v[0]=1
            for i in range(r):v[1<<i]=1
            for x,f in zip(E,S):v[x]=f
            z=[x for x,t in enumerate(H(v)) if t%3==0]
            w=(128//L)*(L-len(z))
            if w in b: B.add((r,w,sum(1<<x for x in z)))
for r,w,z in sorted(B):print(r,w,z)
