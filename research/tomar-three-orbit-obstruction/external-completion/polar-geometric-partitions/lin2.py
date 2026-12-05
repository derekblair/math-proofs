exec(open('orbit.py').read().split('G=[reflect(r) for r in PP]')[0])
from itertools import combinations
E=[e for e in combinations(range(117),2) if B(P[e[0]],P[e[1]])]
I={e:i for i,e in enumerate(E)}
basis={}
for C0 in C:
    m=sum(1<<I[e] for e in combinations(C0,2))
    while m:
        h=m.bit_length()-1
        if h not in basis:basis[h]=m;break
        m^=basis[h]
m=(1<<len(E))-1
while m:
    h=m.bit_length()-1
    if h not in basis:break
    m^=basis[h]
print('GF2 rank',len(basis),'target in span',not m,'edges',len(E))
