"""Independent integer/congruence truth check on both zero- and two-hole rows."""
from random import Random
from pathlib import Path
rng=Random(1371)
for line in Path('representatives.txt').read_text().splitlines()[::13]:
    support=line.split(':')[0]
    H=set(map(int,support.split()))
    NS=[[x^(1<<j) for j in range(8)] for x in range(256)]
    Q=[len(H.intersection(L)) for L in NS]
    for _ in range(2):
        B=[0 if x in H else rng.randrange(2) for x in range(256)]
        f=[0 if x in H else 1-2*B[x] for x in range(256)]
        t=[0 if x in H else 2+Q[x]%2 if Q[x]%2 else 2+2*rng.randrange(2) for x in range(256)]
        t[5]=1
        for x,N in enumerate(NS):
            A=[(-1)**((x&((1<<j)-1)).bit_count()%2) for j in range(8)]
            occneg=sum(s==-1 and y not in H for y,s in zip(N,A))
            rhs=(int(Q[x] in (1,2))+((t[x]>>1)&1)+occneg)%2
            lhs=(Q[x]*B[x]+sum(B[y] for y in N))%2
            actual=sum(s*f[y] for y,s in zip(N,A))-t[x]*f[x]
            assert (lhs==rhs)==(actual%4==0)
            invlhs=sum((Q[y]%2)*B[y] for y in N)%2
            invrhs=(sum(Q[y]%2 for y in N)//2+sum((t[y]>>1)&1 for y in N)+sum(Q[y]%2 for y,s in zip(N,A) if s==-1))%2
            inv=sum(s*t[y]*f[y] for y,s in zip(N,A))
            # q parity has even Hamming-neighbor sum because the cube
            # unsigned adjacency squares to zero over F2.
            assert inv%2==0
            assert (invlhs==invrhs)==(inv%4==0)
print('direct integer/CNF congruence truth check passed')
