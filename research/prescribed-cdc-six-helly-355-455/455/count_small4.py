from itertools import permutations
from collections import defaultdict,Counter
import sys
PI=list(permutations(range(4)))
def rel(z,p):
    w=z|((1^(z&3)^((z>>2)&3)^((z>>4)&3))<<6)
    o=sum((w>>(2*i)&3)<<(2*p[i]) for i in range(4))
    return o&63
T=[[rel(z,p)for z in range(64)]for p in PI]
def shift(f,p):
    g=0
    while f:
        q=f&-f;f^=q;g|=1<<T[p][q.bit_length()-1]
    return g
def pure(f):
    if f.bit_count()%4:return False
    r=[i for i in range(64)if f>>i&1]
    for d in (1,4,5,16,17,20):
        if all(f>>(i^d)&1 and f>>(i^(2*d))&1 for i in r):return True
    return False
A=defaultdict(set)
for row in open(sys.argv[1]):
    f,c=row.split(); f=int(f,16)
    if not all(c[1<<i]!='0' for i in range(4)) or pure(f):continue
    for p in range(24):
        A[shift(f,p)].add(tuple(int(c[sum((m>>PI[p][j]&1)<<j for j in range(4))]) for m in range(16)))
print('nonfull noK full-4 support',len(A),'cut variants',sum(map(len,A.values())),flush=True)
minima=[]
for f in sorted(A,key=lambda x:(x.bit_count(),x)):
    if not any(f&g==g for g in minima):minima.append(f)
print('minima',len(minima),'literal size hist',Counter(x.bit_count()for x in minima),flush=True)
print('min orbits',len({min(shift(f,p)for p in range(24))for f in minima}),flush=True)
if len(sys.argv)>2 and __name__=="__main__":
    Tm={f:0 for f in minima}
    Cs={f:[0]*16 for f in minima}
    for f,C in A.items():
        g=max((g for g in minima if f&g==g),key=lambda g:(g.bit_count(),g))
        Tm[g]|=f
        for cs in C:
            for i in range(16):Cs[g][i]=max(Cs[g][i],cs[i])
    def C_Stem(f):
        perm=[0,3,1,2]
        def to(i):return sum(perm[(i>>(2*j))&3]<<(2*j)for j in range(3))
        return sum(1<<to(i)for i in range(64)if f>>i&1)
    with open(sys.argv[2],'w') as out:
        for g in minima:
            print(f'{C_Stem(g):016x}',f'{C_Stem(Tm[g]):016x}',''.join(map(str,Cs[g])),file=out)
    print('group upper profile histogram',Counter(g.bit_count()for g in Tm.values()))
