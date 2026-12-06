"""Reproduce the modulo-four control using one fixed-matrix elimination."""
from itertools import combinations
SPINS = (
    "---------+0+-+---+++---+-+--0+-+++-+--0-0-++++++-0++----+++-++--",
    "+---0-+--+-------+--+--+-0-+-+-----0------+-++-+--++--++++---+-0",
)
def phase(x,j):
    return -1 if (x&((1<<j)-1)).bit_count()%2 else 1
V=list(range(256))
N=[[x^(1<<j) for j in range(8)] for x in V]
F=[0]*256
i=[0,0]
for x in V:
    y=x^15
    if x>y:continue
    p=x.bit_count()%2
    a="-0+".index(SPINS[p][i[p]])-1
    i[p]+=1
    F[x]=a
    F[y]=a
    for j in range(8):
        if x>>j&1:F[y]*=phase(15,j)
H={x for x in V if F[x]==0}
fields=[F[x]*sum(F[y]*phase(x,j) for j,y in enumerate(N[x])) for x in V]
assert len(H)==18 and all(sum(F[y]*phase(x,j) for j,y in enumerate(N[x]))==0 for x in H)
occ=[[y for y in row if y not in H] for row in N]

def temporary_local(x,t):
    ys=occ[x]
    a=len(ys)-t[x]
    b=sum(t[y] for y in ys)-(0 if x in H else 8)
    if a%2 or b%2 or a<0 or a>2*len(ys):return False
    return any(sum(t[y] for y in subset)==b//2
               for subset in combinations(ys,a//2))
assert all(temporary_local(x,fields) for x in V)

pivot={}
relations=[]
constants=0
for x in V:
    u=sum(phase(x,j) for j,y in enumerate(N[x]) if y not in H)-fields[x]
    assert u%2==0
    constants|=((u//2)&1)<<x
    row=sum(1<<y for y in occ[x]) | ((fields[x]&1)<<x)
    history=1<<x
    while row:
        n=row.bit_length()-1
        if n not in pivot:
            pivot[n]=row,history
            break
        r,h=pivot[n]
        row^=r
        history^=h
    if not row:relations.append(history)
assert all((row&constants).bit_count()%2==0 for row in relations)
swaps=passes=rejected=0
for x,y in combinations(V,2):
    if x in H or y in H or (x.bit_count()-y.bit_count())%2:continue
    d=fields[x]-fields[y]
    if not d or d%2:continue
    swaps+=1
    t=fields[:]
    t[x],t[y]=t[y],t[x]
    if not all(temporary_local(z,t) for z in set(N[x]+N[y]+[x,y])):continue
    passes+=1
    diff=((1<<x)|(1<<y)) if d%4 else 0
    rejected+=any((row&diff).bit_count()%2 for row in relations)
assert (len(pivot),swaps,passes,rejected)==(224,1080,518,450)
print("independent fixed-matrix control:",len(pivot),swaps,passes,rejected)
