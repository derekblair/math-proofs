"""Exact two-deletion-profile exclusion by binary moment tests on a ternary transform."""
from itertools import combinations_with_replacement,product

N=256
ALL=(1<<N)-1
chi=[sum((((a&x).bit_count()&1)==0)<<x for x in range(N)) for a in range(N)]
moment=[sum(((x&mask)==mask)<<x for x in range(N))
        for mask in range(N) if mask.bit_count()<=2]

def add(state,a,sgn):
    """Bitsets of +1 and -1 for the centered F3 value."""
    P,M=state
    Z=ALL^(P|M)
    plus=chi[a] if sgn==1 else ALL^chi[a]
    minus=ALL^plus
    return (M&minus)|(Z&plus),(P&plus)|(Z&minus)

basis=tuple(1<<i for i in range(8))
base=(ALL,0)
for a in basis:base=add(base,a,1)
def slow(extra,signs):
    data=[]
    for x in range(N):
        a=1+sum(-1 if (x&u).bit_count()%2 else 1 for u in basis)
        a+=sum(-e if (x&u).bit_count()%2 else e for u,e in zip(extra,signs))
        data.append(a%3)
    return sum(bool(x)<<i for i,x in enumerate(data))
sets,candidates,passed=0,0,0
for bits in combinations_with_replacement(range(8),8):
    extra=tuple(sum(((b>>j)&1)<<i for i,b in enumerate(bits)) for j in range(3))
    if min(e.bit_count() for e in extra)<2 or len(set(extra))!=3:
        continue
    for signs in product((-1,1),repeat=3):
        w=base
        for a,s in zip(extra,signs):w=add(w,a,s)
        mask=w[0]|w[1]
        sets+=1
        if mask.bit_count()!=138:continue
        candidates+=1
        assert slow(extra,signs)==mask
        if all((mask&m).bit_count()%2==0 for m in moment):passed+=1
assert (sets,candidates,passed)==(35152,102,0)
print(sets,'normalized supports with signs;',candidates,'weight-138 transforms;',passed,'with all degree-two binary moments zero')
