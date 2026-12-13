from itertools import combinations

def key(a,b):
    return min((
        tuple(sorted(((x>>i)&1,(y>>i)&1) for i in range(2))),
        tuple(sorted(((x>>i)&1,(y>>i)&1) for i in range(2,8))),
    ) for a,b in ((a,b),(b,a)) for x,y in ((a,b),(a^3,b^3)))

R=[x for x in range(256) if x.bit_count()%2==0 and min(x.bit_count(),(x^3).bit_count())>=4]
orbits={}
for a,b in combinations(R,2):
    if (a^b).bit_count()==2:
        orbits.setdefault(key(a,b),(a,b))
for a,b in orbits.values():
    print(a,b)
