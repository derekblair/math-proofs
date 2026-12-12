"""Independent palette-recursion check of a reachable normalized-half profile."""
from itertools import combinations

TREE=(((2,3),(4,3)),((3,0),(4,0)))
def realizable(T,c):
    if isinstance(T,int):
        return {c << (2*T)}
    out=set()
    x,y=(i for i in (1,2,3) if i!=c)
    for a,b in ((x,y),(y,x)):
        for l in realizable(T[0],a):
            for r in realizable(T[1],b):
                out.add(l^r)
    return out
def compress(f):
    a=sum(((f>>(2*i))&1) << i for i in range(4))
    b=sum(((f>>(2*i+1))&1) << i for i in range(4))
    return 16*b+a

F={compress(f) for f in realizable(TREE,1)}
S={i for i in range(256) if {x^i for x in F}==F}
assert S=={0,1,8,9}
assert all(sum((1<<i) for i in q if i<4)*16 not in S
           for q in combinations(range(5),2))
assert all({16*p+v for v in range(16)}-F for p in range(16))
assert all({16*p+v for p in range(16)}-F for v in range(16))
limbs=[sum(1<<(x%64) for x in F if x//64==i) for i in range(4)]
assert limbs==[0x3030,0x33333333,0x30303030,0x33333333]
assert len(F)==44
print(f"literal rooted tree: {len(F)} flux profiles; thin; stabilizer", sorted(S),
      "and no K_ij.")
