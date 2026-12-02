from collections import defaultdict
from itertools import product
F = (
    (0,1,11,10,9,8,7,6,5),
    (1,2,11),
    (2,3,14,13,10,11),
    (3,4,17,16,15,14),
)
def edges(f):
    return tuple(zip(f,f[1:]+f[:1]))

def witness(H, length):
    g = defaultdict(set)
    for f in H:
        assert len(f)==len(set(f))
        for x,y in edges(f):
            g[x].add(y)
            g[y].add(x)
    assert all(len(A)<=3 for A in g.values())
    def dfs(start,path,seen):
        if len(path)==length:
            return path if start in g[path[-1]] else None
        for w in sorted(g[path[-1]]-seen):
            if w<start: continue
            q=dfs(start,path+(w,),seen|{w})
            if q: return q
    for v in sorted(g):
        z=dfs(v,(v,),{v})
        if z:
            assert len(set(z))==length and all(y in g[x] for x,y in edges(z))
            return z
    raise AssertionError(("no witness", H, length))

safe= set(range(5)) | set(F[1]) | set(F[2])
left=tuple(x for x in edges(F[0]) if not set(x)&safe)
right=tuple(x for x in edges(F[3]) if not set(x)&safe)
assert left==((9,8),(8,7),(7,6),(6,5))
assert right==((17,16),(16,15))
print("No additional shared edge: 16-cycle",witness(F,16))
for a,b,orientation in product(left,right,(0,1)):
    x=dict(zip(b if orientation==0 else b[::-1],a))
    H=tuple(tuple(x.get(v,v) for v in f) for f in F)
    print("gluing",a,b,orientation,"8-cycle",witness(H,8))
print("PASS all 16 possible oriented edge identifications")
