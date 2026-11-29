"""Independent full affine-axis residual census, without solver, using point exact cover."""
from itertools import product, permutations
from functools import cache

F=list(product(range(3),repeat=3))
IX={x:i for i,x in enumerate(F)}
UP=(1<<27)-1
Ds=[d for d in F if next((v for v in d if v),0)==1]
lines=sorted({tuple(sorted(IX[tuple((a+u*v)%3 for a,v in zip(x,d))] for u in range(3))) for x in F for d in Ds})
li={t:i for i,t in enumerate(lines)}
lp=[sum(1<<i for i in t) for t in lines]
DL={}
for d in Ds:
    z={tuple(sorted(IX[tuple((a+u*v)%3 for a,v in zip(x,d))] for u in range(3))) for x in F}
    DL[d]=frozenset(li[t] for t in z)
One=[next(iter(DL[d])) for d in Ds]
assert len(lines)==117 and len(DL)==13 and all(len(v)==9 for v in DL.values())

def IDs(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def cover(rows,w,nb):
    ns=[[] for _ in range(nb)]
    for r in rows:
        for q in IDs(r): ns[q].append(r)
    def visit(W):
        if W==0:
            yield ()
            return
        opts=None
        for q in IDs(W):
            it=[r for r in ns[q] if r&W==r]
            if not it:return
            if opts is None or len(it)<len(opts):
                opts=it
                if len(opts)==1:break
        for a in opts:
            for ys in visit(W^a):yield (a,)+ys
    yield from visit(w)

def point_partitions(pool):
    return [tuple(sorted(li[tuple(IDs(r))] for r in sol)) for sol in cover([lp[i] for i in pool],UP,27)]

def masks(C):
    return tuple(sorted(sum(1<<i for i in cs) for cs in C))

axis=[next(DL[d] for d in Ds if d[i]==1 and sum(v!=0 for v in d)==1) for i in range(3)]
Z=[set().union(*(DL[d] for d in Ds if d[i]==0)) for i in range(3)]
axisM=masks(axis)
groups=[]
for i in range(3):
    cs=[DL[d] for d in Ds if d[i]==0 and sum(v!=0 for v in d)==2]
    assert len(cs)==2
    cases=[]
    for flips in product((0,1),repeat=3):
        if flips[0]!=0:continue
        roles=[set(),set()]
        for l in cs[0]|cs[1]:
            plane=F[lines[l][0]][i]
            roles[int(l in cs[1])^flips[plane]].add(l)
        assert len(roles[0])==len(roles[1])==9
        cases.append(masks(roles))
    groups.append(cases)
pool=set().union(*(DL[d] for d in Ds if all(d)))
noneRows=masks(point_partitions(pool))
none=sorted(tuple(sorted(c)) for c in cover(noneRows,sum(1<<p for p in pool),117))
assert len(none)==46
print('base factorization:',list(map(len,groups)),len(none),4**3*len(none),flush=True)

outside=[set(range(117))-Z[i] for i in range(3)]
poolRows=[point_partitions(A) for A in outside]
print('raw point-class rosters:',list(map(len,poolRows)),flush=True)
outsideMask=[sum(1<<p for p in A) for A in outside]

def row_masks(i,base):
    ro=[-1]*117
    for k,r in enumerate(base):
        for p in IDs(r):ro[p]=k
    result=[]
    for c in poolRows[i]:
        seen=0
        for l in c:
            b=1<<ro[l]
            if seen&b:break
            seen|=b
        else:result.append(sum(1<<l for l in c))
    return result

@cache
def local(i,j,k,h):
    a,b=[v for v in range(3) if v!=i]
    base=(sum(1<<l for l in axis[i]),)+groups[a][j]+groups[b][k]+none[h]
    rows=row_masks(i,base)
    return next(cover(rows,outsideMask[i],117),None) is not None

live=[]
for j,k,l,h in product(range(4),range(4),range(4),range(46)):
    if all([local(0,k,l,h),local(1,j,l,h),local(2,j,k,h)]):live.append((j,k,l,h))

print('individual patterns:',[sum(local(i,j,k,h) for j,k,h in product(range(4),range(4),range(46)))for i in range(3)],'simultaneous:',len(live),flush=True)
assert len(live)==28
mk=lambda u:tuple(sorted(axisM+groups[0][u[0]]+groups[1][u[1]]+groups[2][u[2]]+none[u[3]]))
natural=masks(DL.values())
L={mk(u) for u in live}
assert len(L)==28 and natural in L
test=min(L-{natural});orb=set()
for cp in permutations(range(3)):
    for maps in product(tuple(permutations(range(3))),repeat=3):
        pv=[IX[tuple(maps[i][x[cp[i]]] for i in range(3))] for x in F]
        lm=[1<<li[tuple(sorted(pv[v] for v in t))] for t in lines]
        orb.add(tuple(sorted(sum(lm[v] for v in IDs(r)) for r in test)))
assert orb==L-{natural}
rows=[row_masks(i,test) for i in range(3)]
res=[list(cover(rows[i],outsideMask[i],117)) for i in range(3)]
counts=[sum(all((u&v).bit_count()<=1 for u in a for v in b) for a in res[i] for b in res[j])for i,j in [(0,1),(0,2),(1,2)]]
print('orbit size',len(orb),'representative class counts',list(map(len,rows)),'resolution counts',list(map(len,res)),'compatible pairs',counts,flush=True)
assert sorted(map(len,rows))==[72,72,168] and sorted(map(len,res))==[6,12,12] and counts==[0,0,0]
