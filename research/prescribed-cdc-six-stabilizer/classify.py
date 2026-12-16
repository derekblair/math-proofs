from itertools import product
from collections import Counter

def bit(n):
    return n.bit_count()&1
def restore(n):
    return n|(bit(n)<<5)
def oddrestore(n):
    return n|((1^bit(n))<<5)

def subspace(*vecs):
    S={0}
    for v in vecs:
        S|={v^x for x in S}
    return frozenset(S)

def lin(tr,v):
    a=0
    for i,w in enumerate(tr):
        if v>>i&1:a^=w
    return a

W={subspace(x,y) for x,y in product(range(1,32),repeat=2)
   if x!=y and all(restore(y).bit_count()==4 for y in [x,y,x^y])}
assert len(W)==15
sqzero=[v for v in product(range(8),repeat=3) if all(lin(v,lin(v,i))==0 for i in [1,2,4])]
assert len(sqzero)==22
assert Counter(len(subspace(*a)) for a in sqzero)=={1:1,2:21}
states=set()
for w in W:
    nz=list(sorted(w-{0}))
    b=nz[:2]
    for x in range(1,32):
        if x not in subspace(*b):b.append(x)
    assert len(b)==5
    q={lin(b,a):a>>2 for a in range(32)}
    for f in sqzero:
        if f==(0,0,0):
            continue
        H=frozenset((p<<5)|v for p,v in product(range(32),repeat=2) if q[p]==lin(f,q[v]))
        assert len(H)==128 and all((x^(x>>5)) in H for x in H)
        assert not any((d<<5) in H and d in H for d in range(1,32) if restore(d).bit_count()==2)
        classes=set()
        for x in range(1024):
            if any(x in C for C in classes):
                continue
            classes.add(frozenset(x^h for h in H))
        assert len(classes)==8
        stable=[C for C in classes if all((x^(x>>5)) in C for x in C)]
        assert len(stable)==4
        for C in stable:
            assert max(Counter(p>>5 for p in C).values())==16
            assert max(Counter(p&31 for p in C).values())==4
            states.add(C)
assert len(states)==1260

def swap(x,a,b):
    return x^(((x>>a^x>>b)&1)*((1<<a)|(1<<b)))
gens=[]
for i in range(5):
    gens.append([((swap(restore(x>>5),i,i+1)&31)<<5)|(swap(oddrestore(x&31),i,i+1)&31)
                 for x in range(1024)])
left=set(states)
orbits=[]
while left:
    x=min(left,key=lambda a:tuple(sorted(a)))
    seen={x}
    todo=[x]
    for y in todo:
        for g in gens:
            z=frozenset(g[w] for w in y)
            assert z in states
            if z not in seen: seen.add(z);todo.append(z)
    left-=seen
    orbits.append(len(seen))
print("matching-complement horizontal planes",len(W))
print("square-zero quotient maps",len(sqzero),"(one zero and 21 rank one)")
print("literal tau-invariant thin maximal-stabilizer cosets",len(states))
print("mark-relabeling orbits",len(orbits),"orbit-size histogram",sorted(Counter(orbits).items()))
