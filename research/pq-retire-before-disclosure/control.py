from collections import Counter
from itertools import product
from fractions import Fraction

def dot(x,v): return (x&v).bit_count()%2
def span(V):
    S={0}
    for v in V:S|={s^v for s in S}
    return S
def rk(V):return len(span(V)).bit_length()-1

# A controlled timeline: adaptive full current state dumps, interleaved
# Test and old-scope erasures. Each authority starts with a literal
# two-word cache, each old coordinate can independently retire.
def run(x,replace,n,policy,all_exposed):
    rows=[]; old=[1<<(2*i) for i in range(n)]
    new=[1<<(2*i+1) for i in range(n)]
    test=sum(old); z=dot(x,test) if replace is None else replace
    # An allowed public schedule decides which old scope rows retire
    # before snapshots. The Test bit changes snapshot order and can
    # change which non-retired authority gets a snapshot.
    doomed=(policy*3+z*(policy%3))%(1<<n)
    cache=[([old[i]] if not ((doomed>>i)&1) else [])+[new[i]] for i in range(n)]
    path=[z,doomed]
    remaining=list(range(n))
    while remaining:
        which=remaining.pop((sum(path)+policy)%len(remaining))
        if not all_exposed and (sum(path)+which)%3==0:continue
        path.append(which)
        path.extend(dot(x,v) for v in cache[which])
        rows.extend(cache[which])
    return (tuple(path),tuple(rows))

count=guarded=0
for n in range(2,5):
 for policy,takeall in product(range(24),range(2)):
    R=Counter(run(x,None,n,policy,takeall) for x in range(1<<(2*n)) for _ in range(2))
    F=Counter(run(x,b,n,policy,takeall) for x in range(1<<(2*n)) for b in range(2))
    t=sum(1<<(2*i) for i in range(n))
    assert R.keys()<=F.keys()
    expectation=Fraction(0); mass=sum(R.values())
    for hist,f in R.items():
       _,A=hist;d=rk(A)+1-rk(A+(t,))
       assert f==(1<<d)*F[hist]
       expectation+=Fraction(f, mass*(1<<d))
       if takeall and hist[0][1]!=0:
           assert d==0
    tv=Fraction(sum(abs(R[k]-v) for k,v in F.items()),2*mass)
    assert tv==1-expectation
    count+=1
    if tv==0:guarded+=1
print('adaptive current-state policies',count,'exactly-private',guarded)

# Strongest chronological separation: old test survives exposure of
# all current states after its old components have been erased.
for n in range(1,6):
    R=Counter(); F=Counter()
    test=sum(1<<(2*i) for i in range(n))
    for x in range(1<<(2*n)):
        new=tuple((x>>(2*i+1))&1 for i in range(n))
        R[dot(x,test),new]+=2
        for b in range(2): F[b,new]+=1
    assert R==F
print('all-authority current-state exposure after finalized-scope erasure',5)

# Independently enumerate response alphabets at every public
# observation fibre, and verify a deterministic basis-mod-P cache works.
cuts=counters=0
for width in range(1,4):
 for p,s in product(range(1<<(1<<width)),repeat=2):
    U=tuple(a for a in range(1<<width) if p>>a&1)
    V=tuple(a for a in range(1<<width) if s>>a&1)
    C=[]; W=span(U)
    for v in V:
        if v not in W:
            C.append(v); W|={x^v for x in W}
    o={}
    table={}
    for x in range(1<<width):
        pub=tuple(dot(x,v) for v in U)
        pri=tuple(dot(x,v) for v in C)
        want=tuple(dot(x,v) for v in V)
        o.setdefault(pub,set()).add(want)
        assert table.setdefault((pub,pri),want)==want
        counters+=1
    L=rk(U+V)-rk(U)
    assert len(C)==L and {len(w) for w in o.values()}=={1<<L}
    cuts+=1
print('exact minimum seed-free cache cuts',cuts,'literal assignments',counters)
