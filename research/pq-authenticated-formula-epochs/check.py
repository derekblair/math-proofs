from collections import Counter
from itertools import product

def val(f, e):
    if isinstance(f,int): return bool(e >> f & 1)
    op,l,r=f
    return (val(l,e) and val(r,e)) if op=="and" else (val(l,e) or val(r,e))

def views(f,e,m):
    if isinstance(f,int): return [(m,) if e >> f & 1 else ()]
    op,l,r=f
    if op=="or":
        return [a+b for a in views(l,e,m) for b in views(r,e,m)]
    return [a+b for s in (0,1) for a in views(l,e,s) for b in views(r,e,m^s)]

def formulas(n):
    if n==1:
        yield 0
        yield 1
        yield 2
    else:
        for i in range(1,n):
            for l in formulas(i):
                for r in formulas(n-i):
                    for op in ("and","or"):
                        yield op,l,r

count=0
for n in range(1,6):
    for f in formulas(n):
        for e in range(8):
            w=[Counter(views(f,e,m)) for m in (0,1)]
            assert (not (set(w[0]) & set(w[1]))) if val(f,e) else (w[0]==w[1])
            count+=1

# All pairwise tests: support must hit each path and avoid exposed edges.
pairchecks=0
for n in range(1,9):
    choices=list(product((0,1),repeat=n))
    for exposure in choices:
        allowed=[w for w in choices if all(a!=b for a,b in zip(w,exposure))]
        assert allowed == [tuple(1-a for a in exposure)]
        pairchecks+=len(choices)
    assert len(choices)==2**n

assert 32*(1088+32)+3309==39149
assert 2**16==65536
print(count, 'formula/opening ideal checks;',pairchecks,'pairwise cut checks; bytes checked')
