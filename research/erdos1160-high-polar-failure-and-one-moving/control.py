"""Check the LHS degree-two bookkeeping in an elementary test family."""
from itertools import combinations_with_replacement, product
from random import Random

f, h = 6, 2
s, j = f+h, 2
quad = list(combinations_with_replacement(range(s), 2))
cubic = list(combinations_with_replacement(range(s), 3))
index = dict(zip(cubic,range(len(cubic))))
eq = [i for i,p in enumerate(quad) if p[-1] < f]
bq = [i for i,p in enumerate(quad) if p[-1] >= f]
old = {(0,1),(2,3),(4,5)}

def shifted(q,x):
    return sum(1 << index[tuple(sorted(p+(x,)))] for p in q)

def sq1(q):
    v=0
    for x,y in q:
        if x!=y:
            v ^= (1<<index[(x,x,y)]) ^ (1<<index[(x,y,y)])
    return v

def rk(rows):
    B={}
    for v in rows:
        while v:
            k=v.bit_length()-1
            if k not in B:
                B[k]=v
                break
            v^=B[k]
    return len(B)

def polar_rank(q):
    rows=[0]*f
    for x,y in q:
        if x!=y:
            rows[x]^=1<<y
            rows[y]^=1<<x
    return rk(rows)

assert polar_rank(old)==6

def test(q, independent):
    I=[shifted(p,x) for p,x in product((old,q),range(s))]
    u=rk(I)
    bound=0 if independent else h
    assert j*s-u<=bound
    assert rk(I+[sq1(old)])==u+1
    after=len(quad)-j+(j*s-u)+(j-(rk(I+[sq1(old),sq1(q)])-u))
    assert after<=len(quad)-j+1+bound

rng=Random(1160)
independent=dependent=0
special=[
    {(0,0)},
    {(0,1)},
    old ^ {(0,0)},  # independent pure quadratics, dependent pure polars
    old ^ {(4,5)},
]
for number in range(768):
    pure=special[number] if number<len(special) else {quad[i] for i in rng.sample(eq,rng.randrange(1,7))}
    tail={quad[i] for i in bq if rng.getrandbits(1)}
    if pure in (set(),old) or min(polar_rank(pure),polar_rank(pure^old))>4:
        continue
    test(pure|tail,True)
    independent+=1
for number in range(1,1025):
    tail={quad[i] for i in bq if rng.getrandbits(1)}
    if not tail:
        continue
    test(tail,False)
    dependent+=1
# Explicit B-only class and cross-only class in dependent case.
test({(6,6)}, False)
test({(1,6)}, False)
dependent+=2
print('FIXED-PREFIX-FIRST-FAILURE-CONTROLS', independent, dependent, 'PASS')

# On restriction to the common-factor hyperplane, z_x,z_y are free split
# kernel coordinates. Check every linear factor for representative pure-B
# terms; the proof handles arbitrary B by comparing their two z degrees.
zx, zy = s-2, s-1
eta={(0,zy),(1,zx)}
pure_B=[p for p in quad if p[-1]<s-2]
for i in range(129):
    q=eta | ({p for p in pure_B if rng.getrandbits(1)} if i else set())
    products=[shifted(q,x) for x in range(s)]
    assert rk(products+[sq1(q)])==rk(products)+1
print('SINGULAR-SQUARE-NONDIVISIBILITY-CONTROLS',129,'PASS')
