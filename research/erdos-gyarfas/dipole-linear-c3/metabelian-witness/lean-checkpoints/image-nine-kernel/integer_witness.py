"""Produce explicit integer witnesses for membership in a 2-saturated row lattice.

Only the witness is in the trust boundary: a verifier checks the integer identity
   2**denominator_exponent * target = sum(coeff_i * rows_i).
The integer elimination is a witness producer, not a trusted normal form.
"""
from fractions import Fraction
from functools import lru_cache

@lru_cache(maxsize=40000)
def triangular(rows):
    assert rows and all(len(r) == len(rows[0]) for r in rows)
    m, n = len(rows), len(rows[0])
    b = [list(r) for r in rows]
    wt = [[int(i == j) for j in range(m)] for i in range(m)]
    pivots = []
    p = 0
    for k in range(n):
        q = next((j for j in range(p,m) if b[j][k]), None)
        if q is None:
            continue
        b[p],b[q] = b[q],b[p]
        wt[p],wt[q] = wt[q],wt[p]
        for j in range(p+1,m):
            while b[j][k]:
                c = b[p][k] // b[j][k]
                b[p] = [x-c*y for x,y in zip(b[p],b[j])]
                wt[p] = [x-c*y for x,y in zip(wt[p],wt[j])]
                b[p],b[j] = b[j],b[p]
                wt[p],wt[j] = wt[j],wt[p]
        if b[p][k] < 0:
            b[p] = [-x for x in b[p]]
            wt[p] = [-x for x in wt[p]]
        pivots.append((k,tuple(b[p]),tuple(wt[p])))
        p += 1
    assert all(not any(r) for r in b[p:])
    return tuple(pivots)

def witness(rows, target):
    rows = tuple(tuple(r) for r in rows)
    target = tuple(target)
    if not rows:
        return (0,()) if not any(target) else None
    assert all(len(r) == len(target) for r in rows)
    left = list(map(Fraction,target))
    coeff = [Fraction(0)] * len(rows)
    for j, r, weights in triangular(rows):
        a = left[j] / r[j]
        left = [x-a*y for x,y in zip(left,r)]
        coeff = [x+a*y for x,y in zip(coeff,weights)]
    if any(left):
        return None
    if any(c.denominator & (c.denominator-1) for c in coeff):
        return None
    d = max(c.denominator for c in coeff)
    j = d.bit_length()-1
    c = tuple(int(d*z) for z in coeff)
    assert check(rows,target,j,c)
    return j,c

def check(rows,target,j,c):
    return j>=0 and len(rows)==len(c) and all(
        (1<<j)*x == sum(h*r[k] for h,r in zip(c,rows))
        for k,x in enumerate(target))

if __name__=='__main__':
    assert witness(((4,0),(0,3)),(1,3)) == (2,(1,4))
    assert witness(((4,0),(0,3)),(1,1)) is None
    assert witness(((2,1),(4,2)),(1,1)) is None
    rows=((4,6,0),(2,1,1),(-3,5,-2),(4,3,4))
    for a in range(-2,3):
        for b in range(-2,3):
            for c in range(-2,3):
                for d in range(-2,3):
                    w=(a,b,c,d)
                    z=tuple(sum(x*y for x,y in zip(col,w)) for col in zip(*rows))
                    assert witness(rows,z) is not None
    print('PASS: integer witness controls, 625 signed vectors')
