#!/usr/bin/env python3
"""Exact rational Bernstein certificate for the compact quartic kernel bound."""
from fractions import Fraction as Q
from math import comb, factorial
from functools import lru_cache

CAP = Q(29, 50)
PI_LO = Q(157, 50)

def convolve(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out

@lru_cache(None)
def residual(n):
    # A(t) = t^2 (6 - 2t - t^2)/3. The exact integral
    # of its j-th power fixes each Taylor coefficient.
    moments = []
    a = [1]
    for j in range(n+1):
        moments.append(sum(Q(v, (3**j)*(2*j+i+1)) for i,v in enumerate(a)))
        a = convolve(a, [6,-2,-1])
    upper = [(-1)**j * m / factorial(j) for j, m in enumerate(moments)]
    # CAP^2*pi_lo/2 - s*upper(s)^2.
    return [CAP**2 * PI_LO/2] + [-x for x in convolve(upper, upper)]

def bernstein(f, a, b):
    d = len(f)-1
    D = b-a
    # Power coefficients on s=a+D*t.
    shifted = [f[-1]]
    for k in range(d-1,-1,-1):
        new = [shifted[0]*a + f[k]]
        new += [a*shifted[j]+D*shifted[j-1] for j in range(1,len(shifted))]
        new += [D*shifted[-1]]
        shifted = new
    normalized = [c/comb(d,j) for j,c in enumerate(shifted)]
    return [sum(comb(k,j)*normalized[j] for j in range(k+1)) for k in range(d+1)]

def certify(l, r, n):
    f = residual(n)
    stack = [(Q(l),Q(r),0)]
    count = 0
    min_c = None
    terminal = []
    while stack:
        a,b,depth = stack.pop()
        c = min(bernstein(f,a,b))
        if c > 0:
            min_c = c if min_c is None else min(c,min_c)
            terminal.append((a,b))
            count += 1
        else:
            assert depth < 12, (a,b)
            m = (a+b)/2
            stack.extend([(a,m,depth+1),(m,b,depth+1)])
    # Decimal display is not part of the proof.
    assert min_c is not None and min_c >= Q(1,10000)
    return count, terminal

# Machin's formula with alternating series.
def atan(z,n):
    return sum((-1)**i*z**(2*i+1)/(2*i+1) for i in range(n))
assert PI_LO < 16*atan(Q(1,5),6)-4*atan(Q(1,239),5)
assert Q(289,500)**2>Q(1,3)
assert Q(16,25)>Q(2)/PI_LO
assert sum(Q(75,8)**j/factorial(j) for j in range(17))>1000
# For u>=5, the tail gives 1/sqrt(3)+2 exp(-75/8)<29/50.
assert Q(289,500)+Q(2,1000) == CAP

if __name__=='__main__':
    segments = ((0,4,16),(4,9,30),(9,16,48),(16,25,72))
    boxes=[]
    for l,r,n in segments:
        count, terminal=certify(l,r,n)
        boxes.extend(terminal)
        print(f"s in [{l},{r}]: {count} Bernstein boxes, Taylor degree {n}", flush=True)
    print(f"{len(boxes)} boxes; every Bernstein coefficient is at least 1/10000")
    print('disjoint interiors, exact endpoints:', sorted(boxes))
