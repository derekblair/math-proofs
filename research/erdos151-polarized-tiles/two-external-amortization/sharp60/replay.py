from fractions import Fraction as F
from math import comb
from itertools import combinations
def integral(e):
    return sum(c*sum(F((-1)**j*comb(9-k+e,j),2**(k+j+1)*(k+j+1))
                     for j in range(10-k+e)) for k,c in enumerate((1,9,16,12)))
a,b=integral(0),integral(2)
assert a==F(40751,161280)>F(1,4)
assert b==F(24421,135168)>F(9,50)
assert all((F(1,4)+j*F(9,50))/(j+1)>=F(79,400) for j in range(4))
assert 61*F(79,400)>12
for t in range(3,30):
    g=[set() for _ in range(4*t)]
    for i,j in [(i,(i+1)%(3*t)) for i in range(3*t)]+[(i,3*t+i%t) for i in range(3*t)]:
        g[i].add(j)
        g[j].add(i)
    assert all(len(a)==3 for a in g)
    assert all(not g[i]&g[j] for i in range(4*t) for j in g[i])
    assert all(len(u&v)<=1 for u,v in combinations(g,2))
    assert all(g[3*t+i]=={i,i+t,i+2*t} for i in range(t))
print("PASS two exact integrals, all four bundle capacities, 27 cubic high-girth claw factors")
