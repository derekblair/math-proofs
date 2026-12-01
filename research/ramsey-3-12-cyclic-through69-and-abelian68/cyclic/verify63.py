from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import sys

def atan_pair(q):
    lo=sum((-1)**i*Q(1,(2*i+1)*q**(2*i+1)) for i in range(32))
    return (lo,lo+Q(1,65*q**65))
a,b=atan_pair(5),atan_pair(239)
pi=Q(3141592653589793238462643383279,10**30)
err=Q(1,10**29)
assert pi-err < 16*a[0]-4*b[1] <= 16*a[1]-4*b[0] < pi+err
# Machin identity: tan(4 atan(1/5)-atan(1/239))=1, in (0,pi/2).
# Thus the bracket above contains pi. Derivative bound from |sin|<=1.
n=63
def coslow(j):
    x=2*pi*min(j,n-j)/n
    return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(14))-err
low=[coslow(j) for j in range(n)]
cert={}
for line in Path(__file__).with_name('cert.txt').read_text().splitlines():
    s,*w=map(int,line.split());cert[s]=w
calc={int(x.split()[2]) for x in Path(sys.argv[1]).read_text().splitlines() if x.startswith('mask n=63 ')}
assert calc==cert.keys()
for s, sets in cert.items():
    points=[[i for i in range(n) if w>>i & 1] for w in sets]
    for w,P in zip(sets,points):
        assert w < 1<<n and len(P)==13
        assert all(not ((s>>min((x-y)%n,(y-x)%n))&1) for x in P for y in P if x!=y)
    margin = min(max(sum(low[(k*(a-b))%n] for a in P for b in P) for P in points) for k in range(1,n))
    assert margin > 2
    print(f'mask {s}: spectral squared margin > {int(margin*100)/100:.2f}')
assert 63*10-10**2 > 62*(13*10-2*63)**2//2
print('Certified all six cyclic parent representatives; no possible deletion set.')
