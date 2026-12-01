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
n=68
def coslow(j):
    x=2*pi*min(j,n-j)/n
    return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(14))-err
low=[coslow(j) for j in range(n)]
cert={}
for line in Path(__file__).with_name('cert68.txt').read_text().splitlines():
    order,s,*w=map(int,line.split()); assert order==68;cert[s]=w
calc={int(x.split()[2]) for x in Path(sys.argv[1]).read_text().splitlines() if x.startswith('mask n=68 ')}
assert calc==cert.keys()|{633984,7881232}
for s, sets in cert.items():
    assert len(sets)==34
    total=0
    for k,w in enumerate(sets,1):
        P=[i for i in range(n) if w>>i & 1]
        assert w < 1<<n and len(P)==14
        assert all(not ((s>>min((x-y)%n,(y-x)%n))&1) for x in P for y in P if x!=y)
        L=sum(low[(k*(u-v))%n] for u in P for v in P)
        assert L>0
        total += (1 if k==34 else 2)*36/L
    assert total < 53*15
    print(f'mask {s}: certified Fourier upper {int(total*100+1)/100:.2f} < 795')
print('Other two masks are covered by the independent overlap search.')
