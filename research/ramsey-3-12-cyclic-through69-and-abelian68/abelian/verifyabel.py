from fractions import Fraction as Q
from math import factorial
from itertools import permutations
from pathlib import Path
import sys
n=68;p=17
def neg(x):return 4*((-(x//4))%p)+x%4
def minus(x,y):return 4*((x//4-y//4)%p)+((x%4)^(y%4))
classes={};points={}
for i in range(1,n):
    if i not in classes:
        j=len(points)+1;points[j]=sorted({i,neg(i)})
        for x in points[j]:classes[x]=j
assert len(points)==35
raw={int(l.split()[1]) for l in Path(sys.argv[1]).read_text().splitlines() if l.startswith('possible ')}
assert len(raw)==96

def canon(s):
    V=[vs[0] for i,vs in points.items() if s>>i&1]
    return min(sum(1<<classes[4*((u*(x//4))%p)+q[x%4]] for x in V)
               for u in range(1,p) for q in ((0,)+z for z in permutations((1,2,3))))
reps={canon(s) for s in raw}
assert reps=={1233424,34476560,606110230}

def atan_pair(q):
    lo=sum((-1)**i*Q(1,(2*i+1)*q**(2*i+1)) for i in range(32))
    return (lo,lo+Q(1,65*q**65))
a,b=atan_pair(5),atan_pair(239)
pi=Q(3141592653589793238462643383279,10**30)
err=Q(1,10**29)
assert pi-err < 16*a[0]-4*b[1] <= 16*a[1]-4*b[0] < pi+err
co=[]
for i in range(p):
    t=2*pi*min(i,p-i)/p
    mn=sum((-1)**j*t**(2*j)/factorial(2*j) for j in range(14))
    co.append((mn-err,mn+t**28/factorial(28)+err))
seen=set()
for l in Path(__file__).with_name('abelcert.txt').read_text().splitlines():
    s,*ws=map(int,l.split());assert len(ws)==n-1;seen.add(s)
    B={x for i,vs in points.items() if s>>i&1 for x in vs}
    assert len(B)==14
    assert not any(minus(x,y) in B for x in B for y in B if x!=y)
    total=0
    for k,w in enumerate(ws,1):
        P=[i for i in range(n) if w>>i&1]
        assert len(P)==14 and w<1<<n
        assert all(minus(x,y) not in B for x in P for y in P if x!=y)
        L=0
        for x in P:
            for y in P:
                d=minus(x,y)
                lo,hi=co[((k//4)*(d//4))%p]
                L+=-hi if ((k%4)&(d%4)).bit_count()%2 else lo
        assert L>0
        total += 36/L
    assert total < 795
    print(s,'certified Fourier energy upper',int(total*100+1)/100)
assert seen==reps
