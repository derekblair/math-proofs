from fractions import Fraction as Q
from pathlib import Path
from math import factorial,ceil,floor
import sys
marks=[]
closed=set()
n=69;r=16;L=17;m=34;E=848;den=10**8
def pair(q):
    lo=sum((-1)**i*Q(1,(2*i+1)*q**(2*i+1)) for i in range(32))
    return lo,lo+Q(1,65*q**65)
a,b=pair(5),pair(239); p=Q(3141592653589793238462643383279,10**30);err=Q(1,10**29)
assert p-err<16*a[0]-4*b[1]<=16*a[1]-4*b[0]<p+err
co=[]
for i in range(n):
    t=2*p*min(i,n-i)/n
    mn=sum((-1)**j*t**(2*j)/factorial(2*j) for j in range(14))
    co.append((mn-err,mn+t**28/factorial(28)+err))
for line in Path(__file__).with_name('cert69.txt').read_text().splitlines():
 s,*ws=map(int,line.split());assert len(ws)==m
 marks.append(s)
 U=[]
 for k,w in enumerate(ws,1):
    X=[i for i in range(n) if w>>i&1];assert len(X)==14 and w<1<<n
    assert all(not(s>>min((a-b)%n,(b-a)%n)&1) for a in X for b in X if a!=b)
    amp=sum(co[(k*(a-b))%n][0] for a in X for b in X)
    assert amp>0; U.append(2*L**2/amp)
 slack=sum(U)-E; assert slack>0
 intervals=[]
 for d in range(1,m+1):
    terms=[co[(k*d)%n] for k in range(1,m+1)]
    low=(r*r+sum(x*c[0] for x,c in zip(U,terms))-slack*max(c[1] for c in terms))/n
    high=(r*r+sum(x*c[1] for x,c in zip(U,terms))-slack*min(c[0] for c in terms))/n
    intervals.append((max(0,ceil(low)),min(r,floor(high))))
 if any(a>b for a,b in intervals):
    closed.add(s)
    print(s,'no integer autocorrelation at',[(i,a,b) for i,(a,b) in enumerate(intervals,1) if a>b]);continue
 rows=[]
 for k in range(1,m+1):
    terms=[co[(k*d)%n] for d in range(1,m+1)]
    rows.append((floor(den*(U[k-1]/2-r)),[floor(2*den*t[0]) for t in terms]))
    rows.append((r*den,[floor(-2*den*t[1]) for t in terms]))
 rows.extend([(r*(r-1)//2,[1]*m),(-r*(r-1)//2,[-1]*m)])
 with Path(f'inequalities-{s}.txt').open('w') as out:
    print(m,len(rows),file=out)
    for a,b in intervals:print(a,b,file=out)
    for b,A in rows: print(b,*A,file=out)
 print(s, 'wrote exact coefficients, widths',[(k,sum(b-a==k for a,b in intervals)) for k in range(4)])

calc={int(x.split()[2]) for x in Path(sys.argv[1]).read_text().splitlines() if x.startswith('mask n=69 ')}
assert calc==set(marks)=={2668576,419496160}
assert closed=={2668576}
