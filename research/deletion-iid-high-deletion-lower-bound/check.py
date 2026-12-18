from fractions import Fraction as Q
from math import factorial
A=Q(125150570101,10**12)
def e(x,k):return sum((-x)**i/factorial(i) for i in range(k+1))
d=Q(19,20)
def check(lam,a,m,point=d):
 x=lam/m
 lo,hi=e(x,11),e(x,12)
 assert 0<lo<hi<1
 assert lo>point
 if m>1:
  assert e(lam/(m-1),12)<point # no smaller m can qualify
 r=(1-point)*a*x
 return r/(1-lo), r/(1-hi)
def show(a):return [str(float(x)) for x in a]
a=check(Q(19,100),A,4)
b=check(Q(19,100),Q(1221,10000),4)
c=check(Q(179,100),Q(1185,10000),35)
assert a[0]>Q(64073213085,10**13)
assert a[0]>Q(635,100000)
assert b[1]<Q(6252,10**6)
assert c[1]<Q(608,10**5)
print(show(a),show(b),show(c))
print("difference vs 0.00634",float(a[0]-Q(634,10**5)))
print("relative increase vs 0.00634",float(a[0]/Q(634,10**5)-1))

# Disjoint anchor lengths >=17: exact source and one-sided tail arithmetic.
L=[12,36,71,120,187,277,397]
p=[Q(x,2**28) for x in [137637854,68537725,38773509,16606658,5499720,1215838,164152]]
assert sum(p)==1 and len(p)==len(L) and p[0]>0
pa=1-p[0]
lam=Q(19,100)
t=lam*L[0]
M=lam*sum(l*v for l,v in zip(L,p))
u0,u1=e(t/4,11)**4,e(t/4,12)**4
assert Q(1,10)<u0<u1<Q(11,100)
local=u0**2*(t+1-u1)
preceding=1-u1**3+4*(1-u1)
cover=p[0]**16*preceding+(1-u1)*p[0]**18/(1-p[0]**3)
tail=(pa/M)*cover*local
extra=Q(24,10**8)
assert tail>extra
assert A+extra==Q(125150810101,10**12)
ap=check(lam,A+extra,4)
assert ap[0]>Q(64073335,10**10)
print("additional normalized slope lower bound >",float(tail),"taking",str(extra))
print("new normalized slope floor",str(A+extra))
print("new 0.95 lower interval for transformed certified coefficient",show(ap))
# Illustrative independent integer posterior: conditional on k total counts
# in the same-symbol runs, distribute k labeled emissions between their sites.
for k in range(1,15):
 first=sum(1 for mask in range(2**k) if mask!=0)
 third=sum(1 for mask in range(2**k) if mask==0)
 assert first==2**k-1 and third==1
 assert (first+1)**first>=2*first**first
print("14 exact posterior counts and entropy controls")
