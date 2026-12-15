from fractions import Fraction as Q
from itertools import product
import runpy,sys
S=runpy.run_path(sys.argv[1])
R=S['R']; aug=S['norm']; M=S['can_lattice']; rows=S['v']
# Apart from the 3-term class with a+b=0, possible gap-two equations
# occupy at most one coset. In a,d coordinates that class has (-2,-1).
other=[r for r in rows if not (r[0]==2 and r[-1]==(-1,-1))]
V=set()
for mask in product((0,1),repeat=len(other)):
    E=[r for k,r in zip(mask,other) if k]
    E0=[r for _,_,r in E]
    if any(M(E0,t) for t in ((1,0),(0,1))):continue
    V.add(tuple(sum(k for j,k,r in E if j==i) for i in (1,2,3)))
assert max(a[1] for a in V)==1
maximals={v for v in V if not any(v!=w and all(x<=y for x,y in zip(v,w)) for w in V)}
# Keep the existing broad three maxima with second component clipped.
prev={(0,0,4),(1,1,2),(5,1,1)}
assert all(any(all(a<=b for a,b in zip(v,w)) for w in prev) for v in V)
print('PASS exceptional gap-two group removal: canonical profile bounds',sorted(maximals))
def standard(a,b,c):
 return max(Q(4,c),Q(1,a)+Q(1,b)+Q(2,c),Q(5,a)+Q(3,b)+Q(1,c))
def small2(a,b,c,ignore_3_pencil=False):
 t=(Q(1,a)+Q(1,b)+Q(2,c),Q(5,a)+Q(1,b)+Q(1,c))
 return max(t if ignore_3_pencil else (Q(4,c),)+t)
for p in (5,7):
    n=3*p; status={}
    for x,y in product(range(1,3),range(1,p)):
        a2=(1 if (x+1)%3==0 else 3)*(1 if (y+1)%p==0 else p)
        a3=(1 if (x*x+x+1)%3==0 else 3)*(1 if (y*y+y+1)%p==0 else p)
        if a2==1:k='T^2=I'
        elif a3==1:k='T^3=I'
        elif standard(n,a2,a3)<1:k='generic'
        elif a3==3:
            assert (n,a2)==(21,7)
            assert small2(n,a2,a3,True)<1
            k='order3 gap-three removal then quotient J2'
        else:
            assert a2<n and small2(n,a2,a3)<1
            k='exceptional gap-two quotient J2'
        status[a2,a3]=k
    desired = ({(1,15),(3,5),(5,15),(15,5)} if p==5 else {(1,21),(3,7),(7,3),(7,21),(21,1),(21,7)})
    assert set(status)==desired
    print('PASS',n,sorted(status.items()))
# A direct exact spectral cross-check for both models J of order 25.
for x in range(1,25):
    if x%5==0:continue
    from math import gcd
    a2=25//gcd(25,1+x); a3=25//gcd(25,1+x+x*x)
    assert a3==25 and (a2==1 or standard(25,a2,a3)<1)
ranks=set(); count=0
for a,b,c,d in product(range(5),repeat=4):
    if (a*d-b*c)%5==0:continue
    count+=1
    def img(Y):return len({((Y[0]*x+Y[1]*y)%5,(Y[2]*x+Y[3]*y)%5) for x,y in product(range(5),repeat=2)})
    a2=img((1+a,b,c,1+d))
    a3=img((1+a+a*a+b*c,b*(1+a+d),c*(1+a+d),1+d+d*d+b*c))
    ranks.add((a2,a3))
    assert a3 in (1,25) and (a3==1 or a2==1 or standard(25,a2,a3)<1)
    if a3==1:assert a2==25
assert count==480
print('PASS C25 and F5² spectral image ranks:',sorted(ranks))
