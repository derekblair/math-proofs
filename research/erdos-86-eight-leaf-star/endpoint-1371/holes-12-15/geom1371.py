"""Necessary sign-independent CNF for the (12,15) profile at 1371."""
from pathlib import Path
from itertools import product
import sys
P=[x.bit_count()%2 for x in range(256)]
L=[[x for x in range(256) if P[x]==s] for s in range(2)]
C=[]; n=0
def fresh():
    global n
    n+=1;return n
F=fresh();T=-F;C.append([T])
def xor(x,y):
    if x==F:return y
    if y==F:return x
    if x==T:return -y
    if y==T:return -x
    if x==y:return F
    if x==-y:return T
    z=fresh(); C.extend([[-x,-y,-z],[-x,y,z],[x,-y,z],[x,y,-z]]);return z
def and_(x,y):
    if x==F or y==F or x==-y:return F
    if x==T or x==y:return y
    if y==T:return x
    z=fresh(); C.extend([[-x,-y,z],[x,-z],[y,-z]]);return z
def or_(x,y):return -and_(-x,-y)
def carry(x,y,z):
    if x in (F,T) or y in (F,T) or z in (F,T):
        x,y,z=sorted([x,y,z],key=lambda a:abs(a)==1)
        assert z in (F,T)
        return and_(x,y) if z==F else or_(x,y)
    w=fresh()
    C.extend([[-x,-y,w],[-x,-z,w],[-y,-z,w],[x,y,-w],[x,z,-w],[y,z,-w]])
    return w
def add(xs,ys):
    r=[];c=F
    for i in range(max(len(xs),len(ys))):
        x=xs[i] if i<len(xs) else F
        y=ys[i] if i<len(ys) else F
        r.append(xor(xor(x,y),c));c=carry(x,y,c)
    return r+[c] if c!=F else r
def total(xs):
    if not xs:return []
    if len(xs)==1:return xs[0]
    m=len(xs)//2
    return add(total(xs[:m]),total(xs[m:]))
def bits(xs,t):
    assert 0<=t<1<<len(xs)
    return [x if t>>i&1 else -x for i,x in enumerate(xs)]
def atmost(xs,t):
    assert t>=0
    if t>=len(xs):return
    levels=[T]+[F]*(t+1)
    for x in xs:
        levels=[T]+[or_(levels[j],and_(levels[j-1],x)) for j in range(1,t+2)]
        C.append([-levels[-1]])
        levels[-1]=F
def exact_small(xs,t):
    atmost(xs,t)
    C.extend([[v] for v in bits(total([[x] for x in xs]),t)])
H=[fresh() for _ in P]
F4=[F if not P[x] else fresh() for x in range(256)]
NB=[[x^(1<<i) for i in range(8)] for x in range(256)]
Q=[total([[H[y]] for y in nb]) for nb in NB]
F2=[and_(-H[x],and_(-Q[x][0],-F4[x])) for x in range(256)]

def signed_ok(n2,n3,n4,t,rhs):
    for c in range(-n4,n4+1,2):
        b=rhs-2*t-2*c
        a=t-b-c
        if abs(a)<=n2 and abs(b)<=n3 and (n2-a)%2==0 and (n3-b)%2==0:return True
    return False

for x in range(256):
    s=P[x]; nb=NB[x]
    C.append([-H[x],-F4[x]]); C.append([-Q[x][0],-F4[x]])
    C.extend([[-H[x],-H[y]] for y in nb if x<y])
    v2=total([[F2[y]] for y in nb])
    v4=total([[F4[y]] for y in nb])
    for q,n2,n4 in product(range(9),repeat=3):
        if n4 >= (1<<len(v4)):continue
        n3=8-q-n2-n4
        if n3<0:continue # impossibility enforced by actual grouping.
        bad=[-z for z in bits(Q[x],q)+bits(v2,n2)+bits(v4,n4)]
        if not signed_ok(n2,n3,n4,0,0): C.append([-H[x]]+bad)
        if not signed_ok(n2,n3,n4,2+(q%2),8): C.append([H[x],F4[x]]+bad)
        if P[x] and not signed_ok(n2,n3,n4,4,8): C.append([-F4[x]]+bad)
for s,number,pressure in [(0,12,16),(1,15,4)]:
    exact_small([H[x] for x in L[s]],number)
    qcount=total([Q[x][1:] for x in L[s]])
    C.extend([[v] for v in bits(qcount,pressure)])
exact_small([F4[x] for x in L[1]],3)
case=sys.argv[2] if len(sys.argv)>2 else "all"
FIX={"shared":(0,3,12),"triangle":(0,3,5),"tetra":(0,3,5,6),"disjoint":(0,3),"all":(0,3)}[case]
fixed_disjoint = case=="disjoint" and len(sys.argv)==5
if fixed_disjoint:
    assert tuple(map(int,sys.argv[3:])) in [
        (29,30),(29,45),(29,60),(29,125),(60,63),(60,92),(60,125),(60,252),
        (125,126),(125,189),(125,252),(252,255)]
    FIX=(*FIX,*map(int,sys.argv[3:]))
C.extend([[H[x]] for x in FIX])
for x in L[1]:
    for b in Q[x][2:]:C.append([-b])
    if case in ("shared","disjoint"):C.append([-Q[x][0],-Q[x][1]])
for x in L[0]:
    if x not in FIX and any((x^y).bit_count()==2 for y in FIX):
        if case!="all":C.append([-H[x]])
if case in ("shared","triangle","tetra") or fixed_disjoint:
    R=[x for x in L[0] if x not in FIX and all((x^y).bit_count()!=2 for y in FIX)]
    for i,x in enumerate(R):
        for y in R[i+1:]:
            if (x^y).bit_count()==2:C.append([-H[x],-H[y]])
with Path(sys.argv[1]).open('w') as f:
    print('p cnf',n,len(C),file=f)
    f.writelines(' '.join(map(str,c))+' 0\n' for c in C)
print(n,len(C))
