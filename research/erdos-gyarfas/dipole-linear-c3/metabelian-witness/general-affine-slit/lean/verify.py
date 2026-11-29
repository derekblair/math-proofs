from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd

W='20101012012101021020121021010201'
CW='01012012'
CCW='01201012'
def symbolic(w):
    out=[(0,0,0,{})]
    for char in w:
        s,r,e,D=out[-1]
        if char=='1':
            sign=1-2*s
            e+=sign
            D={(a,k+sign):v for (a,k),v in D.items()}
            k=(r,0 if sign==1 else -1)
            D[k]=D.get(k,0)+sign
            D={k:v for k,v in D.items() if v}
        elif char=='2':
            assert(s,r) in ((0,0),(1,1))
            r^=1
        out.append((s^1,r,e,D))
    return out
def difference(A,B,shift=0):
    return tuple(sorted(((i,k-shift),A.get((i,k),0)-B.get((i,k),0))
                        for i,k in A.keys()|B.keys() if A.get((i,k),0)!=B.get((i,k),0)))
def aug(D):
    return tuple(sum(v for (a,_),v in D if a==i) for i in (0,1))
def Dshift(k,s=1):
    return {(0,k):-s,(1,k):s}
S=symbolic(W)
assert S[-1]==S[0]
mixed=defaultdict(set)
equal=0
mono=Counter()
for i,j in combinations(range(len(W)),2):
    p,q=S[i],S[j]
    if p[:2]!=q[:2]: continue
    if p[2]>q[2]: p,q=q,p
    gap=q[2]-p[2]
    if '2' not in W[i:j] and gap in (1,2):
        assert set(W[i:j])=={'0','1'} and all(x!=y for x,y in zip(W[i:j],W[i+1:j]))
        assert j-i==2*gap
        mono[gap]+=1
        continue
    assert gap in (0,1,2,3)
    d=difference(p[3],q[3],p[2] if gap else 0)
    if gap:
        mixed[gap].add(d)
    else:
        equal+=1
        E=dict(d)
        K=sorted(set(k for _,k in E))
        assert len(K) in (1,2) and all(E.get((0,k))==-E.get((1,k)) and abs(E[(1,k)])==1 for k in K)
        assert len(K)==1 or K[1]-K[0]==2
assert equal==28 and mono=={1:15,2:5}
ledger={g:Counter(map(aug,R)) for g,R in mixed.items()}
assert ledger=={
  1: {(-1,0):4,(1,-2):4,(0,-1):3,(2,-3):1,(-2,1):1},
  2: {(-1,-1):3,(0,-2):2,(1,-3):1,(-2,0):1},
  3: {(-1,-2):2,(-2,-1):1,(0,-3):1}}
for w,base,linear,constant in [
    (CW,(1,2),-1,{(0,-1):-1,(0,0):-1,(1,0):1}),
    (CCW,(2,1),1,{(0,1):-1,(1,0):1,(1,1):1})]:
    R=symbolic(w)
    assert R[-1]==(0,0,linear,constant)
    for i,j in combinations(range(8),2):
        if R[i][:2]==R[j][:2]:
            x,y=aug(difference(R[i][3],R[j][3]))
            assert abs(x*base[0]+y*base[1]) in (1,2)
print('Exact Laurent replay:', equal, 'pure pairs,', dict(mono), 'monochrome gap counts,', {g:len(R) for g,R in mixed.items()})
print('Mixed augmentation multiplicities:', {g:sorted(x.items()) for g,x in ledger.items()})

def case(T,Ti,n0,n1,a,b):
    def add(x,y):return (x[0]+y[0])%n0,(x[1]+y[1])%n1
    def neg(x):return -x[0]%n0,-x[1]%n1
    def run(w,x):
        s=r=0;t=(0,0,x);seen={t}
        for i,ch in enumerate(w):
            a0,b0=(a,b)[r],None
            if ch=='1':x=add(T(x),a0) if not s else Ti(add(x,neg(a0)))
            if ch=='2':
                assert (s,r) in ((0,0),(1,1))
                r^=1
            s^=1
            z=s,r,x
            if i==len(w)-1:return z==t
            if z in seen:return False
            seen.add(z)
        assert False
    u,v=a[0],b[0]
    ws=[CW] if v==2*u%n0 else [CCW] if u==2*v%n0 else [W]
    for x in product(range(n0),range(n1)):
        if run(ws[0],x):return len(ws[0])
    raise AssertionError((n0,n1,a,b,ws[0]))

results=Counter()
for r,p in [(5,11),(7,29),(11,23),(25,101)]:
    lam=next(x for x in range(2,p) if pow(x,r,p)==1 and all(pow(x,k,p)!=1 for k in range(1,r)))
    li=pow(lam,-1,p)
    def T(x):return x[0],(lam*x[1])%p
    def Ti(x):return x[0],(li*x[1])%p
    for m in [3,5,7,9]:
        for u,v in product(range(1,m),repeat=2):
            results[r,case(T,Ti,m,p,(u,0),(v,1))]+=1
def T5(x):return x[0],(x[1]+x[0])%5
def T5i(x):return x[0],(x[1]-x[0])%5
for u,v in product(range(1,5),repeat=2):
    if u==v:continue
    for a,b in product(range(5),repeat=2):
        results['unipotent J=5',case(T5,T5i,5,5,(u,a),(v,b))]+=1
print('Actual independent finite controls:', sorted(results.items(),key=str))

# When (T^3-I)a=(T^3-I)b=δ and Tδ=δ, replacing t^{3q+r} on either mark
# by t^r plus qδ introduces zero total correction for EVERY gap-three row.
# The remaining four RHS values, relative to -(1+t+t^2)b, are a parallelogram.
parallelogram=set()
baseline={(1,k):-1 for k in range(3)}
for R in mixed[3]:
    E=Counter()
    shift=0
    for (i,k),c in R:
        q,r=divmod(k,3)
        E[i,r]+=c
        shift+=q*c
    assert shift==0
    parallelogram.add(difference(dict(E),baseline))
assert parallelogram=={
 (),difference(Dshift(0),{}),difference(Dshift(2),{}),
 difference(Dshift(0)|Dshift(2),{})}

# Exhaustive finite tests of the simple integer weight bound, plus all
# patterns on C3×C5 where the small-image case can have projected 5-torsion.
def profile(A,B,neg,add):
    a2,b2=add(A,A),add(B,B)
    b3=add(b2,B)
    if A==b2 or B==a2:return
    eq=(A==neg(B),a2==b3,A==b3,A==neg(b2),B==neg(a2),b3==add(B,neg(B)))
    assert sum(x*y for x,y in zip(eq,(3,1,1,2,1,1)))<=4
    if eq[0]: assert not any(eq[3:])
    elif not eq[5]: assert 2*eq[3]+eq[4]<=2 and sum(eq[1:3])<=1
    elif A!=B: assert not any(eq[1:5])
for n in range(3,102,2):
    for a,b in product(range(1,n),repeat=2):
        profile(a,b,lambda x:-x%n,lambda x,y:(x+y)%n)
Q=list(product(range(3),range(5)))
for a,b in product(Q[1:],repeat=2):
    profile(a,b,lambda x:(-x[0]%3,-x[1]%5),lambda x,y:((x[0]+y[0])%3,(x[1]+y[1])%5))

def test_general(mod,T,Ti,points,a,b,ratio=None):
    def add(x,y):return tuple((i+j)%m if m else i+j for i,j,m in zip(x,y,mod))
    def neg(x):return tuple(-i%m if m else -i for i,m in zip(x,mod))
    def run(w,x):
        s=r=0;first=(0,0,x);vis={first}
        for i,z in enumerate(w):
            if z=='1':
                c=(a,b)[r]
                x=add(T(x),c) if not s else Ti(add(x,neg(c)))
            elif z=='2':
                assert (s,r) in ((0,0),(1,1));r^=1
            s^=1
            v=(s,r,x)
            if i==len(w)-1:return v==first
            if v in vis:return False
            vis.add(v)
    w=CW if ratio==1 else CCW if ratio==2 else W
    assert any(run(w,x) for x in points),(mod,a,b,w)
    return len(w)
def J4(x):
    return tuple((x[k]+x[k-1])%3 if 0<k<4 else x[k] for k in range(len(x)))
def J4i(x):
    return tuple(sum((-1)**(k-i)*x[i] for i in range(k+1))%3 if k<4 else x[k] for k in range(len(x)))
C3=list(product(range(3),repeat=4))
Z=Counter()
for a,b in product(C3,repeat=2):
    if a[0] not in [1,2] or a[0]!=b[0] or a[1:3]==b[1:3]:continue
    Z['Jordan4 equal projected, J3=3',test_general([3]*4,J4,J4i,C3,a,b)]+=1
C15=list(product(*([range(3)]*4+[range(5)])))
for U,V in product(Q[1:],repeat=2):
    A=(U[0],0,0,0,U[1]);B=(V[0],1,0,0,V[1])
    ratio=1 if V==(2*U[0]%3,2*U[1]%5) else 2 if U==(2*V[0]%3,2*V[1]%5) else None
    Z['Jordan4 times C5, J3=3',test_general([3]*4+[5],J4,J4i,C15,A,B,ratio)]+=1
def shear(x):return x[0]+x[1],x[1]
def sheari(x):return x[0]-x[1],x[1]
p=[(0,y) for y in range(-6,7)]
for u,v in product(range(-5,6),repeat=2):
    if not u or not v or u==v:continue
    ratio=1 if v==2*u else 2 if u==2*v else None
    Z['infinite integer shear',test_general([0,0],shear,sheari,p,(0,u),(0,v),ratio)]+=1
print('Small-third-image and infinite-action controls:', sorted(Z.items()))
