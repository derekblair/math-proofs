from pathlib import Path
from itertools import combinations,product
import json
here=Path(__file__).resolve().parent
R=json.loads((here/'models.json').read_text())
arms=((0,2,1),(0,3,4,1),(0,5,6,1))
E={}
for j,U in enumerate(arms):
    for k,(a,b) in enumerate(zip(U,U[1:])):
        g=(int(k==0 and j==1),int(k==0 and j==2),0,0)
        E[a,b]=g
        E[b,a]=tuple(-x for x in g)
def powerfree_product(u,v,A,B,p):
    a,b,c,d=u
    x,y,z,w=v
    r=a*y-b*x
    U=A*a+B*b;V=A*x+B*y
    exact=(a+x,b+y,c+z+r*pow(2,-1,p),
           d+w+(c*V-z*U)*pow(2,-1,p)+r*(V-U)*pow(12,-1,p))
    return tuple(x%p for x in exact)
def magnus_step(g,x,y):
    # Work in Z<X,Y>/(degree>=4), with bits 0=X, 1=Y,
    # leading sentinel bit 1; index 1 is the constant coefficient.
    if x==y==0:return g
    s=(x or y)
    b=int(bool(y))
    out=list(g)
    for j in range(2,16):
        i=j;k=1
        while i>1 and i&1==b:
            i>>=1
            k*=s
            out[j]=(out[j]+k*g[i])
            if s==1:break
    return tuple(out)

def magnus_mul(x,y):
    n=len(x)
    return (0,)+tuple(sum(x[j>>i]*y[(1<<i)+(j&((1<<i)-1))]
        for i in range(j.bit_length())) for j in range(1,n))

def magnus_inv(x):
    b=[0,1]+[0]*(len(x)-2)
    for j in range(2,len(x)):
        b[j]=-sum(x[j>>i]*b[(1<<i)+(j&((1<<i)-1))]
            for i in range(j.bit_length()-1))
    return tuple(b)

from fractions import Fraction
from collections import Counter

def check(p,t,F,L,c,z,iub,W):
    assert len(W) in (4,8,16,32,64,128,256)
    H={(i*L[0]%p,i*L[1]%p,i*c%p,i*z%p) for i in range(p)} if t==1 else {
        (i*L[0]%p,i*L[1]%p,j,(i*c+j*z)%p) for i,j in product(range(p),repeat=2)}
    neg=tuple(-x for x in iub)
    H={powerfree_product(powerfree_product(iub,h,*F,p),neg,*F,p) for h in H}
    I=(0,1)+(0,)*14;f=I
    V=[];g=(0,0,0,0);xw=yw=zw=0
    for a,b in zip(W,W[1:]+W[:1]):
        V.append((a,g,f))
        g=powerfree_product(g,E[a,b],*F,p)
        f=magnus_step(f,*E[a,b][:2])
        zw+=xw*E[a,b][1];xw+=E[a,b][0];yw+=E[a,b][1]
    assert g in H and (xw,yw,zw)==(0,0,0) and f==I
    directions=set()
    for (a,x,u),(b,y,v) in combinations(V,2):
        if a==b:
            q=powerfree_product(y,tuple(-v for v in x),*F,p)
            if q in H:
                h=magnus_mul(v,magnus_inv(u))
                assert h[2:4]==(0,0)
                k=h[5]; a0=abs(k)
                assert a0>0 and h[4:8]==(0,k,-k,0)
                for p0 in (2,5):
                    while a0%p0==0:a0//=p0
                assert a0==1
                directions.add(tuple(Fraction(s,k) for s in h[8:]))
    assert len(directions)<=2
    return len(directions)

B={((1,0),(0,1)),((1,1),(1,4)),((1,2),(1,2)),((1,3),(1,3)),((1,4),(1,1)),((0,1),(1,0))}
seen=set(); hist=Counter()
for L,F,t,c,z,g,i in R['cases']:
    C=tuple(L),tuple(F),t,c,z
    assert C not in seen and 0<=i<len(R['words'])
    assert len(g)==4 and all(0<=x<5 for x in g)
    seen.add(C)
    hist[check(5,t,F,L,c,z,g,R['words'][i])]+=1
assert seen=={(L,F,t,c,z)for (L,F),t,c,z in product(B,(1,2),range(5),range(5))}
print(len(seen),'five-primary models checked with universal closure and arbitrary nonabelian companion')
print('Number of normalized collision classes:',sorted(hist.items()))
