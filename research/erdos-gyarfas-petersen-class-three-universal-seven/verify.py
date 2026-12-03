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

def check(p,t,F,L,c,z,iub,W):
    assert len(W) in (4,8,16,32,64,128)
    H={(i*L[0]%p,i*L[1]%p,i*c%p,i*z%p) for i in range(p)} if t==1 else {
        (i*L[0]%p,i*L[1]%p,j,(i*c+j*z)%p) for i,j in product(range(p),repeat=2)}
    neg=tuple(-x for x in iub)
    H={powerfree_product(powerfree_product(iub,h,*F,p),neg,*F,p) for h in H}
    I=(0,1)+(0,)*14;f=I
    V=[];g=(0,0,0,0);xw=yw=zw=0
    for a,b in zip(W,W[1:]+W[:1]):
        V.append((a,g,xw,yw,zw))
        g=powerfree_product(g,E[a,b],*F,p)
        f=magnus_step(f,*E[a,b][:2])
        zw+=xw*E[a,b][1];xw+=E[a,b][0];yw+=E[a,b][1]
    assert g in H and (xw,yw,zw)==(0,0,0) and f==I
    collisions=[]
    for (a,x,a1,a2,a3),(b,y,b1,b2,b3) in combinations(V,2):
        if a==b:
            q=powerfree_product(y,tuple(-v for v in x),*F,p)
            if q in H:
                raise AssertionError("repeated seven-primary coset")
    return True

B={((1,0),(0,1)),((1,6),(1,1)),((0,1),(1,0))}
seen=set()
for L,F,t,c,z,g,i in R['cases']:
    C=tuple(L),tuple(F),t,c,z
    assert C not in seen and 0<=i<len(R['words'])
    assert len(g)==4 and all(0<=x<7 for x in g)
    seen.add(C)
    assert check(7,t,F,L,c,z,g,R['words'][i])
assert seen=={(L,F,t,c,z)for (L,F),t,c,z in product(B,(1,2),range(7),range(7))}
print(len(seen),'seven-primary models checked with universal class-three closure')
