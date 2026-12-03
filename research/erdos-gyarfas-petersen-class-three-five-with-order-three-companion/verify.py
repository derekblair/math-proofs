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

def check(p,t,F,L,c,z,u,W):
    assert len(W) in (4,8,16,32,64,128,256)
    H={(i*L[0]%p,i*L[1]%p,i*c%p,i*z%p) for i in range(p)} if t==1 else {
        (i*L[0]%p,i*L[1]%p,j,(i*c+j*z)%p) for i,j in product(range(p),repeat=2)}
    ui=tuple(-x for x in u)
    H={powerfree_product(powerfree_product(u,h,*F,p),ui,*F,p) for h in H}
    Hlow={h[:3] for h in H}
    I=(0,1)+(0,)*14; f=I; g=(0,0,0,0); R=[]; x=y=z=0
    l,m=L
    if m>p//2:m-=p
    for a,b in zip(W,W[1:]+W[:1]):
        R.append((a,g,x,y,z))
        h=E[a,b]
        f=magnus_step(f,*h[:2])
        g=powerfree_product(g,h,*F,p)
        z+=x*h[1];x+=h[0];y+=h[1]
    assert x==y==0
    if t==1: assert f==I and g==(0,0,0,0) and z==0
    else: assert z%p!=0 and z%3==0 and g in H
    for (s,h,a,b,c),(t0,j,a0,b0,c0) in combinations(R,2):
        if s!=t0:continue
        x,y=a0-a,b0-b
        z=c0-c-x*b
        dif=powerfree_product(j,tuple(-w for w in h),*F,p)
        if x or y:
            assert x%p!=0 or y%p!=0
            if (x*m-y*l)%p==0:
                assert x*m-y*l==0
                if t==1: assert dif[:3] not in Hlow
                else: assert dif not in H
        elif z:
            if t==2: assert dif not in H
            else: assert z%p!=0
        else:
            assert dif[:3]==(0,0,0) and dif[3]!=0
    return True

B={((1, 0), (0, 1)), ((0, 1), (1, 0)), ((1, 1), (1, 4)), ((1, 4), (1, 1)), ((1, 3), (1, 3))}
seen=set()
for L,F,t,c,z,u,i in R['cases']:
    C=tuple(L),tuple(F),t,c,z
    assert C not in seen and 0<=i<len(R['words'])
    assert len(u)==4 and all(0<=x<5 for x in u)
    seen.add(C)
    assert check(5,t,F,L,c,z,u,R['words'][i])
assert seen=={(L,F,t,c,z)for (L,F),t,c,z in product(B,(1,2),range(5),range(5))}
print(len(seen),'five-primary residual high-exponent models with order-three commutator companions checked')
