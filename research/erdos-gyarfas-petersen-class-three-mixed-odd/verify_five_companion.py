from pathlib import Path
from itertools import combinations,product
import json
here=Path(__file__).resolve().parent
R=json.loads((here/'five-companion-models.json').read_text())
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
def check(t,F,L,c,z,iub,W):
    p=5
    assert len(W) in (4,8,16,32,64,128)
    H={(i*L[0]%p,i*L[1]%p,i*c%p,i*z%p) for i in range(p)} if t==1 else {
        (i*L[0]%p,i*L[1]%p,j,(i*c+j*z)%p) for i,j in product(range(p),repeat=2)}
    neg=tuple(-x for x in iub)
    H={powerfree_product(powerfree_product(iub,h,*F,p),neg,*F,p) for h in H}
    V=[];g=(0,0,0,0);xw=yw=zw=0
    for a,b in zip(W,W[1:]+W[:1]):
        V.append((a,g,xw,yw,zw))
        g=powerfree_product(g,E[a,b],*F,p)
        zw+=xw*E[a,b][1];xw+=E[a,b][0];yw+=E[a,b][1]
    assert g in H and (xw,yw,zw)==(0,0,0)
    collisions=[]
    for (a,x,a1,a2,a3),(b,y,b1,b2,b3) in combinations(V,2):
        if a==b:
            q=powerfree_product(y,tuple(-v for v in x),*F,p)
            if q in H:
                assert (a1,a2)==(b1,b2)
                k=abs(a3-b3)
                assert k>0
                collisions.append(k)
                for base in (2,5):
                    while k%base==0:k//=base
                assert k==1
    return collisions

B={((1,0),(0,1)),((1,1),(1,4)),((1,2),(1,2)),((1,3),(1,3)),((1,4),(1,1)),((0,1),(1,0))}
seen=set()
from collections import Counter
borrow=Counter()
for L,F,t,c,z,g,i in R['cases']:
    C=tuple(L),tuple(F),t,c,z
    assert C not in seen and 0<=i<len(R['words'])
    assert len(g)==4 and all(0<=x<5 for x in g)
    seen.add(C)
    coll=check(t,F,L,c,z,g,R['words'][i])
    if coll:borrow[tuple(sorted(set(coll)))]+=1
assert seen=={(L,F,t,c,z)for (L,F),t,c,z in product(B,(1,2),range(5),range(5))}
print(len(seen),'exact five-primary models verified with class-two companions')
print('Borrowed-marker cases by set of absolute central differences:', sorted(borrow.items()))
