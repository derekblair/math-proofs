from pathlib import Path
from itertools import combinations,product
import json
here=Path(__file__).resolve().parent
R=json.loads((here/'class2-companion-models.json').read_text())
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
def check(p,t,F,L,c,z,W):
    assert len(W) in (4,8,16,32,64,128)
    H={(i*L[0]%p,i*L[1]%p,i*c%p,i*z%p)for i in range(p)} if t==1 else {
        (i*L[0]%p,i*L[1]%p,j,(i*c+j*z)%p)for i,j in product(range(p),repeat=2)}
    V=[];g=(0,0,0,0)
    xw=yw=zw=0
    for a,b in zip(W,W[1:]+W[:1]):
        V.append((a,g));g=powerfree_product(g,E[a,b],*F,p)
        zw+=xw*E[a,b][1];xw+=E[a,b][0];yw+=E[a,b][1]
    assert g in H and (xw,yw,zw)==(0,0,0)
    for (a,x),(b,y) in combinations(V,2):
        if a==b:
            q=powerfree_product(y,tuple(-v for v in x),*F,p)
            assert q not in H
B={
 5:{((1,0),(0,1)),((1,1),(1,4)),((1,2),(1,2)),((1,3),(1,3)),((1,4),(1,1)),((0,1),(1,0))},
 7:{((1,0),(0,1)),((1,6),(1,1)),((0,1),(1,0))}
}
for p in (7,):
    a=R[str(p)];seen=set()
    for L,F,t,c,z,i in a['cases']:
        C=tuple(L),tuple(F),t,c,z
        assert C not in seen and 0<=i<len(a['words'])
        seen.add(C)
        check(p,t,F,L,c,z,a['words'][i])
    assert seen=={(L,F,t,c,z)for (L,F),t,c,z in product(B[p],(1,2),range(p),range(p))}
    print(p,len(seen),'exponent-p Lie subgroup models verified with trivial integral class-two return')
