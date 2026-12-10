"""A direct witness formula: no data files from the search are used."""
from itertools import product
from pathlib import Path
import json
V=list(product(range(3),repeat=2))
ix={x:i for i,x in enumerate(V)}
def plus(x,y):return tuple((a+b)%3 for a,b in zip(x,y))
def sc(a,v):return tuple(a*x%3 for x in v)
def A(x):return x[1],sum(x)%3
def B(x):return 2*x[1]%3,(2*x[0]+x[1])%3
def cross(x,d):
    y=plus(A(x),d);z=plus(x,y);e=plus(y,sc(-1,B(x)))
    return (ix[x],9+ix[y],18+ix[z]),ix[e]
dirs=(
    ((0,1),(1,2),(1,1),(1,0)),
    ((1,0),(1,2),(1,1),(0,1)),
    ((0,1),(1,2),(1,0),(1,1)),
)
def literal():
    T=[[]for _ in range(13)]
    for l in range(3):
        for r,w in enumerate(dirs[l]):
            T[r]+=list(set(tuple(sorted(ix[plus(s,sc(i,w))]+9*l for i in range(3)))for s in V))
    X=[[]for _ in range(9)]
    for d,x in product(V,repeat=2):
        t,e=cross(x,d);T[4+ix[d]].append(t);X[e].append(t)
    Y=[]
    for a,b in V:
        C=[cross(((a+2*(u-1)-v*b)%3,(u*b+u-1+v)%3),(u,v))[0]
           for u in (1,2)for v in range(3)]
        for l in range(3):
            E=set(range(9*l,9*l+9))-{t[l]for t in C[:6]}
            assert len(E)==3;C.append(tuple(sorted(E)))
        Y.append(C)
    # Literal labels are a bijection to normalized projective triples.
    K=sorted(set(tuple((p*next(q for q in t if q))%3 for p in t)
                 for t in product(range(3),repeat=3) if any(t)))
    mask0={x for x in K if x[-1]==0};mask1={x for x in K if x[1]==0}
    roles=[None]*13
    for js,S in (((0,1,2),mask0-mask1),((3,),mask0&mask1),((4,5,6),mask1-mask0),
                 (range(7,13),set(K)-mask0-mask1)):
        for i,p in zip(js,sorted(S),strict=True):roles[i]=p
    return {'parallel':[sorted(C)for C in T], 'labels':roles, 'lines':[(0,0,1),(0,1,0)],
            'orthogonal':[[sorted(C)for C in R]for R in (X,Y)]}
def norm(v):
    return (v['parallel'],v['labels'],v['lines'],[sorted(R)for R in v['orthogonal']])
if __name__=='__main__':
    v=json.loads(json.dumps(literal()))
    source=json.loads(Path('WITNESS.json').read_text())
    assert norm(v)==norm(source)
    print('PASS solver-free affine formula matches archived incidence up to resolution order')
