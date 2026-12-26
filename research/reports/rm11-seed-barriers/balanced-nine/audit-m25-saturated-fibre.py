"""Independent meet on the exact inverse values at forbidden fibres."""
from itertools import product
from collections import defaultdict
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text().split()
assert s[0]=='rep' and len(s)==65
F=list(map(int,s[1:33]))
A=list(map(int,s[33:]))
menu={6,-2,-10,-18,-6,2,10,18}
T=[0]*32
Z=[]
for y,a in enumerate(A):
    if a:
        opts=sorted((a*((a-b)//3),(a-b)//3) for b in menu if (a-b)%3==0)
        assert len(opts)==1 or opts[0][0]<opts[1][0]
        T[y]=opts[0][1]
    else:
        Z.append(y)
assert len(Z)==12 and sum(a*t for a,t in zip(A,T))==2304
X=[x for x,f in enumerate(F) if not f]
def sign(x,y):return 1-2*((x&y).bit_count()%2)
def ff(xs,ys,vals):
    return tuple(sum(sign(x,y)*v for y,v in zip(ys,vals)) for x in xs)
targets=ff(X,range(32),T)
left=defaultdict(list)
for u in product((-6,-2,2,6),repeat=6):
    left[ff(X,Z[:6],u)].append(u)
all_pairs=0
int_pairs=0
positive=0
for v in product((-6,-2,2,6),repeat=6):
    key=tuple(-p-q for p,q in zip(targets,ff(X,Z[6:],v)))
    for u in left[key]:
        all_pairs+=1
        t=T[:]
        for y,value in zip(Z,u+v):
            t[y]=value
        vals=ff(range(32),range(32),t)
        assert all(vals[x]==0 for x in X)
        if any(x%32 for x in vals):
            continue
        int_pairs+=1
        C=[x//32 for x in vals]
        if all(c*f>=0 and abs(c)<=4 for c,f in zip(C,F)) and sum(map(abs,C))==18:
            positive+=1
assert positive==0
print("zero-fibre matches",all_pairs,"integer inverse rows",int_pairs,"feasible projected profiles",positive)
