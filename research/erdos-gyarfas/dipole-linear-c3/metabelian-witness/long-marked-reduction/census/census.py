"""Explore finite marked quotients by canonical column HNF."""
import json
import re
import sys
from itertools import combinations
from pathlib import Path
C=json.loads(Path(sys.argv[1]).read_text())
D=set()
for _,_,w,_ in C:
    s=[];x=y=0
    for i,l in enumerate(w):
        s.append((i%2,x,y))
        x+=(-1)**i*(l==1);y+=(-1)**i*(l==2)
    for (u,x,y),(v,p,q) in combinations(s,2):
        if u!=v or (x,y)==(p,q):continue
        z=(x-p,y-q);D.add(max(z,(-z[0],-z[1])))
assert len(D)==35
lean = Path(__file__).with_name("MarkedCensus.lean").read_text()
table = lean.split("def displacements", 1)[1].split("def palettes", 1)[0]
assert {(int(a),int(b)) for a,b in re.findall(r"\((-?\d+),(-?\d+)\)", table)} == D
G=[((1,0),(0,1)),((0,1),(1,0)),((-1,0),(-1,1)),((-1,1),(-1,0)),((0,-1),(1,-1)),((1,-1),(0,-1))]
total=0; unresolved=[]
for h in range(1,50):
    count=0;groups=[]
    for a in range(1,h+1):
        if h%a:continue
        d=h//a
        for b in range(a):
            def inL(z):
                x,y=z
                return y%d==0 and (x-b*(y//d))%a==0
            def t(x,y):return tuple(x[i]+y[i] for i in (0,1))
            def m(k,x):return tuple(k*y for y in x)
            def order(x):
                return next(k for k in range(1,h+1) if inL(m(k,x)))
            def passg(X,Y):
                if all(not inL(t(m(i,X),m(j,Y))) for i,j in D):return True
                if order(X)==h:
                    for k,span in [(-3,12),(-2,9),(-1,7),(0,2),(1,2),(2,7),(3,9),(4,12)]:
                        if h>span and inL(t(Y,m(-k,X))):return True
                K=order(Y)
                if K in (2,3) and h//K>(3 if K==2 else 4):return True
                return False
            if h!=1 and not any(passg(X,Y) for X,Y in G):
                groups.append((a,b,d))
            count+=1
    total+=count
    unresolved.extend((h,a,b,d) for a,b,d in groups)
    if groups: print(h,len(groups),count,groups)
assert total==1987 and len(unresolved)==112
assert max(h for h,a,b,d in unresolved)==27
print('total',total,'remaining marked kernels',len(unresolved),'maximum unresolved order',27)
