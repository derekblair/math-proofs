from pathlib import Path
from collections import deque
import json
from chart_forms import R,cover,literal_lift,verify_square

r=json.loads(Path(__file__).with_name('chart.json').read_text())
i,k=r['first'],r['second']
assert (i,k)==(7,61236)
X=cover(R[i])
H=literal_lift(X,tuple(k//3**j%3 for j in range(16)))
# Rebuild the 46-dimensional chord-coordinate system on the actual 90-vertex graph.
E=[]
for (a,b),(j,s) in X.items():
    if s==1:
        c=k//3**j%3 if j>=0 else 0
        E.extend((3*a+w,3*b+(w+c)%3) for w in range(3))
par=list(range(90))
D={}
def root(a):
    while par[a]!=a:
        a=par[a]
    return a
total=0
for a,b in E:
    u,v=root(a),root(b)
    if u!=v:
        par[u]=v
        c=-1
    else:
        c=total
        total+=1
    D[a,b]=(c,1)
    D[b,a]=(c,-1)
assert set(D)==H and total==46

def inc(P):
    z=[0]*46
    for a,b in zip(P,P[1:]):
        i,s=D[a,b]
        if i>=0:
            z[i]=(z[i]+s)%3
    return tuple(z)

def route(C,a,b):
    p=C.index(a)
    W=[a]
    while W[-1]!=b:
        p=(p+1)%len(C)
        W.append(C[p])
    return W

def add(u,v):
    return tuple((x+y)%3 for x,y in zip(u,v))

def neg(u):
    return tuple(-x%3 for x in u)

basis={}
def reduce(x):
    for j,z in sorted(basis.items()):
        c=x[j]
        if c:
            x=add(x,tuple(-c*t%3 for t in z))
    return x

def insert(x):
    x=reduce(x)
    j=next((i for i,a in enumerate(x)if a),None)
    if j is not None:
        basis[j]=tuple(a*x[j]%3 for a in x)

for A,B,P,Q in r['cycle_charts']:
    verify_square(H,(4,A,B,P,Q))
    insert(inc(A+A[:1]))
    insert(inc(B+B[:1]))
A,B,P,Q=r['target']
verify_square(H,(4,A,B,P,Q))
z=add(add(inc(route(A,P[0],Q[0])),inc(Q)),
      neg(add(inc(route(B,P[-1],Q[-1])),inc(P))))
assert not any(reduce(z))
assert len(r['cycle_charts'])==22 and len(basis)==29
print('rank 29: target connector return is forced to zero')
