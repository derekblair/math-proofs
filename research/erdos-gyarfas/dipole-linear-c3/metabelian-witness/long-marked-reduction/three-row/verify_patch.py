import json,sys
from collections import Counter
from itertools import combinations
from pathlib import Path
from functools import lru_cache
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

E=5; D=12
def unit(e,i,d):
    return tuple(d if j==2*e+i else 0 for j in range(D))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def dense(row):return Matrix(row)
@lru_cache(None)
def append(H,row):
    c=tuple(H)+(row,)
    M=hermite_normal_form(Matrix(c).T)
    return tuple(tuple(map(int,M[:,i])) for i in range(M.cols))
def member(H,row):return append(H,row)==H

def trace(e,r,w):
    e0=e;r0=r
    es=[(0,e,r)]; marks=[]
    assert 0<=e<=E and 0<=r<=2
    for i,l in enumerate(w):
        assert l in (0,1,2)
        sign=1-2*(i%2)
        if l==1:e+=sign
        if l==2:
            old=r;r+=sign
            marks.append((i,e,min(old,r),sign))
        assert 0<=e<=E and 0<=r<=2
        es.append(((i+1)%2,e,r))
    ret=[]
    for pos,x in enumerate(es):
        gain=tuple(sum(s for i,e,r,s in marks if i<pos and 2*e+r==j) for j in range(D))
        ret.append(x+(gain,))
    return ret
data=json.loads(Path(sys.argv[1]).read_text()); seen={};C=Counter();span=0
def visit(j,H):
    global span
    assert 0<=j<len(data)
    if j in seen:
        assert seen[j]==H
        return
    seen[j]=H
    e,r,w,links=data[j]
    assert len(w) in (4,8,16,32) and all(u!=v for u,v in zip(w,w[1:]+w[:1]))
    rows=trace(e,r,w); assert rows[0][:3]==rows[-1][:3] and member(H, rows[-1][3])
    eq=set()
    for a,b in combinations(rows[:-1],2):
        if a[0]!=b[0]:continue
        span=max(span,abs(a[1]-b[1]))
        if a[:3]!=b[:3]:continue
        v=sub(a[3],b[3]);assert any(v)
        sparse=tuple(((i//2,i%2),x) for i,x in enumerate(v) if x)
        if sparse[0][1]<0:
            v=tuple(-x for x in v)
            sparse=tuple((a,-x) for a,x in sparse)
        eq.add(sparse)
    assert len(eq)==len(links)
    for s,k in zip(sorted(eq),links):
        z=dict(s)
        v=tuple(z.get((i//2,i%2),0) for i in range(D))
        hh=append(H,v);assert hh!=H
        visit(k,hh)
    C[len(w)]+=1
visit(0,())
assert len(seen)==len(data)==264 and span==4
print(len(data),span,dict(sorted(C.items())))
