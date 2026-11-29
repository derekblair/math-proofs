"""Replay each certificate with independent suffix powers and column-HNF tests."""
import json
import sys
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

D=int(sys.argv[1])
assert 3<=D<=8
basis=[(e,j) for e in range(3) for j in range(D)]
rows=json.loads(Path(sys.argv[2]).read_text())
seen={}; kinds=Counter()

def pack(d):
    return tuple(sorted((k,c) for k,c in d.items() if c))
def subtract(a,b):
    t=Counter(dict(a))
    t.subtract(dict(b))
    return pack(t)
def states(e,w):
    data=[]
    yield (0,e,())
    for i,label in enumerate(w):
        sign=(-1)**i
        if label==1:
            e+=sign
        if label==2:
            data.append((e,sign))
        j=0; f=Counter()
        for level,sense in reversed(data):
            f[level,(j+(0 if sense>0 else -1))%D]+=sense
            j+=sense
        yield (1-i%2,e,pack(f))

def dense(row, axes):
    t=dict(row)
    assert set(t).issubset(axes)
    return [t.get(x,0) for x in axes]

def contains(H,row,axes=basis):
    if not row:
        return True
    column=Matrix(dense(row,axes))
    return H is not None and hermite_normal_form(Matrix.hstack(H,column))==H
def child(H,row):
    c=[H[:,i] for i in range(H.cols)] if H is not None else []
    for t in range(D):
        c.append(Matrix(dense([((e,(j+t)%D),v) for (e,j),v in row],basis)))
    return hermite_normal_form(Matrix.hstack(*c))
def projected(H,q):
    if H is None:
        return None
    axes=[(e,j) for e in range(3) for j in range(q)]
    c=[]
    for col in range(H.cols):
        for shift in range(q):
            p=Counter()
            for i,(e,j) in enumerate(basis):
                p[e,(j+shift)%q]+=H[i,col]
            c.append(Matrix(dense(pack(p),axes)))
    return hermite_normal_form(Matrix.hstack(*c))
def orbit(H,e,m):
    assert 0<=e<=2 and m in (1,2,4,8,16)
    q=gcd(D,m)
    target=tuple(((e,j),m//q) for j in range(q))
    axes=[(i,j) for i in range(3) for j in range(q)]
    assert contains(projected(H,q),target,axes)
def visit(i,H):
    assert 0<=i<len(rows)
    if i in seen:
        assert seen[i]==H
        return
    seen[i]=H
    data=rows[i]
    if data[0]=='commuting':
        assert data==['commuting',0]
        for e in (0,1):
            assert contains(H,(((e,0),1),((e,1),-1),((e+1,0),-1),((e+1,1),1)))
        kinds['commuting']+=1
    elif data[0]=='orbit':
        _,e,m=data
        assert m>1
        orbit(H,e,m)
        kinds[f'orbit {m}']+=1
    elif data[0]=='augmentation-parallel':
        orbit(H,data[1],1)
        kinds['impossible fixed point']+=1
    elif data[0]=='parallel':
        _,e,a,b=data
        assert 0<=e<=2 and {a,b}=={0,2}
        p=list(states(e,[a]))[-1]
        q=list(states(e,[b]))[-1]
        assert p[:2]==q[:2] and contains(H,subtract(p[2],q[2]))
        kinds['parallel']+=1
    else:
        e,w,links=data
        assert len(w) in (4,8,16,32) and all(a!=b for a,b in zip(w,w[1:]+w[:1]))
        s=list(states(e,w))
        assert s[0][:2]==s[-1][:2] and all(0<=x[1]<=2 for x in s)
        assert contains(H,s[-1][2])
        ob=set()
        for a,b in combinations(s[:-1],2):
            if a[:2]!=b[:2]:
                continue
            d=subtract(a[2],b[2])
            assert d
            if d[0][1]<0:
                d=tuple((p,-v) for p,v in d)
            ob.add(d)
        assert len(ob)==len(links)
        kinds[f'word {len(w)}']+=1
        for d,j in zip(sorted(ob),links):
            assert not contains(H,d)
            K=child(H,d)
            assert K!=H
            visit(j,K)

visit(0,None)
assert len(seen)=={3:1227,4:1347,5:653,6:2992,7:720,8:1889}[D]==len(rows)
print(D,len(rows),dict(sorted(kinds.items())))
