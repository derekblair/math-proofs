"""Audit projected cycles and all split charts without the search programs."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json

from sympy import Matrix, eye, zeros
from sympy.matrices.normalforms import hermite_normal_form
from fields import allowed, offsets, trace

root=Path(__file__).resolve().parent
words,results=json.loads((root/"projections.json").read_text())
def tape(e,word):
    y=[];s=0
    yield (0,e,tuple(y))
    for c in word:
        assert c in (0,1,2)
        if c==1:
            e+=1-2*s
        if c==2:
            y.append((e,1-2*s))
        s=1-s
        assert 0<=e<=2
        yield s,e,tuple(y)
def universal(e,word):
    assert len(word)==32 and all(a!=b for a,b in zip(word,word[1:]+word[:1]))
    end=list(tape(e,word))[-1]
    assert end[:2]==(0,e)
    z=0;d=Counter()
    for level,sign in reversed(end[2]):
        d[level,z+(0 if sign==1 else -1)]+=sign
        z+=sign
    assert z==0 and not any(d.values())
for e,w in words:
    universal(e,list(map(int,w)))

direct=set()
sizes=(3,5,9,11,13,15,17,19,23,25,27)
expected={(q,a,x,y) for q in sizes for a in allowed(q) for x,y in offsets(q)}
for q,a,x,y,i,b in results:
    key=(q,a,x,y)
    assert key in expected and key not in direct
    direct.add(key)
    assert 0<=i<len(words) and 0<=b<q
    e,w=words[i]
    pts=list(trace(q,a,x,y,e,list(map(int,w)),b))
    assert len(pts)==33 and pts[0]==pts[-1] and len(set(pts[:-1]))==32

# Independent exact matrix interpretation of the formal B-slot action.
R=3
axes=[(e,j) for e in range(3) for j in range(2*R)]
I=eye(len(axes));T=zeros(len(axes))
for e in range(3):
    for j in range(2*R):
        k=j+1 if j not in (R-1,2*R-1) else (0 if j==R-1 else R)
        T[axes.index((e,k)),axes.index((e,j))]=1
    T[axes.index((e,R)),axes.index((e,R-1))]=1
assert abs(T.det())==1 and (T**R-I)**2==zeros(len(axes))
@lru_cache(maxsize=None)
def power(j):return T**j
def unit(e):return I[:,axes.index((e,0))]
def pack(col):
    return tuple((i,int(v)) for i,v in zip(axes,col) if v)
def vec(row):
    p=dict(row)
    assert set(p).issubset(axes)
    return Matrix([p.get(e,0) for e in axes])
@lru_cache(maxsize=512)
def states(e,w):
    points=[]
    for shore,level,y in tape(e,w):
        p=0;c=I[:,0]*0
        for ei,d in reversed(y):
            c+=d*power(p+(0 if d==1 else -1))*unit(ei)
            p+=d
        points.append((shore,level,c))
    return points
def HNF(H,cols):
    old=[H[:,j] for j in range(H.cols)] if H is not None else []
    return hermite_normal_form(Matrix.hstack(*old,*cols))
def contains(H,v):
    return not any(v) or H is not None and HNF(H,[v])==H
def check_chart(Q,a,x,y,rows):
    checked={}
    leaf=Counter()
    def rec(i,H):
        assert 0<=i<len(rows)
        if i in checked:
            assert checked[i]==H
            return
        checked[i]=H
        data=rows[i]
        if data[0] in ("orbit","augmentation-parallel"):
            e=data[1];m=data[2] if data[0]=="orbit" else 1
            assert 0<=e<=2 and m in (1,2,4,8,16)
            extra=power(m)-I
            want=sum((power(j)*unit(e) for j in range(m)),I[:,0]*0)
            assert contains(HNF(H,[extra[:,j] for j in range(extra.cols)]),want)
            leaf[f"orbit {m}"]+=1
            return
        e,b,w,links=data
        assert len(w) in (4,8,16,32) and all(j!=k for j,k in zip(w,w[1:]+w[:1]))
        assert 0<=b<Q
        K=list(trace(Q,a,x,y,e,w,b))
        assert K[0]==K[-1]
        B=states(e,tuple(w))
        assert B[0][:2]==B[-1][:2] and contains(H,B[-1][2])
        assert all(k[:2]==c[:2] for k,c in zip(K,B))
        diff=set()
        for i0,j0 in combinations(range(len(w)),2):
            if K[i0]!=K[j0]:
                continue
            f=pack(B[i0][2]-B[j0][2])
            assert f and not contains(H,vec(f))
            if f[0][1]<0:f=tuple((i,-v) for i,v in f)
            diff.add(f)
        assert len(diff)==len(links)
        leaf[f"word {len(w)}"]+=1
        for f,j in zip(sorted(diff),links):
            K1=HNF(H,[power(k)*vec(f) for k in range(2*R)])
            assert K1!=H
            rec(j,K1)
    rec(0,None)
    assert len(checked)==len(rows)
    return leaf

split=set();total=0;leaf_kinds=Counter()
for q,a,x,y,rows in json.loads((root/"split-charts.json").read_text()):
    k=(q,a,x,y)
    assert q in (3,5,9) and k in expected and k not in split|direct
    split.add(k)
    leaf_kinds.update(check_chart(q,a,x,y,rows))
    total+=len(rows)
reduced={k for k in expected if k[0]==15 and k[2]%5==k[3]%5==0}
assert direct|split|reduced==expected and not (direct|split)&reduced
assert (len(direct),len(split),len(reduced),total)==(2120,50,8,575)
print("Universal words",len(words),"finite projected witnesses",len(direct))
print("Split charts",len(split),"nodes",total,"kinds",dict(sorted(leaf_kinds.items())))
print("Remaining F15 pairs use the period-six reduction:",len(reduced))
