#!/usr/bin/env python3
# Exact integer noncommuting Magnus coefficients. No external package.
from collections import defaultdict
import sys
P = "0102102021021201202012"
Q = "0102101201201021012012"
def mul(x,y,cap):
    out = defaultdict(int)
    for u,a in x.items():
        for v,b in y.items():
            if len(u)+len(v)<=cap:
                out[u+v] += a*b
    return {u:a for u,a in out.items() if a}
def expansion(word,cap):
    x={'':1}
    for j,port in enumerate(word):
        if port=='0':
            continue
        if j%2==0:
            y={'':1,port:1}
        else:
            y={port*i:(-1)**i for i in range(cap+1)}
        x=mul(x,y,cap)
    return x
def reduced(w):
    out=[]
    for p in w:
        if out and p==out[-1]:
            out.pop()
        else:
            out.append(p)
    while len(out)>1 and out[0]==out[-1]:
        out=out[1:-1]
    return ''.join(out)
assert expansion(P,4)=={'':1}
assert expansion(Q,3)=={'':1}
closed=reduced(P+Q+P[::-1]+Q[::-1])
assert closed=="20210212012020120102101201201021010210212012020120102102101201021021"
assert len(closed)==68 and all(a!=b for a,b in zip(closed,closed[1:]+closed[:1]))
assert expansion(closed,8)=={'':1}
print("length",len(closed),"truncation through degree 8 vanishes")
for tag, w, cap in [('P',P,5),('Q',Q,4),('W',closed,9)]:
    v=expansion(w,cap)
    print(tag,'degree',cap,'terms',len(v)-1,'max abs',max(abs(a) for s,a in v.items()))
    assert len(v)>1, (tag, cap)

def commutator(a,b):
    return a+b+a[::-1]+b[::-1]
def rotate(word,i):
    return word[i:]+word[:i]
def collect(word):
    x=y=z=0
    for j,c in enumerate(word):
        e=(-1)**j
        if c=="1":
            x+=e
            z-=y*e
        elif c=="2":
            y+=e
    return x,y,z
a,b="01021020","010210212012"
c,d="01012010","01021201201020"
assert [collect(w) for w in (a,b,c,d)]==[(0,0,1),(0,0,0),(-1,1,-1),(0,0,0)]
assert rotate(reduced(commutator(a,b)),15)==P
assert rotate(reduced(commutator(c,d))[::-1],5)==Q
print("explicit commutator certificates pass")
