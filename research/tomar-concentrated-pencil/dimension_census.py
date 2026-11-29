#!/usr/bin/env python3
from itertools import combinations, product
from math import prod

def norm(a):
    v = next(x for x in a if x)
    return tuple(x*v % 3 for x in a)

def plus(a,b,k=1):
    return tuple((x+k*y)%3 for x,y in zip(a,b))

P=sorted({norm(v) for v in product(range(3),repeat=3) if any(v)})
I={v:i for i,v in enumerate(P)}
lines=sorted({tuple(sorted((I[a],I[b],I[norm(plus(a,b))],I[norm(plus(a,b,2))])))
    for a,b in combinations(P,2)})
assert len(lines)==13
sets=list(map(frozenset,lines))
pairline={tuple(sorted((a,b))): B for B in sets for a,b in combinations(B,2)}
assert len(pairline)==78

forms=list(product((1,2),repeat=2))
codes=[{(x,y,(a*x+b*y)%3,(c*x+d*y)%3) for x,y in product(range(3),repeat=2)}
    for a,b in forms for c,d in forms if (a*d-b*c)%3]
assert len(codes)==8 and len({frozenset(c) for c in codes})==8
compat={w:tuple(k for k,c in enumerate(codes) if w in c) for w in product(range(3),repeat=4)}
for w,L in compat.items():
    count=w.count(0)
    assert len(L)==({1:2,4:8}.get(count,0))

i1=0; count1=0
for B in sets:
    rest=sorted(set(range(13))-B)
    for signs in product((1,2),repeat=8):
        w=[0]*13
        for j,s in zip(rest,(1,)+signs): w[j]=s
        mul=prod(len(compat[tuple(w[j] for j in C)]) for C in lines)
        assert mul==2**15
        count1+=1
        i1+=mul

dirs=[(1,0),(0,1),(1,1),(1,2)]
i2=0; count2=0
for q in range(13):
    pencil=[B for B in sets if q in B]
    idx={x:i for i,B in enumerate(pencil) for x in B if x!=q}
    assert len(idx)==12
    rest=sorted(idx)
    for signs in product((1,2),repeat=11):
        w=[(0,0)]*13
        for j,s in zip(rest,(1,)+signs):
            w[j]=tuple(s*t%3 for t in dirs[idx[j]])
        mul=1
        for C in lines:
            a,b=(tuple(w[x][k] for x in C) for k in (0,1))
            mul*=len(set(compat[a]) & set(compat[b]))
        assert mul==16
        count2+=1
        i2+=mul

frames=[(a,b,c,d) for a,b,c,d in product(range(13),repeat=4)
        if a!=b and c not in pairline[tuple(sorted((a,b)))] and
        all(d not in pairline[tuple(sorted((x,y)))] for x,y in ((a,b),(a,c),(b,c)))]
assert len(frames)==5616

def L(a,b): return pairline[tuple(sorted((a,b)))]
frame=frames[0]
known=set(frame); steps=[]
while len(known)<13:
    ps=list(combinations(sorted(known),2))
    new=None
    for (a,b),(c,d) in combinations(ps,2):
        if L(a,b)==L(c,d): continue
        (x,)=L(a,b)&L(c,d)
        if x not in known:
            new=(x,a,b,c,d)
            break
    assert new
    known.add(new[0]); steps.append(new)
for target in frames:
    m=dict(zip(frame,target))
    for x,a,b,c,d in steps:
        A,B=L(m[a],m[b]),L(m[c],m[d])
        assert A!=B
        (m[x],)=A&B
    assert len(set(m.values()))==13
    assert all(frozenset(m[x] for x in L0) in sets for L0 in sets)

n3=len(frames)*2**13//(26*24*18)
n2=i2-13*n3
n1=i1-4*n2-13*n3
n0=8**13-n1-n2-n3
assert [n0,n1,n2,n3]==[549647929344,107507712,372736,4096]
print("quotient frames",len(frames),"derived remaining points",len(steps))
print("1-spaces and incidences",count1,i1)
print("2-spaces and incidences",count2,i2)
print("homogeneous dimensions 0,1,2,3",n0,n1,n2,n3)
print("literal projective",n3*3**10,"of",72**13)
