#!/usr/bin/env python3
from collections import Counter
from itertools import product
from pathlib import Path
import sys

L=(0,2,1,3); R=(0,3,1,2); tau=(0,1,3,2)
book=[[]]+[[(x,y)] for x in range(5) for y in range(5) if abs(x-y)<=1]
book += [[(i,i+1),(i+1,i)] for i in range(4)]
index={frozenset(row):i for i,row in enumerate(book)}
def cap(rows):
    rows=set(rows)
    return index[frozenset(p for p in rows if not any(p!=q and p[0]<=q[0] and p[1]<=q[1] for q in rows))]
def xy(s,r):
    a,b=s;c,d=r
    return min(4,a+c,1+b+d),min(4,b+d,1+a+c)
def psub(m,roles):
    return sum(((m>>j)&1)<<i for i,j in enumerate(roles))
def aswords(points):
    w=[0]*4
    for i in points:w[i//64]|=1<<(i%64)
    return w
def point(role,vals,perm):
    z=[0]*6
    end=1
    for j,v in zip(role[:-1],vals):
        z[j]=perm[v];end^=v
    z[role[-1]]=perm[end]
    return tuple(z)
def old(q,role):
    a,b=divmod(q,16)
    return point(role,[2*(a>>j&1)+(b>>j&1) for j in range(4)],R)
def flip(z):
    return tuple(tau[c] for c in z)
def add(x,y):
    return tuple(a^b for a,b in zip(x,y))
small={}
for line in Path(sys.argv[1]).read_text().splitlines():
    k,f,*codes=line.split()
    if k in ("2","4"):small[int(k),int(f,16)]=list(map(int,codes))
counts=Counter()
for line in Path(sys.argv[2]).read_text().splitlines():
    omit,s,side,left,mask,*args=map(lambda x:int(x,16),line.split())
    assert len(args)==71
    known=args[:4]; knowncuts=args[4:20]; cutout=args[20:51]; maskout=args[51:55]; demand=args[55:]
    gsmall=[j for j in range(6) if (s>>j)&1]
    gfive=[j for j in range(6) if j!=omit]
    efive=list(range(1,6))
    emono=[point([0,1],[q],L) for q in range(4) if left>>q&1]
    comp=[point(gsmall,[q&3,(q>>2)&3,q>>4],L) for q in range(64) if mask>>q&1]
    gu=[old(q,gfive) for q in range(256)]
    eu=[old(q,efive) for q in range(256)]
    use=[i for i in range(256) if known[i//64]>>(i%64)&1]
    if side:
        Q0={add(eu[i],w) for i,w in product(use,emono)}
        Q=Q0|{flip(x) for x in Q0}
        bad=(q for q in range(256) if all(add(v,w) not in Q for v,w in product((gu[q],gu[q^(q>>4)]),comp)))
    else:
        Q0={add(gu[i],w) for i,w in product(use,comp)}
        Q=Q0|{flip(x) for x in Q0}
        bad=(q for q in range(256) if all(add(v,w) not in Q for v,w in product((eu[q],eu[q^(q>>4)]),emono)))
    assert aswords(bad)==maskout,(omit,s,side)
    actual=[]
    for m in range(1,32):
        if side:
            f=m>>1
            r=book[small[2,left][m&3]]
        else:
            f=psub(m,gfive);r=book[small[4,mask][psub(m,gsmall)]]
        u=book[knowncuts[f]] if f<16 else [(b,a) for a,b in book[knowncuts[31^f]]]
        actual.append(cap(xy(a,b) for a,b in product(u,r)))
    assert actual==cutout
    wanted=[]
    for m in range(16):
        ass=(gfive if side else efive)[:-1]
        x=sum((m>>j&1)<<k for j,k in enumerate(ass))
        opts=[]
        for i,(a,b) in enumerate(r[0] for r in book[1:14]):
            hit=True
            for z in (x,x|(1<<(omit if side else 0))):
                if not z:continue
                d=book[small[4,mask][psub(z,gsmall)]] if side else book[small[2,left][z&3]]
                hit &= any(u+c>=4 and v+d>=4 for (u,v),(c,d) in product([xy((a,b),p) for p in d],book[actual[z-1]]))
            if hit:opts.append((4-a,4-b))
        wanted.append(cap(opts))
    assert wanted==demand,(omit,s,side)
    counts[omit,s,side]+=1
assert sorted(counts.values())==[128]*16,counts
print("independent physical old-code, colour, actual cut and demand checks:",sum(counts.values()),sorted(counts.items()))
