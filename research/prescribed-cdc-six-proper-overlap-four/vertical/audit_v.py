#!/usr/bin/env python3
"""Independent exact four-visible terminal check of supplied V endpoint envelopes."""
from itertools import permutations, combinations_with_replacement
from pathlib import Path
import sys

def add_support(arr, p):
    x=0
    for i in range(4):
        x|=((arr>>i)&1)<<p[i]
    return x

def decode(col):
    return {i for i in range(64) if col>>i&1}

def transform(z,p):
    u,v=divmod(z,8)
    u|=(u.bit_count()%2)<<3
    v|=(1^(v.bit_count()%2))<<3
    return 8*(add_support(u,p)&7)+(add_support(v,p)&7)

C=[[]]+[[(i,j)] for i in range(5) for j in range(5) if abs(i-j)<=1]+[
    [(i,i+1),(i+1,i)] for i in range(4)]
def permute_C(c,p):
    cp=[None]*8
    for m,pc in enumerate(c):
        n=add_support(m,p)
        cp[min(n,15^n)]=pc if n<8 else [(b,a) for a,b in pc]
    return cp
def robust(a,b):
    return all(any(x+w>=4 and y+z>=4 for x,y in u for w,z in v)
               for u,v in zip(a[1:],b[1:]))

def allpal(z):
    u,v=divmod(z,8)
    return {8*p+q for p,q in ((u,v),(v,u),(u^v,v),(u,u^v),(v,u^v),(u^v,u))}

def relative_merge(f,g):
    rel=set().union(*(allpal(x^y) for x in f for y in g))
    for e in (1,2,3,4,5,6):
        if len({z^d for z in rel for d in (0,e,8*e,9*e)})!=64:return False
    return True

def main(path):
    states=[]
    for line in Path(path).read_text().splitlines():
        f,*c=map(lambda x:int(x,16),line.split())
        points=decode(f)
        assert max(sum(i//8==p for i in points) for p in range(8))==8
        assert max(sum(i%8==v for i in points) for v in range(8))<8
        states.append((points,[C[x] for x in c]))
    dis=ro=rr=0
    for (f,a),(g,b) in combinations_with_replacement(states,2):
        for p in permutations(range(4)):
            gp={transform(z,p) for z in g}
            if not f.isdisjoint(gp):continue
            dis+=1
            if robust(a,permute_C(b,p)):
                ro+=1
                if relative_merge(f,gp):
                    rr+=1
    print(len(states),'certified V-only orbits, disjoint',dis,'robust',ro,'relative-matching',rr)

if __name__=='__main__':main(sys.argv[1])
