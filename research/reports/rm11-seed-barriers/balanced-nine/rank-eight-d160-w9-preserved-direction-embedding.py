#!/usr/bin/env python3
"""Cover rank-preserving nine-site corrections by exact doubled-direction sets."""
from collections import Counter, deque
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
import runpy
import sys

p = runpy.run_path(str(Path(__file__).with_name(
    "rank-eight-d160-w9-affine-relation-profiles.py")))
rank = p["rank"]

def swap(v,i):
    return v ^ (3<<i) if ((v>>i)^(v>>(i+1)))&1 else v

def reps(bank):
    remaining = set(bank)
    while remaining:
        start = remaining.pop()
        queue = deque([start])
        n=1
        while queue:
            R=queue.popleft()
            for i in range(8):
                S=tuple(sorted(swap(v,i) for v in R))
                assert S in bank
                if S in remaining:
                    remaining.remove(S)
                    queue.append(S)
                    n+=1
        yield start,n

def coord(points,reduce=lambda a:a):
    C={0:0}
    for a in points:
        a=reduce(a)
        if a in C:
            continue
        marker=len(C)
        for b,i in list(C.items()):
            C[reduce(a^b)]=i|marker
    return C

def target(R):
    def reduce(a):
        return min(a^u for u in R)
    C=coord(((1<<i)^256 for i in range(8)),reduce)
    m=Counter(C[reduce(v)] for v in p["pairs"])
    return frozenset(v for v,c in m.items() if c>=2)

def embeds(cuts,D):
    if len(cuts)>len(D):
        return False
    C=coord(cuts)
    r=len(C).bit_length()-1
    if r>rank(D):
        return False
    masks=[C[x] for x in cuts]
    bucket=[[] for _ in range(r)]
    for x in masks:
        bucket[x.bit_length()-1].append(x)
    def rec(j, images):
        if j==r:
            return True
        for y in D:
            if y in images:
                continue
            if all((images[x^(1<<j)]^y) in D for x in bucket[j]):
                if rec(j+1,images+[a^y for a in images]):
                    return True
        return False
    return rec(0,[0])

def cuts_of(X):
    D=[]
    for d in range(1,128):
        w=sum((d&x).bit_count()%2 for x in X)
        if min(w,len(X)-w)<=2:
            D.append(d)
    return D

if __name__=='__main__':
    breadth=int(sys.argv[1])
    assert breadth in (5,6,7)
    r0=8-breadth
    banks=list(p["code_banks"](r0))
    T = Counter()
    count=[0,0]
    for R,n in reps(banks[-1]):
        D=target(R)
        T[D]+=n
        count[0]+=1
        count[1]+=n
    print("orbit_count",count[0],"labelled_count",count[1],
          "coordinate_targets",len(T),"target_profiles",
          sorted(Counter((len(D),rank(D)) for D in T).items()),file=sys.stderr)
    cache={}
    total=passed=0
    for line in sys.stdin:
        total+=1
        x=list(map(int,line.split()))
        assert len(x)==8
        E=tuple(x[:4])
        if E not in cache:
            D=cuts_of([0,1,2,4,8,16,32,64,*E])
            cache[E]=any(embeds(D,Y) for Y in T)
        if cache[E]:
            passed+=1
            print(line.rstrip())
    print("total",total,"pass",passed,"reject",total-passed,
          "unsigned_pass",sum(cache.values()),"unsigned_count",len(cache),file=sys.stderr)
