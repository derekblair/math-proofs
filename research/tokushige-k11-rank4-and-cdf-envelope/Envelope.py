#!/usr/bin/env python3
"""Exact grouped CDF bounds. Inputs are finite integer-mass row laws."""
import heapq
import itertools
import json
import sys
from collections import defaultdict
from pathlib import Path

def cdf(law):
    return tuple(itertools.accumulate(law))

def span(limits):
    lo,hi=limits
    return sum(h-l for l,h in zip(lo,hi))

def merge(a,b):
    return tuple(map(min, a[0], b[0])),tuple(map(max, a[1], b[1]))

def cluster(laws,goal):
    parts={i:(v,) for i,v in enumerate(laws)}
    lim={i:(cdf(v),cdf(v)) for i,v in enumerate(laws)}
    def offer(i,j):
        i,j=sorted((i,j))
        return span(merge(lim[i],lim[j]))-max(span(lim[i]),span(lim[j])),i,j
    queue=[offer(i,j) for i,j in itertools.combinations(lim,2)]
    heapq.heapify(queue)
    k=len(laws)
    while len(lim)>goal:
        _,i,j=heapq.heappop(queue)
        if i not in lim or j not in lim: continue
        lim[k]=merge(lim.pop(i),lim.pop(j))
        parts[k]=parts.pop(i)+parts.pop(j)
        for h in lim:
            if h!=k:heapq.heappush(queue,offer(h,k))
        k+=1
    assert sorted(v for r in parts.values() for v in r)==sorted(laws)
    for i,(lo,hi) in lim.items():
        for v in parts[i]:
            assert all(a<=b<=c for a,b,c in zip(lo,cdf(v),hi))
    return [lim[i] for i in lim], {v:j for j,i in enumerate(lim) for v in parts[i]}

def mass(c):
    return tuple(x-y for x,y in zip(c,(0,)+c[:-1]))

def conv(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:c[i+j]+=x*y
    return c

banks=defaultdict(set)
for line in Path(sys.argv[1]).read_text().splitlines():
    nn,id_,*points=line.split(); n=int(nn)
    a=[0]*(n+1)
    for s in points:
        p,w=map(int,s.split(':'))
        assert p//35+p%35<=n
        a[p//35]+=w
    assert sum(a)=={10:1728,12:5184}[n]
    banks[n].add(tuple(a))
assert [len(banks[n]) for n in [12,10]]==[122,129]
cls={n:cluster(sorted(banks[n]),17) for n in [12,10]}
groups={n:[tuple(map(mass,ab)) for ab in cls[n][0]] for n in [12,10]}
for n,gs in groups.items():
    for u,l in gs:
        assert all(w>=0 for w in u+l) and sum(u)==sum(l)=={10:1728,12:5184}[n]
one=[0]*18
cases=0
for a,b in itertools.combinations_with_replacement(groups[12],2):
    up=conv(a[0],b[0]);down=conv(a[1],b[1])
    for c in groups[10]:
        hi=conv(up,c[0]);lo=conv(down,c[1])
        assert sum(hi)==sum(lo)==46438023168
        cases+=1
        for r in range(5,23):
            bound=sum(hi[12+r:])+sum(lo[:max(0,12-r)])
            one[r-5]=max(one[r-5],bound)
assert cases==2601
print("projected laws ordinary,exceptional:",122,129)
print("envelope classes ordinary,exceptional:",17,17,"unordered triples",cases)
for r,v in enumerate(one,5):print(r,v,3*v)
mass_all=46438023168
rank4=20465273736
bound=rank4+3*sum(one)
assert bound==46237787550 < mass_all
print("mass",mass_all,"bound",bound,"slack",mass_all-bound)
if len(sys.argv)>2:
    Path(sys.argv[2]).write_text(json.dumps({str(n):{'hulls':g,'members':[[cls[n][1][l],l] for l in sorted(banks[n])]} for n,g in groups.items()},separators=(',',':'))+'\n')
