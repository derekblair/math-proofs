#!/usr/bin/env python3
"""Small exact controls for the u107 quotient capacity."""
from itertools import product, combinations_with_replacement, combinations
from collections import Counter
from pathlib import Path
import sys

def chi(x,y):
    return (-1)**((x&y).bit_count()%2)

def transform(row):
    return [sum(t*chi(x,y) for x,t in enumerate(row))%3 for y in range(len(row))]

sizes={k:set() for k in range(5)}
for row in product(range(3),repeat=4):
    sizes[sum(v!=0 for v in row)].add(sum(v!=0 for v in transform(row)))
assert sizes=={0:{0},1:{4},2:{2},3:{3},4:{1,4}}

# Enumerate supports/signs of the peripheral spectrum itself, not inverse phases.
support={0,31}
permin={w:35 for w in range(33)}
for k in range(5):
    rows=Counter()
    for rm in range(3):
        add=k-2*rm
        if add<0: continue
        for omitted in combinations(sorted(support),rm):
            for extras in combinations(range(1,31),add):
                X=tuple(sorted(support-set(omitted)))+extras
                for signs in product((-1,1),repeat=max(0,len(X)-1)):
                    vals=tuple(zip(X,(1,)+signs))
                    w=sum(sum(s*chi(x,y) for x,s in vals)%3!=0 for y in range(32))
                    rows[w]+=1
                    if k: permin[w]=min(permin[w],k)
    print("peripheral",k,*sorted(rows.items()))
for w in permin:
    if permin[w]==35:
        permin[w]=next(k for k in range(5,38) if k%3==(2*w-2)%3)
assert [permin[w] for w in range(15,20)]==[7,3,5,4,6]

# Principal exact-spectrum inverse weights, generated from signed edges.
H=sorted((0 if j==5 else 1<<j)^(0 if i==5 else 1<<i) for i,j in combinations(range(6),2))
P={w:0 for w in (12,18,21,24,30)}
C=[[chi(x,y) for x in H] for y in range(32)]
for signs in product((-1,1),repeat=14):
    w=sum(sum(a*b for a,b in zip(c,(1,)+signs))%3!=0 for c in C)
    P[w]+=1
assert sum(P.values())==16384 and all(P.values())
print("principal exact",sorted(P.items()))

def main_min(w):
    return next(k for k in range(8) if k%3==(2*w)%3 and (k>0 or w in P))

def occupancy(q):
    # Each extra site consumes one extra unit above q singleton fibres.
    n=21-q
    ans=set()
    for m in range(1,n+1):
        for ms in combinations_with_replacement(range(1,16),m):
            for weights in product(*(sizes[s.bit_count()] for s in ms)):
                if min(weights)<2 or sum(w-1 for w in weights)!=n:continue
                w=tuple(q-m+sum(s>>i&1 for s in ms) for i in range(4))
                ans.add((w[0],*sorted(w[1:],reverse=True)))
    return ans

want18={(17,18,18,16),(18,18,17,16),(18,16,16,16),(16,18,16,16),(17,17,16,16),(18,18,18,18)}
for q in (18,17,16,15):
    weights=occupancy(q)
    survivors={w for w in weights if main_min(w[0])+sum(permin[v] for v in w[1:])<=12}
    print(f'q={q} profiles {len(weights)}')
    print(f'q={q} arithmetic survivors',sorted(survivors))
    if q==18: assert survivors==want18

    minima=lambda w:(main_min(w[0]),*(permin[x] for x in w[1:]))
    modes=[]
    for w in sorted(survivors):
        a=minima(w)
        for add in product(range(1+(12-sum(a))//3),repeat=4):
            k=tuple(x+3*y for x,y in zip(a,add))
            if sum(k)>12:continue
            if any(w[j]==w[j+1] and k[j]<k[j+1] for j in (1,2)):continue
            modes.append((q,*w,*k))
    print(f'q={q} modes',len(modes))
    if '--emit' in sys.argv:
        Path(f'q{q}-u107-auto.txt').write_text(''.join(' '.join(map(str,m))+'\n' for m in modes))
