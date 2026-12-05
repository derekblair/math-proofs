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
affine8=set()
def rank_5(differences):
    basis=[0]*5
    for v in differences:
        while v:
            j=v.bit_length()-1
            if not basis[j]:
                basis[j]=v
                break
            v^=basis[j]
    return sum(bool(v) for v in basis)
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
                    mask=tuple(y for y in range(32) if sum(s*chi(x,y) for x,s in vals)%3)
                    w=len(mask)
                    if k==2 and w==8:
                        assert rank_5(y^mask[0] for y in mask)==3
                        affine8.add(mask)
                    rows[w]+=1
                    if k: permin[w]=min(permin[w],k)
    print("peripheral",k,*sorted(rows.items()))
assert len(affine8)==60
print("cost-2 size-8 supports: 60 affine three-dimensional flats")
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
    if w==0: return 30
    if w==1: return 17
    return next(k for k in range(8) if k%3==(2*w)%3 and (k>0 or w in P))

# State: number of exceptional fibres, then missing counts in
# principal and three peripheral channels (the latter sorted).
states=[set() for _ in range(16)]
states[0].add((0,0,0,0,0))
for e in range(1,16):
    for mask in range(1,16):
        active=mask.bit_count()
        if active==1:
            excess=3
        else:
            excess=active-1
        assert excess+1 in sizes[active]
        if excess>e: continue
        for m,*old in states[e-excess]:
            missing=[old[j]+1-(mask>>j&1) for j in range(4)]
            states[e].add((m+1,missing[0],*sorted(missing[1:])))

expected={14:(172,20),13:(262,40),12:(379,63),11:(532,38),10:(497,39),
          9:(421,39),8:(321,29),7:(219,0),6:(114,0)}
for q in range(14,5,-1):
    weights={(q-a,q-b,q-c,q-d) for m,a,b,c,d in states[21-q] if m<=q}
    # All costs below the congruence-compatible lower bound have been
    # excluded by direct small spectra or the zero/one weight identity.
    modes=[]
    for w in sorted(weights):
        minimum=(main_min(w[0]),*(permin[x] for x in w[1:]))
        for add in product(range(1+(12-sum(minimum))//3),repeat=4):
            k=tuple(x+3*y for x,y in zip(minimum,add))
            if sum(k)>12: continue
            if any(w[j]==w[j+1] and k[j]<k[j+1] for j in (1,2)): continue
            if any(w[j]==0 and k[j]!=4 for j in (1,2,3)): continue
            modes.append((q,*w,*k))
    assert (len(weights),len(modes))==expected[q]
    print(f'q={q} profiles {len(weights)} exact cost scopes {len(modes)}')
    if q in (8,9):
        # Every mode includes an entire affine 3-flat in q spatial sites.
        assert all(any(m[j]==8 and m[j+4]==2 for j in (2,3,4)) for m in modes)
        assert 3+(q-8)<5
        print(f'q={q} ruled out by affine rank')
        modes=[]
    if '--emit' in sys.argv:
        Path(f'q{q}-u107-exact.txt').write_text(''.join(' '.join(map(str,m))+'\n' for m in modes))
