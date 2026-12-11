#!/usr/bin/env python3
"""Independently enumerate deletions of each extension of a perfect matching."""
from itertools import permutations
from fractions import Fraction as Q

def edge(a,b): return (min(a,b),max(a,b))
def canonical(n,E):
    # Degree classes are isomorphism invariant; only enumerate permutations within them.
    groups={}
    for v in range(n):
        groups.setdefault(sum(v in e for e in E),[]).append(v)
    from itertools import product
    return min(tuple(sorted(edge(q.index(a),q.index(b)) for a,b in E))
               for groups_perm in product(*(permutations(groups[d]) for d in sorted(groups)))
               for q in [sum(groups_perm,())])

def subdivided_star(j):
    return {edge(0,i) for i in range(1,j+1)}|{edge(i,j+i) for i in range(1,j+1)}

def edges(k,offset=0):return {(offset+2*i,offset+2*i+1) for i in range(k)}

M=canonical(8,edges(4))
positive={canonical(8,subdivided_star(j)|edges(3-j,2*j+1)):w for j,w in enumerate([6,15,8,12])}
W=positive|{M:-48}
total=[]
for d in range(5):
    E=edges(4)|{edge(8,2*i) for i in range(d)}
    cards=[]
    for z in range(9):
        C={edge(a-(a>z),b-(b>z)) for a,b in E if z not in (a,b)}
        cards.append(canonical(8,C))
    total.append(sum(W.get(c,0) for c in cards))
assert total==[0,0,14,0,0],total
# Rounded p-masses associated with M,A0,A1,A2,A3 in the saved LP iterate;
# total denominator includes the remaining unlabeled hosts.
mass=[80157443,0,0,86695290,60087211]
dot=Q(sum(m*w for m,w in zip(mass,[-48,6,15,8,12])),10**12)
assert dot==Q(-608237103,250000000000)
print('45 deletion cards verified; signed deck sums:',total,'; exact excluded-iterate value:',dot)
