"""Exact certificate: (117,36,15,9), thirteen equitable shores, no 13-clique."""
from collections import Counter
from itertools import combinations
from math import comb

def q(v):
    return sum(v[i]*v[i+1] for i in (0, 2, 4)) % 3

def bil(u,v):
    return sum(u[i]*v[i+1]+u[i+1]*v[i] for i in (0, 2, 4)) % 3

points=[]
for i in range(1,3**6):
    v=tuple(i//3**k % 3 for k in range(6))
    if next(x for x in v if x) == 1 and q(v) == 1:
        points.append(v)
assert len(points)==117
N=[{j for j,w in enumerate(points) if i!=j and bil(v,w)==0}
   for i,v in enumerate(points)]
assert all(len(s)==36 for s in N)
tally=Counter()
for i,j in combinations(range(117),2):
    edge=j in N[i]
    assert (i in N[j])==edge
    n=len(N[i]&N[j])
    assert n==(15 if edge else 9)
    tally[edge,n]+=1
assert sum(tally.values())==comb(117,2)

shores=[[0,1,2,12,13,14,24,25,26],[3,6,9,15,18,21,27,30,33],[4,5,10,16,17,22,28,29,34],[7,8,11,19,20,23,31,32,35],[36,37,38,50,53,55,89,90,91],[39,42,58,60,69,71,86,96,116],[40,41,56,57,70,87,97,98,113],[46,61,73,74,81,82,94,108,109],[44,47,62,63,75,76,84,92,111],[48,49,51,52,54,101,103,104,106],[43,59,68,85,88,99,100,114,115],[45,64,72,80,83,93,95,110,112],[65,66,67,77,78,79,102,105,107]]
assert len(shores)==13 and all(len(row)==9 for row in shores)
assert sorted(x for row in shores for x in row) == list(range(117))
for i,row in enumerate(shores):
    for x in row:
        assert all(len(N[x]&set(other))==(0 if i==j else 3)
                   for j,other in enumerate(shores))

# Identify this explicit partition with the known construction from the
# thirteen projective lines of a totally singular projective plane.
singular=[]
for i in range(1,3**6):
    v=tuple(i//3**k % 3 for k in range(6))
    if next(x for x in v if x)==1 and q(v)==0:
        singular.append(v)
lines=[tuple(v for v in singular if all(bil(v,points[x])==0 for x in row))
       for row in shores]
U=set().union(*(set(row) for row in lines))
assert len(set(lines))==13 and all(len(row)==4 for row in lines)
assert len(U)==13 and all(bil(v,w)==0 for v in U for w in U)
for row, line in zip(shores,lines):
    assert set(row)=={x for x,v in enumerate(points) if all(bil(v,w)==0 for w in line)}

# The graph is orthogonality on nonsingular projective points.
# Any clique representatives are linearly independent: pair a linear
# relation with each representative; bil(v,v)=2 != 0. In dimension six
# it follows no 13-clique exists (and, in particular, no edge cover).
assert all(bil(v,v)==2 for v in points)
print("PASS 117 vertices, degree 36, adjacent/nonadjacent common neighbors 15/9")
print("PASS 13 independent nine-vertex shores, exactly 3 neighbors per other shore")
print("Clique cap 6 follows from nonsingular orthogonal vectors in dimension 6")
