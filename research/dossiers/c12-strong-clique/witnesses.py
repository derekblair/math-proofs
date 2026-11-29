"""Recheck all distinct strong-edge pairs of the three literal witnesses."""
from itertools import combinations

def check(n, steps, delete, total, cap):
    edges = {(i,j) for i,j in combinations(range(n),2)
             if min(j-i,n-j+i) in steps} - set(delete)
    assert len(edges) == total and n < 12
    assert max(sum(i in edge for edge in edges) for i in range(n)) == cap
    assert all(set(a) & set(b) or any(tuple(sorted((x,y))) in edges
           for x in a for y in b) for a,b in combinations(edges,2))
    print(cap, n, total, total*(total-1)//2)

check(10, (1,4), (), 20, 4)
check(11, (1,2,4), ((0,2),(0,9),(1,3),(4,6),(5,7),(8,10)), 27, 5)
check(11, (1,2,4), (), 33, 6)
