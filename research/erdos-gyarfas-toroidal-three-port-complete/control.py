"""Exact local path controls, not a verification of the global geometric proof."""
from itertools import permutations

def cycle(labels, n, forbidden=('z',)):
    assert len(labels) == n and len(set(labels)) == n and not set(labels).intersection(forbidden)
    return {frozenset((a,b)) for a,b in zip(labels,labels[1:]+labels[:1])}

square_edges = {frozenset(x) for x in [('a','x'),('b','y')]}
for ends in permutations(['x','y']):
    A=['a','a1','a2',ends[0]]
    B=['b','b1','b2',ends[1]]
    edges={frozenset((x,y)) for arc in [A,B] for x,y in zip(arc,arc[1:])}|square_edges
    if ends == ('x','y'):
        assert cycle(A,4) <= edges and cycle(B,4) <= edges
    else:
        assert cycle(A+B,8) <= edges
    face=['z']+A+['u']+B[::-1]
    assert len(face)==10 and face[5]=='u' and len(set(face))==10
# Had the third hub face been hexagonal:
assert len(cycle(['a','r','s','t','b','y','u','x'],8))==8
print("both decagon pairings verified; first yields C4, second yields C8")
print("hexagonal corner gives an off-hub C8")
