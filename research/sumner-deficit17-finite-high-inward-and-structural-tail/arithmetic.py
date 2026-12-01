"""Independently check the eight finite B16 score-trim rows."""
from fractions import Fraction
from math import ceil

primary_cap = lambda leaves: ceil(Fraction(3*(16+leaves),2)-2)
expected=[(54,27,2,25,3),(54,28,5,23,4),(54,29,9,20,5),(54,30,11,19,6),
          (55,27,0,27,2),(55,28,3,25,3),(55,29,7,22,4),(55,30,10,20,5)]
exceptions=set()
for q,m,K,free,k in expected:
    assert K==(q*m-q*(q-1)//2)//(m-14)
    assert free==m-K and free>=2*(16-k)-2
    assert q-1-m>=23
    for leaves in range(2,16):
        if primary_cap(leaves)>m and leaves-1<k:
            exceptions.add((q,m,leaves))
assert exceptions=={(54,29,5),(54,30,6)}
assert 54*29-54*53//2==9*(29-14)
assert 9*14-9*8//2==90>54-9
assert (8-1+1)//2==4 and (11-1+1)//2==5
print("Exact score deficits, smaller seat capacities, and two protected-low rows: PASS")
