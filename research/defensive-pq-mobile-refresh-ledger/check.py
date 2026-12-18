from itertools import product
from collections import Counter
from fractions import Fraction

exact = 0
for horizon in range(1,5):
    n=2**horizon
    for capacity in range(horizon+1):
        joint=Counter()
        for a,b in product(range(2**capacity),repeat=2):
            joint[(b,a^b)] += 1
        tv=sum(abs(Fraction(joint[(b,k)],4**capacity)-Fraction(1,(2**capacity)*n))
               for b,k in product(range(2**capacity),range(n)))/2
        assert tv==1-Fraction(2**capacity,n)
        exact+=1

# Exhaust all deterministic binary two-round conversations with 2 private bits
# per party: first sender emits a(i), receiver emits b(j,a(i)).
rectangles=0
for a,b in product(range(16),range(256)):
    cells={}
    for i,j in product(range(4),repeat=2):
        x=(a>>i)&1
        y=(b>>(2*j+x))&1
        cells.setdefault((x,y),set()).add((i,j))
    for cell in cells.values():
        assert cell==set(product({i for i,j in cell},{j for i,j in cell}))
        rectangles+=1
print(f"PASS: {exact} sharp support cases and {rectangles} exact public transcript rectangles")
