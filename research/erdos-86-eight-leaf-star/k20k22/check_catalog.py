from pathlib import Path
from itertools import combinations
balance=[]
for i,line in enumerate(Path('codes.txt').read_text().splitlines()):
    W=set(map(int,line.split()))
    assert len(W)==20 and all((x^y).bit_count()>=3 for x,y in combinations(W,2))
    if sum(x.bit_count()%2 for x in W)==10:
        balance.append(i)
        for y in range(256):
            if y not in W:
                ds=[(x^y).bit_count() for x in W]
                assert 1 in ds or ds.count(2)>=2
assert balance==[0,1]
print("Five catalogue classes; two balanced, neither admits a one-neighbor extension")
