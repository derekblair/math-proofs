from pathlib import Path
from math import factorial, prod, comb
from collections import Counter

seen=set()
total=0
for line in Path('SAFE-NEW.tsv').read_text().splitlines():
    sizes, a, b, count = line.split()
    s=tuple(map(int,sizes.split(',')))
    assert s==tuple(sorted(s)) and 0<len(s)<=9 and s[0]>0 and sum(s)==34 and s not in seen
    seen.add(s)
    assert 0<=int(b)<int(a)
    weight=factorial(9)//(factorial(9-len(s))*prod(factorial(x) for x in Counter(s).values()))
    assert weight==int(count)
    total+=weight
assert len(seen)==135 and total==13517280 and comb(42,8)==118030185
print(len(seen), total, comb(42,8))
