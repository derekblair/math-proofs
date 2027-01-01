"""Arithmetic cross-check for Windows109, Pairs109 and the cut at 132."""
from itertools import combinations_with_replacement, product
import sys


def check():
    low = {5:51,6:44,7:37}
    windows = {(5,51),(6,44),(6,45),(6,46),(7,37),(7,38),(7,39)}
    for d,c in product(range(8),range(86)):
        if c >= max(low.get(d,0),84-7*d) and (d,c) not in windows:
            assert 2*c+2*d*d >= 94+12*d
        if d>=4 and c>=low.get(d,61) and (d,c) not in windows | {(5,52)}:
            assert c+7*d-85+(d==5) >= 4
    assert 27*94 > 15*168
    print('degree and edge-count comparisons',8*86)

    count = 0
    for x,y in product(range(8),repeat=2):
        for common in range(1,min(x,y)+1):
            if 27-2-x-y+common <= 17:
                assert x+y >= 9
            count += 1
    lists = 0
    for ds in combinations_with_replacement(range(8),5):
        if all(sum(i!=j and x+y>=9 for j,y in enumerate(ds)) >= 3
               for i,x in enumerate(ds)):
            lists += 1
            assert sum(ds) >= max(5*ds[0],27-ds[0]) >= 23
    print('common-neighbor cases and compatible degree lists',count,lists)
    cases = [(k,p,b) for k,p,b in product(range(3),range(1,11),range(15))
             if b+3*k+p <= 14 and 23 <= 10+b+2*k]
    assert cases == [(0,1,13)] and all(4*b < 5*11 for _,_,b in cases)
    print('k p B before omitting a double, after',cases,0)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit('usage: python3 -IB pairs109.py')
    check()
