"""Literal union check for the two-triangle f=9 loop-(2,2,2) profile."""
from pathlib import Path
from ast import literal_eval

def parse(path):
    words = {}
    for line in Path(path).read_text().splitlines():
        k, shape, n, hist = line.split(' ', 3)
        k, shape, n = int(k), int(shape), int(n)
        assert shape == 1 and k not in words
        assert n == literal_eval(hist).get(1, 0)
        words[k] = n
    return words

one, three = map(parse, ('INDEPENDENT.log', 'CROSS-THREE-INDEPENDENT.log'))
assert len(one) == 14 and len(three) == 28
assert sum(one.values()) == 2940 and sum(three.values()) == 2555
assert not one.keys() & three.keys()
base = {}
for row in Path('CENSUS.log').read_text().splitlines():
    if ' (2, 2, 2) ' not in row:
        continue
    left, hist = row.split(' (2, 2, 2) ')
    k, shape, *_ = map(int, left.split())
    if shape == 1:
        assert k not in base
        base[k] = literal_eval(hist).get(1, 0)
assert one | three == base
print('42 literal disjoint skeletons, 5495 free representatives')
