"""Direct verification of a fixed Q9 signing; no SAT solver or catalogue."""
import pathlib, re, sys
from itertools import combinations

root = pathlib.Path(__file__).parent
v = ''.join((root / 'SPINS.txt').read_text().split())
assert len(v) == 256 and set(v) == {'-', '0', '+'}
holes = frozenset(i for i, spin in enumerate(v) if spin == '0')
gauge = [1 if c == '+' else -1 for c in v]

# Materialize each undirected edge exactly once, starting at its zero endpoint.
pos = set()
negative = set()
def key(a,b):
    return min(a,b), max(a,b)

for x in range(512):
    y, layer = x % 256, x // 256
    for j in range(9):
        bit = 1 << j
        if x & bit:
            continue
        w = x ^ bit
        if j == 8:
            good = y in holes
        else:
            z = y ^ bit
            exponent = (y % bit).bit_count()
            value = (-1)**exponent * gauge[y] * gauge[z]
            if layer and ((y in holes) != (z in holes)):
                value = -value
            good = value == 1
        (pos if good else negative).add(key(x,w))
assert len(pos | negative) == 2304 and not pos & negative
count = [0, 0]
for i,j in combinations(range(9),2):
    a,b = 1 << i, 1 << j
    for x in range(512):
        if x & (a | b):
            continue
        corners = [x, x^a, x^a^b, x^b, x]
        n = sum(key(u,v) in pos for u,v in zip(corners,corners[1:]))
        assert n < 4, (i,j,x,n)
        assert n % 2 == (j < 8), (i,j,x,n)
        count[j == 8] += 1
periods = [t for t in range(256) if all(key(a^t,b^t) in pos for a,b in pos)]
assert (len(pos),count,periods)==(1371,[3584,1024],[0])
assert sorted(sum(x.bit_count()%2 == k for x in holes) for k in range(2)) == [9,10]
assert all((a^b).bit_count() != 1 for a,b in combinations(holes,2))

def rows():
    return [sum(1<<x for x in range(512) if key(x,x^(1<<i)) in pos) for i in range(9)]

print(f'positive edges: {len(pos)} / 2304; squares checked: {sum(count)}; central positives: {len(holes)}; leaf periods: {periods}')
if len(sys.argv) == 2 and sys.argv[1]=='--rows':
    print(' '.join(map(str, rows())))
elif len(sys.argv) == 2:
    source = pathlib.Path(sys.argv[1]).read_text().split('def stripes',1)[0]
    assert {int(i): int(a) for i,a in re.findall(r'\| (\d+) => (\d+)', source)} == dict(enumerate(rows()))
    print('all nine explicit Lean rows exactly match the direct signing')
