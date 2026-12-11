from math import prod
from pathlib import Path
expected = {}
for r in range(4):
    # Choose the radical, then put a nondegenerate alternating
    # form on the quotient. The Gaussian binomial is symmetric.
    k = 2*r
    a = prod(2**(7-i)-1 for i in range(k))
    b = prod(2**(k-i)-1 for i in range(k))
    assert a % b == 0
    expected[2**(7-k)-1] = a//b * 2**(r*(r-1)) * prod(2**(2*i-1)-1 for i in range(1,r+1))
actual = {}
for line in Path(__file__).with_name('audit-all-radicals.txt').read_text().splitlines():
    t = line.split()
    if t[0] == 'nonzero-kernel':
        actual[int(t[1])] = int(t[3])
    else:
        assert t == ['terminal', str(sum(expected.values()))]
assert actual == expected
print('verified', sum(actual.values()), actual)
