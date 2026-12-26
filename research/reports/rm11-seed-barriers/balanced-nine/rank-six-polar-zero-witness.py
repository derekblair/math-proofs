"""Direct exact replay (Python 3.10+), independent of the search."""
from collections import Counter

S = [4,5,7,8,10,11,12,13,14,23,31,40,44,55,59,82,90,98,102,115,127,145,153,160,164,178,190,208,216,226,230,242,254]
assert len(S) == len(set(S)) == 33 and all(0 < x < 256 for x in S)
xor = 0
for x in S:
    xor ^= x
assert xor == 0

W = [sum(1 - 2 * ((x & y).bit_count() & 1) for x in S)
     for y in range(256)]
assert W[0] == 33
assert Counter(W[1:]) == {-7: 66, -3: 48, 1: 63, 5: 48, 9: 30}
M = [y for y in range(1, 256) if W[y] == 9]
U = {0}
for y in M:
    U |= {x ^ y for x in U}
assert len(M) == 30 and len(U) == 64
assert U == {y for y in range(256) if not (y & 12)}
assert all((33 - W[y]) % 8 == 0 for y in U)
print("33 points; minimum cut 12; 30 minima; span dimension 6; zero digit")
