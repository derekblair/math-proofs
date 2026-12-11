from collections import Counter
S = [4,7,33,38,58,59,62,71,81,82,87,98,113,129,132,137,139,158,163,177,179,
     186,191,193,195,201,204,205,208,216,225,229,251]
assert len(S) == len(set(S)) == 33 and all(0 <= x < 256 for x in S)
C = Counter(sum(((x & y).bit_count() ^ b) & 1 for x in S)
            for y in range(256) for b in (0, 1))
assert C == {0:1,12:42,13:46,14:48,15:48,16:71,17:71,18:48,19:48,20:46,21:42,33:1}
print("terminal 33 distinct points, affine rank eight, minimum cut twelve")
