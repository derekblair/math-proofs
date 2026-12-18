from collections import Counter
S = [5,9,11,16,28,35,39,40,45,56,59,67,76,78,93,105,108,109,114,130,
     137,143,146,152,155,164,172,193,198,203,212,241,243,244,253]
assert len(S) == len(set(S)) == 35 and all(0 <= x < 256 for x in S)
C = Counter(sum(((x & y).bit_count() ^ b) & 1 for x in S)
            for y in range(256) for b in (0, 1))
assert C == {0:1,13:38,14:58,15:48,16:63,17:48,18:48,19:63,20:48,21:58,22:38,35:1}
print("terminal 35 distinct points, affine rank eight, minimum cut thirteen")
