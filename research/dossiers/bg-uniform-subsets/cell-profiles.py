def partitions(n, k, lo=0):
    if k == 1:
        if n >= lo:
            yield (n,)
        return
    for x in range(lo, n // k + 1):
        for p in partitions(n - x, k - 1, x):
            yield (x,) + p

cases = [0, 0, 0]
for m in range(2, 11):
    for k in range(3, 9):
        for t in range(1, m + 1):
            if t >= k - 1:
                assert (k - 1) * m + t >= (k - 1) * (m + 1)
                continue
            n = (k - 1) * m + t
            for P in partitions(n, k):
                g = sum(x > m for x in P)
                E = sum(max(0, x - m) for x in P)
                if E >= t:
                    big = [x for x in P if x > m]
                    if g == k - 1:
                        big = big[1:]
                    assert len(big) <= k - 2
                    assert sum(big) + (k - 1 - len(big)) * m >= n
                    cases[0] += 1
                else:
                    tp = t - E
                    small = [x for x in P if x <= m]
                    assert min(small) >= tp
                    assert sum(small) == (len(small) - 1) * m + tp
                    if tp < m:
                        assert len(small) - 1 >= tp + 1
                        assert sum(x - tp for x in small) >= m
                        assert len(small) >= 3
                        assert (len(small) - 2) * m + m + tp >= sum(small)
                        cases[1] += 1
                    else:
                        assert t == m and E == 0 and all(x == m for x in P)
                        assert k >= m + 2
                        cases[2] += 1
assert cases == [4068455, 5753, 15]
print("Exact sorted leaf-cell profile checks:", sum(cases), "excess/residual/equal", cases)
