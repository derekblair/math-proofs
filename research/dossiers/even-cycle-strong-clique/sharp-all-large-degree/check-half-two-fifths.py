"""Exact integer sanity checks for the three windows in the written proof."""
count = [0, 0, 0]
for K in range(200, 2001):
    D = (2 * K - 15) // 5
    delta = 7 * K - K // 2 + 1
    for ell in range(2, K):
        q = 2 * K + 1 - ell
        b = min(q * D // 2, q * ell // 2)
        if 5 * ell <= 3 * K:
            m = ell // 3 + 1
            j = 3 * m - ell - 1
            assert 0 <= j <= 2
            assert 2 * m <= q // 2 + 1 and 2 * D + 3 * m + j <= q
            assert b + ell * (ell - 1) // 2 <= ell * (delta - 6 * K + q // 3)
            count[int(2 * ell > K)] += 1
        else:
            assert b + 1 <= ell * (delta - 6 * K)
            count[2] += 1
print("Small, middle, large window integer instances:", *count)
