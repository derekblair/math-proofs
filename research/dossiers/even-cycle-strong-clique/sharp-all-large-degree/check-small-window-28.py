"""Exact integer resource checks; the general inequalities are in the README."""
count = 0
for K in range(200, 6001):
    for l in range(2, K // 28 + 1):
        q = 2*K + 1 - l
        r = (20*l - 1)//7   # worst r from 7r < 20l
        c = 2*l + 3*r - 2
        m = l//3 + 1
        D = 7*q//20
        assert 5*c+4*m+l//2 <= q
        assert 3*c+2*m+4 <= q
        assert 2*m+c <= q//2+1
        assert r+1 <= q//2
        assert l+r-2 <= K+1
        assert 2*D+3*(l+r-1)+r <= q
        count += 1
print("Verified boundary instances:", count)
