"""Independent exact stream sizes, by counting the admissible cube multipliers."""
from math import gcd, isqrt


def cube_count(n):
    t = 1 << ((n.bit_length() + 2) // 3)
    while t*t*t > n:
        t = (2*t + n//(t*t))//3
    assert t**3 <= n < (t+1)**3
    return t


def count(m):
    limit = isqrt(isqrt(m))
    sf = bytearray([1])*(limit+1)
    for i in range(2,isqrt(limit)+1):
        sf[i*i::i*i] = bytes(limit//(i*i))
    kernels = size = 0
    c = 1
    while c**5 <= m:
        if sf[c]:
            top = m//(c**5)
            for b in range(1,isqrt(isqrt(top))+1):
                if sf[b] and gcd(c,b)==1:
                    kernels += 1
                    size += cube_count(top//b**4)
        c += 1
    return kernels,size


if __name__ == '__main__':
    for k in (7,15,26,27):
        print(k,*count(10**k))
