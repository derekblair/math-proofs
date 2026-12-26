# Exact rational interval arithmetic (Fraction endpoints, outward rounding to dyadics with BITS bits).
# Every comparison is decided only when the enclosures are disjoint; otherwise Ambiguous is raised.
from fractions import Fraction as F
import math
BITS = 1400
class Ambiguous(Exception): pass
def _dn(x):
    if x.denominator.bit_length() <= BITS + 64: return x
    s = 1 << BITS; return F(math.floor(x * s), s)
def _up(x):
    if x.denominator.bit_length() <= BITS + 64: return x
    s = 1 << BITS; return F(math.ceil(x * s), s)
def _c(x):
    if isinstance(x, I): return x
    if isinstance(x, bool): raise TypeError
    if isinstance(x, (int, F)): return I(F(x), F(x))
    if isinstance(x, str): return I(F(x), F(x))
    if isinstance(x, float): return I(F(x), F(x))
    raise TypeError(type(x))
class I:
    __slots__ = ('lo', 'hi')
    def __init__(s, lo, hi):
        assert lo <= hi; s.lo = _dn(lo); s.hi = _up(hi)
    def __add__(a, b): b = _c(b); return I(a.lo + b.lo, a.hi + b.hi)
    __radd__ = __add__
    def __neg__(a): return I(-a.hi, -a.lo)
    def __sub__(a, b): b = _c(b); return I(a.lo - b.hi, a.hi - b.lo)
    def __rsub__(a, b): return _c(b) - a
    def __mul__(a, b):
        b = _c(b); p = [a.lo*b.lo, a.lo*b.hi, a.hi*b.lo, a.hi*b.hi]; return I(min(p), max(p))
    __rmul__ = __mul__
    def __truediv__(a, b):
        b = _c(b)
        if b.lo <= 0 <= b.hi: raise Ambiguous('div by interval containing 0')
        return a * I(1/b.hi, 1/b.lo)
    def __rtruediv__(a, b): return _c(b) / a
    def __pow__(a, n):
        if isinstance(n, I):
            assert n.lo == n.hi and n.lo.denominator == 1; n = int(n.lo)
        assert isinstance(n, int)
        if n < 0: return 1 / (a ** (-n))
        if n == 0: return I(F(1), F(1))
        if a.lo >= 0: return I(a.lo**n, a.hi**n)
        if a.hi <= 0:
            return I(a.lo**n, a.hi**n) if n % 2 else I(a.hi**n, a.lo**n)
        raise Ambiguous('pow of sign-mixed interval')
    def __abs__(a):
        if a.lo >= 0: return a
        if a.hi <= 0: return -a
        return I(F(0), max(-a.lo, a.hi))
    def _cmp(a, b):
        b = _c(b)
        if a.hi < b.lo: return -1
        if a.lo > b.hi: return 1
        if a.lo == a.hi == b.lo == b.hi: return 0
        raise Ambiguous('overlap')
    def __lt__(a, b): return a._cmp(b) < 0
    def __le__(a, b): return a._cmp(b) <= 0
    def __gt__(a, b): return a._cmp(b) > 0
    def __ge__(a, b): return a._cmp(b) >= 0
    def __float__(a): return float((a.lo + a.hi) / 2)
    def width(a): return a.hi - a.lo
def mpf(x): return _c(x)
def _isqrt_lo(x):  # rational lower bound for sqrt(x), x>=0
    s = 1 << BITS; return F(math.isqrt(math.floor(x * s * s)), s)
def sqrt(a):
    a = _c(a)
    if a.lo < 0: raise Ambiguous('sqrt negative')
    lo = _isqrt_lo(a.lo); s = 1 << BITS
    hi = F(math.isqrt(math.ceil(a.hi * s * s)) + 1, s)
    return I(lo, hi)
def ten_pow_neg(n, d, digits=120):
    """enclosure of 10^(-n/d) for positive integers n,d"""
    K = n // d + digits; N = 10 ** (d*K - n)
    lo = 10 ** 0; # integer d-th root of N
    a = int(round(N ** (1.0/d))) if False else None
    # integer d-th root by Newton
    x = 1 << ((N.bit_length() + d - 1)//d)
    while True:
        y = ((d-1)*x + N // x**(d-1)) // d
        if y >= x: break
        x = y
    while x**d > N: x -= 1
    while (x+1)**d <= N: x += 1
    return I(F(x, 10**K), F(x+1, 10**K))
class _MP: dps = 0
mp = _MP()
def log10(x): raise NotImplementedError
def floor(x): raise NotImplementedError
