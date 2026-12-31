"""Run with python3 -B. Check integer sizing without materializing the quota.

The small census uses ripple multiplication. The larger sweeps use bounded
word products with the same column counts. The oracle uses integer Newton
iteration. Huge spans are represented by endpoints only.
"""
from collections import Counter
from itertools import product
from math import factorial
from random import Random

from check_archive import c, search
from check_bias_readback import adc
from check_cut_bank_acquire import Meter, frame, packet_size
from check_cut_bank_edges import layout
from check_cut_bank_pipeline import lengths
from check_cut_odd import allowance
from check_rank_scale import fifth


class Words:
    def __init__(self, ripple):
        self.ripple = Meter() if ripple else None
        self.cost = 0

    def add(self, w, x, y, carry=0):
        assert 0 <= x < 1 << w and 0 <= y < 1 << w
        self.cost += w
        if self.ripple:
            return self.ripple.add(w, x, y, carry)
        return x+y+carry

    def power(self, w, x, k):
        z = 1
        for _ in range(k):
            assert 0 <= x < 1 << w
            z = self.ripple.mul(w, z, w, x) if self.ripple else z*x
            assert z < 1 << w
            self.cost += 2*w*w
        return z


def descend(meter, width, x, stats):
    assert 0 < x < 1 << width
    a, z = 5*width, 0
    for j in reversed(range(width)):
        candidate = meter.add(a, z, 1 << j)
        test = meter.power(a, candidate, 5)
        clear = meter.add(a, test, (1 << a)-1-x, 1) < 1 << a
        assert clear == (candidate**5 < x)
        if clear:
            z = candidate
        assert z**5 < x <= (z+(1 << j))**5 <= 1 << a
    k = meter.add(a, z, 0, 1)
    assert k == fifth(x-1)+1
    stats.update(roots=1, digits=width, perfect=(k**5 == x))
    return k


def radical(v, m, s, stats, *, ripple=False):
    meter = Words(ripple)
    width = 1+m*v.bit_length()+s
    x = meter.power(width, v, m) << s
    k = descend(meter, width, x, stats)
    a = width*5
    assert meter.cost == m*(2*width*width)+width*(2*a+10*a*a)+a
    if ripple:
        assert meter.ripple.cost == meter.cost
    stats.update(columns=meter.cost)
    return k, meter.cost


def boundaries():
    stats = Counter()
    for x in range(1, 65):
        meter = Words(True)
        w = x.bit_length()
        descend(meter, w, x, stats)
        assert meter.ripple.cost == meter.cost == w*(250*w*w+10*w)+5*w
        stats.update(columns=meter.cost)
    for v, m, s in product(range(1, 5), range(4), range(2)):
        radical(v, m, s, stats, ripple=True)
    print('ripple', dict(stats))
    stats = Counter()
    for k in [*range(1, 100), (1 << 31)-1, 1 << 64, (1 << 127)+1]:
        for x in range(max(1, k**5-1), k**5+2):
            z = descend(Words(False), x.bit_length(), x, stats)
            assert z == k + int(x > k**5)
    print('fifth boundaries', dict(stats))


def endpoints(cap, ws):
    """Match the tagged add and compare even for capacities above 2^64."""
    w = cap.bit_length()
    pos = 0
    for x in ws:
        if pos is None or x >= 1 << w:
            pos = None
        else:
            pos, _ = adc(w, pos, x)
            if pos >= 1 << w:
                pos = None
    cmp, _ = adc(w, cap, (1 << w)-1-(pos or 0), 1)
    return pos is not None and cmp >= 1 << w


def init(k):
    w = k.bit_length()
    return k*(3*w+3)+w+1


def plan(n, p, r, M, D, stats):
    """Get e from framing. The specification is given e only afterwards."""
    h, pitch = M.bit_length(), max(1, 2*n.bit_length())
    A = (2+p+n+h+1+pitch+D+(2+p)*n*(h+1)).bit_length()
    e, s, front = frame(A, n, p, h, D, Meter())
    assert front == (p+2)*n*(h+1) and e+n == (D-front)//pitch
    radius = (n*M)**(2+p)
    T = (2*radius).bit_length()
    b = c(search(T+1))
    wide = b*T+1
    R, left = radical(r, 5*p-p//2, 0, stats)
    G, right = radical(4*(10000*(b+1)+2), 5, 28, stats)
    Q, d = e*r+(n+1)*R, c(n+n)
    H = 2*d+12
    H *= (d+2)**p*(4*p+10+2*G)
    H += 4*d*p*(d+2)*(4*b+3+2**p)
    H = 20*H+2
    x, mult = 2, 1
    for j in range(1, p+1):
        x = x+x+1
        mult = j*mult+j+3
    C = ((2*(2+p)+4*H)*(x+2)+4*H+x+3)*mult
    L = Q*C
    # Recover the factor independently from the older unpadded price.
    checkQ, _ = allowance(n, e, r, p, b)
    _, test = allowance(n+n, e+2*n, r, p, b)
    assert checkQ == Q and r*r <= Q and Q >= max(n+1, e)
    assert test == ((H-2)//20+1)*mult+2
    assert L == Q*((2*(p+2)+4*H)*(3*2**p+1)+4*H+3*2**p+2)*mult

    routing = d*((4*n+e)*(3*d+4)+2*n*(d+5))
    K = 2*((1+3*max(2*routing, 16*n)).bit_length()+1)
    a = 2*((2*r+4*r*r*b).bit_length()+1)
    w = c(s+L)
    spans = [1+routing*(2*K+1), 8*n*K, max(4*r*r, 2*n)*b, 2*r*a,
             (L+1)*(3+3*w), (s+L)*b, (L+1)*(2+3*w+2*b), s*wide]
    if n:
        assert spans == lengths(n, e, p, r, L, b, wide)
        J = L//factorial(p)
        assert s <= J and 2*J <= L
        assert (J+1)*(3+3*c(2*s+J)) <= spans[6]
    else:
        assert spans[:2] == [1, 0] and spans[7] == 0
    assert max(spans[:2]) < 1 << K and max(4*r*r*b, spans[3]) < 1 << a
    # The term slice in span two is allowed to exceed the matrix's own width.
    u, _, raw = layout(n, e)
    assert raw == 1+(n+1)*u+(e+n)*(2*u+1) < 1 << u
    slab = max(raw, sum(spans))
    packet = max(1+d*(2*K+1), (3*(e+2*n)+2*n+1)*(2*n).bit_length())
    assert packet == packet_size(n, e)
    output = s*(radius.bit_length()+1)
    assert endpoints(slab, spans) and not endpoints(sum(spans)-1, spans)
    total = slab+packet+output

    route = d*(5*(3*d+4)+2*(d+2)+6)
    rates = [1+route*(2*K+1), 8*K, 4*b, 2*a, (C+1)*(3+3*w),
             (2+p+C)*b, (C+1)*(2+3*w+2*b), (2+p)*wide]
    assert all(v <= Q*z for v, z in zip(spans, rates, strict=True))
    rate = max(1+u+2*(2*u+1), sum(rates))
    rate += max(1+d*(2*K+1), 12*(2*n).bit_length())+(2+p)*(radius.bit_length()+1)
    W = total.bit_length()
    assert total <= Q*rate and W <= Q.bit_length()+rate.bit_length()
    fee = sum(map(init, (slab, packet, output)))
    assert fee <= total*(3*W+3)+3*(W+1)
    stats.update(files=1, empty=(n == 0), spans=len(spans), large=(slab >= 1 << 64))
    return dict(e=e, A=A, b=b, Q=Q, grid=G, L=L, slab=slab, packet=packet, output=output,
                address=W, roots=left+right, extra=left+right+fee+b*T)


def check():
    boundaries()
    stats = Counter()
    print('Section 573 dimensions', plan(5, 3, 2, 2, 153, stats))
    print('Section 573 sizing', dict(stats))
    rng = Random(182573)
    stats = Counter()
    cases = product(range(8), (0, 1, 17), (3, 4, 7, 10), (1, 2, 3, 32), (1, 2, 7))
    for n, e, p, r, M in cases:
        if n < 2 and e:
            continue
        D = n*(2+p)*(M.bit_length()+1)+(e+n)*max(1, 2*n.bit_length())
        assert plan(n, p, r, M, D, stats)['e'] == e
    for _ in range(100):
        n = rng.randrange(2, 1 << 24)
        e = rng.randrange(1 << 36)
        p, r = rng.randrange(3, 17), rng.randrange(1, 1 << 15)
        M = rng.randrange(1, 1 << 63)
        D = n*(2+p)*(M.bit_length()+1)+(e+n)*(2*n.bit_length())
        assert plan(n, p, r, M, D, stats)['e'] == e
    print('capacity sweep', dict(stats))


if __name__ == '__main__':
    check()
