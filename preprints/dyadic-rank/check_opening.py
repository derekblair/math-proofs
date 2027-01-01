"""Integer checks for the screened opening bound. Run with python3 -B.

The live pass in check_inverse supplies the reserve and the exact survey bill.
The large boundary cases below only evaluate formulas, without a host array.
"""
from itertools import product

from check_archive import c, marking, search, setup
from check_shift import transport


def opening_bound(n, b, w, alpha, r):
    """Compare the original tree ledger with three rank-independent coefficients."""
    H = c(n)
    S = 1 << H
    N = search(S+18)
    B = max(b, c(N))
    L, k, ell = c(H*n*n+1), c(max(1, n)+1), c(2+256*n*n)
    assert 1+256*n*n < 1 << ell
    T, move = B+alpha+1, 4*ell+8
    traffic = 1+3*w
    probe = (2*H+1)*traffic+T
    cell = L+(k+L+1)+4*(B+1)*k+T
    price = 4*(B+1)*B+2*(B+1)
    factor = 1+5*(1+(alpha+move+B)//(B+1))
    growth = 12**(c(r)//2)
    row = 4*(8*B+148000)*growth*price
    constant = 2*move+(2*B+1)*price*factor+2*(L+alpha+1)
    source = row*factor+r*cell+H+alpha+1
    target = r*probe
    startup = marking(N)+(N+1)*(B+1)+setup(B)
    tree = n*probe+H*n*(source+target)+2*(S-1)*(constant+traffic)
    live = startup+tree+2
    size = H*n*r+1+256*n*r
    limit = live+size*T+H*n*r*(2*T+2*L+1)+L+1

    search_unit = 168*(c(S+19)+1)*(2*c(2*N+3)*(c(N)+2)+B+1)+B+1+setup(B)
    fixed = search_unit+probe+H*(H+alpha+1)+4*(constant+traffic)+2
    linear = H*(cell+probe)
    products = H*4*(8*B+148000)*price*factor
    assert startup <= (n+1)*search_unit
    for fee, F, R in ((live, fixed, linear),
                      (limit, fixed+T+L+1, linear+(3*H+256)*T+H*(2*L+1))):
        assert fee <= (n+1)*(F+r*R+growth*products)
        if r:
            residual = max(0, fee-(n+1)*(F+r*R))
            assert growth**5 <= (2*r)**9
            assert residual**5 <= ((n+1)*products)**5*(2*r)**9
    read = 2*alpha+1
    fill = read+size*(T+2*alpha+1)+alpha+1
    assert fill < 3*(size*T+read)
    for calls in (3, 4, 257):
        assert fill+calls*live < calls*(limit+read)
    return live, limit


def check_fee(n, b, w, alpha, directory, ram, charge, copy_transfers, copy_control):
    """Reconstruct otherWork from the written slices and add actual pass charges."""
    H = c(n)
    N = search((1 << H)+18)
    B, L = max(b, c(N)), c(H*n*n+1)
    k = c(max(1, n)+1)
    alpha = max(alpha, c(H*n*n+2+256*n*n))
    assert ram.base <= ram.base+ram.cap < 1 << alpha
    assert len(directory) == 2*((1 << H)-1)
    T = B+alpha+1
    probe = (2*H+1)*(1+3*w)+T
    other = n*probe+len(directory)*(1+3*w)
    r = 1
    for src, dst, _, ids, _ in directory:
        s = len(ids)
        r = max(r, s)
        other += 2*(L+alpha+1)+len(src)*s*(L+(k+L+1)+4*(B+1)*k+T)
        other += s*(H+alpha+1)+s*len(dst)*probe
    assert copy_transfers == 2*ram.base
    assert ram.base+ram.cap+copy_transfers <= 3*H*n*r+1+256*n*r
    copy_fee = copy_transfers*T+copy_control
    assert copy_fee == ram.base*(2*T+2*L+1)+L+1
    common = marking(N)+(N+1)*(B+1)+setup(B)+ram.cols+ram.moves*T+other+copy_fee
    live, limit = opening_bound(n, b, w, alpha, r)
    assert common-copy_fee <= live
    assert common+charge+(ram.base+ram.high)*T <= limit
    # The reserved run pays for all unused words and fetches the size once.
    fetch = 2*alpha+1
    fee = common+(ram.base+ram.cap)*T+fetch
    assert fee <= limit+fetch
    return fee


def prime_bound(n, M, p):
    """Prime transport and live storage between CRT updates."""
    t = c(2*(n*M)**(2+p)+1)
    m = 2+(c(n)+c(M))*(2+p)
    L, b = c(t+1), c(search(m+2*c(n)**2*n))
    k = b*m+1
    assert t <= m and L <= b and 1 <= b
    assert t*(b+1)+L+2*k <= 5*k
    transfer = b+1+L+1
    charge = t*(b+1+transfer+L+1)+1+t*(transfer+L+1)+L+1
    assert charge == t*(3*b+4*L+7)+L+2 <= 15*k

    # Full-word ports. The signed run reserves all m rounds, even at t = 0.
    a, width = c(k+1), 2*k
    assert m+1 <= 1 << b and a <= min(2*b, k)
    assert a+width <= 3*k
    writer = t*(2*width+a+b+2)+2*width*(a+2)+1
    reverse = t*(6*width*a+8*width+2*a+1)+a+1+k
    units = t*(12*k*a+20*k+3*a+b+3)+4*k*a+9*k+a+2
    assert writer+reverse == units
    product_cost = 4*(b+1)*b
    step = 12*(b+1)*k+4*(b+1)+(2*b+2)*product_cost+2*k*b+k+2*k*(b+1)
    assert units <= (2*t+1)*step
    # Fixed shifts include binary copies, the phase and the CRT register ports.
    assert b >= 7 and k >= 2*b+1 and b*t+1 <= k
    assert b*t+2*k+1 <= 3*k
    fixed = transport(b, k, t)
    assert fixed <= (20*t+6)*k < units
    assert 127*k <= step and 5*fixed <= max(1, t)*step


def main():
    checks = 0
    hosts = [*range(257), *(2**j+e for j in range(9, 65) for e in (-1, 0, 1))]
    for n in hosts:
        for b, w, alpha, r in product((1, 31, 256), (0, 64), (0, 128),
                                      (0, 1, 2, max(1, n-1), n, n+1, 2*n+3)):
            opening_bound(n, b, w, alpha, r)
            checks += 1
    print('opening bounds', checks)
    scales = (0, 1, 2, 3, 2**32-1, 2**32, 2**32+1)
    roles = (0, 1, 3, 8, 64)
    for n, M, p in product(hosts, scales, roles):
        prime_bound(n, M, p)
    print('prime bounds', len(hosts)*len(scales)*len(roles))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
