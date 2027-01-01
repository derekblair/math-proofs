"""Check the single-program charge against its digit bound and affine split."""

from collections import Counter
from itertools import product

from check_archive import c, marking, search
from check_moment_width import screen
from check_walk_tail import prices

bits = int.bit_length


def check():
    stats = Counter()
    orders = (0, 1, 2, 3, 7, 8, 15, 16, 257, 2**32, 2**65+1)
    for n, M, p in product(orders, (1, 3, 4, 31, 2**32+1), (0, 1, 3, 4, 5, 8)):
        h, u = bits(n), bits(M)
        B, T, screening = screen(n, M, p, stats)[4:7]
        s = (2+p)*n
        radius = (n*M)**(2+p)
        t = bits(2*radius)
        N = search(t)
        b = c(N)
        x = 1+2*((N+1)*bits(N)+1)
        tree = marking(N)+(8*bits(N)+43)*(187200*x*(c(36*x)+2)**2+3044*x)
        assert b <= B and t <= T and tree <= (n+1)*screening

        # Vary the instruction limit independently of the host. Include powers
        # of two and the preceding lengths where the stop changes the cursor.
        for L in (0, 1, 2, 3, 4, 7, 8, 15, 16, n, n**2+1, 2**31-1, 2**65+1):
            a, j = c(s+L+1), bits(L+1)
            wire, _, run, point, _, _, joint = prices(b, t, a, j, u, s)
            frame = j+2+3*a+2*b+1
            opening = (L+1)*(frame+2*j+1)+j+1
            prep = 2*(s+L+1)*wire+b+2+L*run+wire+j+2+2*frame
            dense = s*(2*(bits(s)+bits(radius)+2)+3*bits(s)+1)+bits(s)+1
            charge = opening+tree+t*prep+s*t*point+joint+dense
            for d in (bits(L), bits(L)+3):
                D = d+1
                A = bits(2+p)+h+D
                assert a <= A and j <= D
                port = bits(2+p)+h
                copy = 2*(port+T+2)+3*port+1
                link, _, deliver, unit, shared, each, _ = prices(B, T, A, D, u, s)
                record = D+2+3*A+2*B+1
                init = record+2*D+1

                def price(order, length):
                    count = (p+2)*order
                    setup = 2*(count+length+1)*link+B+2+length*deliver+link+D+2+2*record
                    return ((length+1)*init+D+1 + (order+1)*screening + T*setup
                            + shared + count*(T*unit+each) + count*copy+port+1)

                gate = init + T*(2*link+deliver)
                vertex = screening + T*2*(2+p)*link + (2+p)*(T*unit+each+copy)
                assert charge <= price(n, L) == L*gate + n*vertex + price(0, 0)
                stats.update(single_program_prices=1)

    assert stats['single_program_prices'] == 8580
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('single-program prices', dict(check()))
