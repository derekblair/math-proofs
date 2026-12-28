"""Check the two diagonal policies with the original digit parameters held fixed."""
from collections import Counter
from itertools import product

from check_moment_width import screen
from check_pair import factor
from check_rank_scale import scale
from check_walk_tail import prices

bits = int.bit_length


def allowances(order, magnitude, p, stats):
    h, u = bits(order), bits(magnitude)
    b, t, screening = screen(order, magnitude, p, stats)[4:7]
    port = bits(p+2)+h

    def dimensions(arity):
        a = bits(arity+2)+h+bits(3*arity+2)
        coeff = factor(arity, 2)+7
        depth = h+1+bits(coeff)
        return a, coeff, depth

    a, coeff, depth = dimensions(p)
    wire, setup, send, point, shared, each, _ = prices(b, t, a, depth, u, 0)
    walk = (6*(h+1)+8+p+6+4 + 2*coeff*((1+t)*(4*h+3)+setup+t*send))
    A, C, L = dimensions(p+2)
    link, _, _, unit, joint, pin, _ = prices(b, t, A, L, u, 0)
    assert (joint, pin) == (shared, each)
    frame = L+2+3*A+2*b+1
    step = 3*(2*(b+1)+4*(b+1)*b) + 9*link + 2*frame + 2*(L+1)
    label, flag = 2*h+1, h+2
    mask = 2*label+4*(h+1)+2*h+3*flag+2
    rectangle = mask+t*C*step

    def overhead(n, e, mixed):
        # Two discovery passes, each with two transposes and two trie passes.
        z = e+n
        transpose = ((n+z)*(3*(h+1)+1)+2*n*(h+2)
                     +z*(4*h+5)+n*(2*h+3))
        name = 2*(z*h+n)+2*z*h+n*(h+1)
        compare = 4*n*(3*(h+1)+1)+2*(3*h+3)**2+3*h+4
        mark = n*(label+flag+1)+e*(2*h+label+3)
        discovery = 4*(transpose+name)+(mark if mixed else compare)

        def survey(k):
            return ((n+k)*(3*(h+1)+1)+n*(h+2)+n*(3*label+h+2)+k*(3*label+2*h+1))

        s = (2+p)*n
        build = (survey(e) + s*((port+u+2)+u+1)+1
                 +n*(2*label+4*(h+bits(p)+1)+p+6+3*flag)
                 +n+e*(h+4*flag+5)+e*(h+1))
        select = (survey(e)+2*survey(z)+z*(2*label+4*(h+1)+h+4)
                  +(n+1)*(12*label+2*(3*(h+1)+1)+2*h+2*(3*h+3)**2+12))

        copy = s*(2*(port+t+2)+3*port+1)+port+1
        common = (n+1)*screening+shared+s*each+copy
        template = ((n+e)*(3*(h+1)+1)+n*(h+2)+1+n*(h+6)+e*(h+4)
                    +3*coeff+depth+2+common+t*(2*(s+3*p+2)*wire+b+3+s*point))
        slots = (2+(p+2))*n+3*(p+2)+2
        fixed = ((n+1)*C*(frame+2*L+1)+L+1+common+t*(2*slots*link+1+s*unit))
        return discovery+build+select, template, fixed

    return overhead, walk, rectangle


def check():
    stats = Counter()
    for n, M, p in product((0, 1, 2, 5, 7, 8, 16, 257, 2**32, 2**65+1),
                           (1, 3, 4, 2**32+1), (3, 4, 5, 8)):
        overhead, walk, rect = allowances(n, M, p, stats)
        d = max(0, n-1)
        for mixed in (False, True):
            once = sum(overhead(0, 0, mixed))
            vertex = sum(overhead(1, 0, mixed))-once
            arc = sum(overhead(0, 1, mixed))-once
            assert min(once, vertex, arc) >= 0
            for e, W, jobs in ((0, 0, n*n), (n*d, n*d*d, int(n > 0)),
                               (n*d, n*d*d, n*n), (3*n*d, n*d*d, (n//2)**2)):
                variable, base, fixed = overhead(n, e, mixed)
                assert variable+base+fixed == e*arc+n*vertex+once
                V = jobs*(n+1)
                actual = variable+(fixed+V*rect if V <= W else base+W*walk)
                stats.update(splits=1, rectangles=V <= W, walks=W < V)
                for r in (1, 2, 5, max(n, 1)):
                    T = scale(r, p)
                    window = 2*e*r+n*T
                    z = max(0, min(W, V)-window)
                    slope = walk+rect
                    cap = e*r*(arc+2*slope)+n*T*(vertex+slope)+once
                    assert actual <= variable+base+fixed+(window+z)*slope <= cap+z*slope
                    if jobs <= T:
                        assert z == 0
                    stats.update(bounds=1, positive=z > 0)
    assert stats['positive'] and stats['walks'] and stats['rectangles']
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('diagonal policy prices', dict(check()))
