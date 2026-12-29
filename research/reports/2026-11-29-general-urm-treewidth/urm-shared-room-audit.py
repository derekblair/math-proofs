"""Test the shared space identity on sizes, including unattainable graph shapes.

Independently vary the two competing input lengths and the free sides.
The K chosen here is the least integer covering the four local hypotheses.
No circuit, decomposition or graph is inferred from a tuple of sizes.
"""
from collections import Counter
from itertools import product


def check(q, b, nodes, e, m, extra, pending, sides, delta, counts):
    f, h, u, g = sides
    v = max(1, q.bit_length())
    H = q*(q+1)//2
    n = max(1, m.bit_length())+extra
    p = 2+(n+1)+2
    T, D = H*2*v, H*p
    X = 2*nodes+e
    L = X+D
    original = X+b+q+1+f
    Y = original+delta
    old = Y+max(0, original-Y)
    W = max(h, q//2+1, v)
    P = b*(1+v)
    setup = (Y+D+max(original, Y)+max(g, pending*P)+P+
             3*b+W+max(u, v)+3*v)
    kept = Y+P+max(g, pending*P)+3*b+max(u, v)+3*v
    ell = max(1, nodes.bit_length())
    node = nodes+1+max(nodes//2+1, ell)+2*ell
    final = kept+node+W+5*v+T+2*D+old+e+(e if H else 0)
    growth = node+5*v+T+D+e+(e if H else 0)
    assert final == setup+growth
    assert setup+node+e <= final
    assert kept+W+D+old+node+e <= final

    # Two banks, each with a tag, socket and mask columns and outside bits.
    area = 2*v*m+(2+n+1)*m+2*m+(H-m)
    stream = node+2*e+2*v+1
    tag = T+2*D+2*v+p+2*area+16*v+2
    reserve = 2*v+1+10*v+2*v+p+2*area
    assert stream+tag == growth+reserve+D+v+2+(0 if H else e)

    registers = 3*P+2*b+2*v
    files = (nodes+1)*P+registers
    overhead = X+Y
    K = max(L+b, overhead, files, (tag+1)//2)
    assert stream <= 4*L+7 and 6*q <= D
    assert setup+registers <= L+4*b+6*(q+1)+2*overhead+files+sum(sides)
    assert final+reserve+registers <= 10*K+13+sum(sides)
    # Largest integral capacity permitted by the five-head inequality.
    scratch = (8+9*Y+4*v)//2
    assert scratch <= 5*K+5
    assert final+reserve+registers+scratch <= 15*K+18+sum(sides)
    counts.update(cases=1, no_tags=not H, unused_column=not H and e > 0,
                  grow=Y > original, fit=Y == original, leftover=Y < original)


def main():
    counts = Counter()
    for q, b, nodes, extra in product((*range(10), 15, 16, 17, 127, 128, 129),
                                      (1, 2, 9), (1, 4, 31), (0, 8, 64)):
        v, H = max(1, q.bit_length()), q*(q+1)//2
        free = ((0, 0, 0, 0), (1, v, v, b), (q+1, q+2, 2*v, nodes*b*(v+1)+1))
        for e, m, pending, sides, delta in product(
                (0, 2*v, 2*v*nodes), sorted({0, H//2, H}), (0, nodes), free, (-1, 0, 1)):
            check(q, b, nodes, e, m, extra, pending, sides, delta, counts)
    assert counts["grow"] == counts["fit"] == counts["leftover"]
    print("Shared room arithmetic", counts)


if __name__ == "__main__":
    main()
