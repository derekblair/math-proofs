"""List cap-six graphs by choosing a deletion below a supporting line."""
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor_extensions import FLOORS, canonical, extensions, graphs, valid


def cuts(n, e, k, floors, slope):
    """Every graph at (n,e,k) has at least one of these (degree,order,size) cuts.

    The average of 2*remaining_edges + 2*d*d - slope*d is
    2*e*(n-slope)/n. Include every cut at or below that average.
    The length of floors is the previous cap's first impossible order.
    """
    for d in range(k + 1):
        q = n - d - 1
        if 0 <= q < len(floors):
            last = (2 * e * (n - slope) + n * slope * d) // (2 * n) - d * d
            for b in range(floors[q], last + 1):
                yield d, q, b


@lru_cache(None)
def catalogue(n, e, slope):
    result = set()
    for d, q, b in cuts(n, e, 6, FLOORS[5], slope):
        for core in graphs(5, q, b):
            for graph in extensions(core, 6, d, e - b - d, 0):
                result.add(canonical(graph))
    assert all(valid(g, 6, e) and len(g) == n for g in result)
    return tuple(sorted(result))


# The slopes affect speed only. Begin at the lower bounds in RamseyEdges,
# RamseyFortyThreeEdges and RamseyFifty. At order 23 check every
# extension size, since catalogue() alone checks just one size.
SLOPES = {(19, 36): 6, (19, 37): 5, (19, 38): 5,
          (20, 43): 8, (20, 44): 6, (20, 45): 6,
          (21, 50): 8, (21, 51): 8, (21, 52): 7, (23, 69): 9}


def main():
    # Maximum degree six on 23 vertices gives at most 69 edges.
    # Deleting a vertex leaves at most 17 vertices, so every degree is at least five.
    # Use the union of cuts through 69, even at smaller edge counts.
    for d, q, b in cuts(23, 69, 6, FLOORS[5], SLOPES[23, 69]):
        for core in graphs(5, q, b):
            for total in range(4 * d, 69 - d - b + 1):
                assert not any(extensions(core, 6, d, total, 5))
    print('cap six, order 23 excluded')
    for n, e, count in ((19, 36, 0), (19, 37, 11), (19, 38, 417),
                        (20, 43, 0), (20, 44, 15), (20, 45, 479),
                        (21, 50, 0), (21, 51, 4), (21, 52, 70)):
        slope = SLOPES[n, e]
        family = catalogue(n, e, slope)
        assert len(family) == count
        print(n, e, 'cuts', list(cuts(n, e, 6, FLOORS[5], slope)), 'graphs', count)


if __name__ == '__main__':
    main()
