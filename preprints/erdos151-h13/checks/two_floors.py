"""The two finite hypotheses of RamseyTwoFloors, checked in memory."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_active import alternative
from seven_extensions import possible
from tight_catalogue import SLOPES, catalogue

# Proven bounds from edge_bounds, fortythree_edges and fifty_edges.
SIX = {19: 36, 20: 43, 21: 50, 22: 57, 23: 66}
COUNTS = {(19, 36): 0, (20, 43): 0, (20, 44): 15, (21, 50): 0, (21, 51): 4, (21, 52): 70}
WINDOWS = {(27, 80, 11): {(6, 20, 43), (6, 20, 44), (7, 19, 36)},
           (29, 101, 17): {(7, 21, 50), (7, 21, 51), (7, 21, 52)}}


def check_cuts(n, limit, slope):
    # Include all ties and all smaller totals, without reusing cuts().
    assert 0 <= slope <= n
    selected = set()
    for edges in range(limit+1):
        for d in range(8):
            q = n-d-1
            if q >= 24:
                continue
            for b in range(SIX[q], edges-d+1):
                if n*(2*b + 2*d*d - slope*d) <= 2*edges*(n-slope):
                    selected.add((d, q, b))
    assert selected == WINDOWS[n, limit, slope]
    return sorted(selected)


def test_windows():
    for (n, limit, slope) in WINDOWS:
        for d, q, b in check_cuts(n, limit, slope):
            graphs = catalogue(q, b, SLOPES[q, b])
            assert len(graphs) == COUNTS[q, b]
            hits = 0
            for graph in graphs:
                enlarged = possible(graph, d, 6*d, enlarge=True)
                assert enlarged == alternative(graph, d)
                assert not enlarged
                hits += enlarged
                # At 27 check even cores rejected by the maximal-row screen.
                if n == 27 or enlarged:
                    assert not possible(graph, d, limit-d-b, enlarge=False)
                    assert not alternative(graph, d, limit-d-b)
            print(n, 'degree', d, 'core', (q, b), 'count', len(graphs),
                  'passed maximal rows', hits, 'under budget', 0)


def check_arithmetic():
    for n, cap, prev, a, b, floor in (
            (36, 8, {27: 81, 28: 88, 29: 98}, 16, 162, 145),
            (42, 9, {32: 98, 33: 109, 34: 118, 35: 129, 36: 140}, 13, 241, 175)):
        for d in range(cap+1):
            q = n-d-1
            if q <= max(prev):
                assert 2*prev[q] + 2*d*d >= a*d + b
        assert (n-a)*2*(floor-1) < n*b
    assert 2*102 > 7*29 and 2*145 > 8*36
    assert not any(4*175+5*s <= 2*42*9 and 5*s % 2 == 0 and 10*s % 6 == 0
                   for s in range(8, 43))
    print('supporting lines and rigid order-42 count passed')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    check_arithmetic()
    test_windows()
