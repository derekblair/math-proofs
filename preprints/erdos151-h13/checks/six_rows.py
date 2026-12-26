"""An independent pair test for the three cap-six ranges, using maximal sets."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tight_catalogue import SLOPES, catalogue


def maximal_sets(graph):
    """Bron-Kerbosch on the complement, including all maximum sets."""
    full = (1 << len(graph))-1
    adj = [full ^ (row | (1 << i)) for i, row in enumerate(graph)]

    def visit(picked, left, excluded):
        if not left and not excluded:
            yield picked
            return
        pivot = (left | excluded).bit_length()-1
        choices = left & ~adj[pivot]
        while choices:
            bit = choices & -choices
            choices ^= bit
            common = adj[bit.bit_length()-1]
            yield from visit(picked | bit, left & common, excluded & common)
            left ^= bit
            excluded |= bit

    return list(visit(0, full, 0))


def pair_number(graph, cap=6):
    rows = maximal_sets(graph)
    assert len(set(rows)) == len(rows)
    assert max(row.bit_count() for row in rows) == cap
    tests = [row for row in rows if row.bit_count() == cap]
    miss = [sum(1 << j for j, test in enumerate(tests) if not (row & test)) for row in rows]
    # No row meets all tests by itself, so repetitions cannot help.
    assert all(miss)
    onward = [sum(1 << j for j in range(i+1, len(rows)) if not (m & miss[j]))
              for i, m in enumerate(miss)]

    def largest(pool):
        best = 0
        while pool.bit_count() > best:
            bit = pool & -pool
            pool ^= bit
            best = max(best, 1 + largest(pool & onward[bit.bit_length()-1]))
        return best

    return largest((1 << len(rows))-1)


def main():
    # Exercise both sizes of maximal independent sets on a three-vertex path.
    assert set(maximal_sets((2, 5, 2))) == {2, 5}
    for q, first in ((19, 36), (20, 43), (21, 50)):
        for edges in range(first, 8*q-115):
            cores = catalogue(q, edges, SLOPES[q, edges])
            sizes = Counter(pair_number(graph) for graph in cores)
            assert all(n < 6 for n in sizes)
            print('order', q, 'edges', edges, 'graphs', len(cores),
                  'maximum compatible rows', sorted(sizes.items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
