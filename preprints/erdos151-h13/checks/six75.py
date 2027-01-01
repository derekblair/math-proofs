"""Check the unique six-row candidate selected by signatures75.cpp."""
from ast import literal_eval
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor_extensions import independent_sets, vertices
from seven_extensions import avoiding, maximal


def check(path):
    chosen, summary = path.read_text().splitlines()
    assert summary == 'tables 23409 maxima 0 0 0 0 17484 5924 1'
    assert chosen.startswith('six ')
    graph = tuple(map(int, chosen.split()[1:]))
    family = Path(__file__).resolve().parents[3]/'lean/MathProofs/Erdos151'
    text = (family/'RamseyLocalNumbering.lean').read_text().split('def Next.sixTable : Graph :=')[1]
    assert graph == tuple(literal_eval(text[:text.index(']')+1].strip()))
    assert len(graph) == 26 and sum(m.bit_count() for m in graph) == 150
    sets = independent_sets(graph, 8)
    assert not sets[8]
    rows = sorted(x for group in sets for x in group if maximal(graph, x))
    tags = list(avoiding(rows, sets[7], 26))
    assert all(tags)
    tails = [sum(1 << j for j in range(i+1, len(tags)) if not t & tags[j])
             for i, t in enumerate(tags)]

    def pack(pool, xs):
        if len(xs) == 6:
            yield xs
        elif pool.bit_count()+len(xs) >= 6:
            for i in vertices(pool):
                yield from pack(pool & tails[i], xs+(rows[i],))

    xs, = pack((1 << len(rows))-1, ())
    assert xs == (1483, 2759, 303189, 544938, 4538417, 9076786)
    bad = 5328896
    missed = [i for i, x in enumerate(xs) if not x & bad]
    assert bad in sets[5] and len(missed) == 4
    print('maximal rows', len(rows), 'independent sevens', len(sets[7]))
    print('unique six', *xs)
    print('independent five', *vertices(bad), 'missed by rows', *missed)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    check(Path(sys.argv[1]))
