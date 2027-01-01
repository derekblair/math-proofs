"""Linked good sixes at 132 edges, without the 25/67 placement test.

Assume §§714–715, the marked floors 67,77,84 at orders 25,26,27
and the cap-six floors and numberings of §§143,154,243–244.
Replay the small inputs and the arithmetic, not the numbered covers.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_active import alternative
from cut83 import inputs
from floor_extensions import valid
from good_six import families, MARKS
from seven_extensions import possible


def tables():
    # The five neighbors of a degree-five vertex would supply five
    # rows. Both searches enlarge them and allow repetitions.
    cores = inputs(21, 51)
    assert len(set(cores.values())) == len(cores) == 4
    for graph in cores.values():
        assert valid(graph, 6, 51)
        assert not possible(graph, 5, 5*6, enlarge=True)
        assert not alternative(graph, 5)
    graph, = inputs(22, 60).values()
    assert valid(graph, 6, 60)
    degrees = Counter(map(int.bit_count, graph))
    assert degrees == {5: 12, 6: 10}
    print('21/51 tables, five enlarged rows, 22/60 degrees', len(cores), 0,
          sorted(degrees.items()))
    return min(degrees)


def labels():
    floors = {25: 67, 26: 77, 27: 84}
    links = {n: e - 172 + 9*(38-n) for n, e in floors.items()}
    assert links == {25: 12, 26: 13, 27: 11}
    cases = Counter()
    for pairs, good, weight in families():
        rows = [{p for p in pairs if a in p} for a in MARKS]
        six = {a for a in MARKS if len(rows[a]) == 2}
        orders = {a: sorted(30-len(rows[a] | rows[b]) for b in MARKS if b != a)
                  for a in good}
        for a, ns in orders.items():
            if 27 in ns:
                assert ns == [25,25,25,26,27]
                continue
            # Neither partner is a six. At most four disjoint labels
            # can supply neighbors of each of the two doubles.
            assert ns == [25,25,26,26,26]
            f = sum(set(p).isdisjoint(q) for p in rows[a] for q in pairs)
            assert f <= 8 and sum(links[n] for n in ns) > 53+f
        if any(27 not in ns for ns in orders.values()):
            cases['excluded'] += weight
            continue
        linked = [p for p in pairs if set(p) <= set(good)]
        assert len(linked) == 1
        a, b = linked[0]
        assert a in six and b in six
        # Four pairs on each side besides ab, then ab itself.
        assert sum(links[n] for x in (a,b) for n in orders[x] if n != 27) + 11 == 109
        rest = set(pairs) - rows[a] - rows[b]
        assert len(rest) == 5
        assert sorted(sum(i in p for p in rest) for i in MARKS if i not in (a,b)) == [2,2,3,3]
        cases['linked'] += weight
    assert cases == {'excluded': 2265, 'linked': 360}
    print('labelled inventories excluded, linked', cases['excluded'], cases['linked'])


def losses(tight_min):
    # C consists of five distinct pairs on four marks. Disjoint pairs
    # form a matching. The t neighbors of z in C are independent.
    C = [(0,1), (0,2), (0,3), (1,2), (1,3)]
    allowed = [(i,j) for i,j in combinations(range(5),2) if set(C[i]).isdisjoint(C[j])]
    assert len(allowed) == 2 and len(set(sum(allowed, ()))) == 4
    # Two fours sharing a mark would leave at least 18 vertices at
    # cap five. Thus at most two fours occur. Total degree D is
    # 10+B+2k, at least 23. In §732 use 109+p in place of 107+p.
    cases = Counter()
    for k, g, p in product(range(3), range(2), range(27*7//2-84+1)):
        for t in range(5-k+1):
            upper = 92-10+35+t+g-(109+p)
            assert upper == 8+t+g-p
            for ds in combinations_with_replacement(range(4,8), 5):
                D = sum(ds)
                if ds.count(4) > 2 or D-10 > upper:
                    continue
                assert 23 <= D <= 24-p and max(ds) <= 6 and t >= 4
                B = D-10-2*k
                # Loss on O after subtracting the marks (two units)
                # and C. Each mark of degree six sees two doubles.
                loss = 27*7-2*(84+p)-2-(35-D)
                floors = {4:60, 5:52, 6:44}
                need = sum(floors[d]+7*d-(84+p) for d in ds)
                assert need == 40-D-5*p
                cases[k] += 1
                if k == 0:
                    # Adjoining all of C leaves cap two among the
                    # untouched vertices of O. Each repeat costs at most 3.
                    assert 13 == 18-5 <= B <= 14-p
                    assert need > 4+loss+3*(B-13)
                else:
                    assert (k,g,p,t,B,ds) == (1,1,0,4,11,(4,4,5,5,5))
                    # Each independent four missing one edge endpoint
                    # touches ten of O (cap three). Each endpoint has
                    # at least one O contact. Thus both have degree four
                    # and all contacts are distinct by triangle freedom.
                    assert B-(18-8) == 4-2-1 == 1
                    assert need == 4+loss+2*(7-4)
                    # Equality gives a 22/60 cut at either endpoint.
                    # A surviving five sharing a mark drops below five.
                    for edge in allowed:
                        for i in edge:
                            assert any(j not in edge and set(C[i]).intersection(C[j])
                                       for j in range(5))
                    assert max(ds)-1 < tight_min
    assert cases == {0: 6, 1: 1}
    print('degree and contact cases with zero, one internal edge', cases[0], cases[1])


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit('usage: python3 -IB linked109.py')
    tight_min = tables()
    labels()
    losses(tight_min)
