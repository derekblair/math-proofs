"""Check the separator writer's arithmetic, prefixes and rank restoration.

Use python3 -B with assertions. Synthetic leaf scores and workspaces
isolate the controller from the independent graph costs in check_separator.
"""
from collections import Counter
from itertools import product
from random import Random

from check_direct import adc, before
from check_joint_split import merge
from check_peel import hosts, ranks
from check_separator import L, R, S, graphs, closed

# Leaf numbers refer to BOXES in check_separator.
TREE = ((0, (1, 2)), ((4, 3), (6, 5)))


def fold(tree, leaves, combine):
    if isinstance(tree, int):
        return leaves[tree]
    return combine(*(fold(branch, leaves, combine) for branch in tree))


def poll(n, lengths, scores, stats):
    e = lengths[0]
    b = 3*n.bit_length()+e.bit_length()+5
    limit = 1 << b
    assert 7*(n+1+e+n**3) < limit
    assert max(lengths) <= e and max(scores) <= n**3
    columns = 0

    def add(x, y, carry=0):
        nonlocal columns
        columns += b
        a = adc(b, x, y, carry)
        assert a == x+y+carry < limit
        return a

    def leaf(size, score):
        count = 0
        for _ in range(size):
            count = add(count, 0, 1)
        return add(add(n, count, 1), score)

    old, *leaves = [leaf(k, s) for k, s in zip(lengths, scores, strict=True)]
    new = fold(TREE, leaves, add)
    prefer = before(b, new, old)
    columns += b
    assert columns == (sum(lengths)+23)*b <= (8*e+23)*b
    assert old == n+1+e+scores[0]
    assert new == 7*(n+1)+sum(lengths[1:])+sum(scores[1:])
    assert prefer == (new < old)
    stats.update(tests=1, wins=prefer, ties=new == old, columns=columns, occurrences=sum(lengths))


def arithmetic(rng):
    stats = Counter()
    for n in range(21):
        for e in range(25):
            for _ in range(6):
                sizes = [e]+[rng.randrange(e+1) for _ in range(7)]
                scores = [rng.randrange(n**3+1) for _ in range(8)]
                poll(n, sizes, scores, stats)
                delta = 6*(n+1)+sum(sizes[1:])-e
                for off in (-1, 0, 1):
                    if 0 <= delta+off <= n**3:
                        poll(n, sizes, [delta+off]+[0]*7, stats)
    for n in (2, 9):
        for power in (8, 12, 15):
            e = 1 << power
            poll(n, [e]*8, [n**3]*8, stats)
    assert stats['wins'] and stats['ties']
    print('poll', dict(stats))


def prefixes(rng):
    stats = Counter()
    # One signed field spans Y cells. Test each leaf as the unique bottleneck.
    for b in (0, 1, 2, 6, 12):
        y = b+1
        bias = 1 << b
        for bottleneck in range(8):
            for _ in range(10):
                needs = [y+rng.randrange(2*y) for _ in range(7)]
                if bottleneck < 7:
                    needs[bottleneck] += 6*y
                values = [rng.randint(-(bias//8), bias//8) for _ in needs]
                need = fold(TREE, needs, lambda a, c: max(a, y+c))
                assert need <= max(needs)+3*y

                def run(node, start, tape):
                    if isinstance(node, int):
                        if len(tape) < start+needs[node]:
                            stats['fail_at_'+str(node)] += 1
                            return False
                        # Dirty the whole approved workspace before sending one answer.
                        tape[start:start+needs[node]] = [rng.randrange(2) for _ in range(needs[node])]
                        value = values[node]
                    else:
                        if not run(node[0], start, tape) or not run(node[1], start+y, tape):
                            return False
                        value = merge(b, read(start, tape), read(start+y, tape))
                        stats['merges'] += 1
                    tape[start:start+y] = [(value+bias) >> j & 1 for j in range(y)]
                    return True

                def read(i, tape):
                    return sum(x << j for j, x in enumerate(tape[i:i+y]))-bias

                for length in range(need+4):
                    tape = [rng.randrange(2) for _ in range(length)]
                    old = tape.copy()
                    ok = run(TREE, 0, tape)
                    assert ok == (need <= length)
                    assert len(tape) == length and tape[need:] == old[need:]
                    if ok:
                        assert read(0, tape) == sum(values)
                    stats.update(tapes=1, success=ok, late=not ok and length >= needs[0])
    assert all(stats['fail_at_'+str(i)] for i in range(7))
    print('prefixes', dict(stats))


def restoration(rng):
    stats = Counter()
    for raw in hosts(5, True, rng):
        n = len(raw)
        order = rng.sample(range(n), n)
        choices = [(L, R, S) if len(set(row)) == n-1 else (L, R) for row in raw]
        for labels in product(*choices):
            if not closed(raw, labels):
                continue
            hubs = {x for x, a in enumerate(labels) if a == S}
            stats.update(colourings=1, many=len(hubs) >= 2)
            for b, side in enumerate(graphs(raw, labels)[:2]):
                old = [[y for y in row if labels[x] == labels[y] == b] for x, row in enumerate(raw)]
                saved = [set(row) for row in old]
                active = {x for x, a in enumerate(labels) if a == b}
                extra = active | hubs
                for x, row in enumerate(side):
                    expected = saved[x] | (extra if x in hubs else hubs if x in active else set())
                    assert set(row) == expected-{x}
                for u, v in zip(ranks(old, order), ranks(side, order), strict=True):
                    assert u <= v <= u+2
                    stats.update(cuts=1, tight=v == u+2)
    assert stats['tight']
    print('restore', dict(stats))


def universal_rows(rng):
    """Reuse one mark bank and clear it even on rejected rows."""
    from check_separator import discovery

    stats = Counter()

    def equal(h, x, y):
        lo, hi = before(h, x, y), before(h, y, x)
        assert (lo, hi) == (x < y, x > y)
        return not (lo or hi)

    def scan(raw):
        n, e = len(raw), sum(map(len, raw))
        h = n.bit_length()
        marks = [False]*n
        probes, columns = n, 0
        result = []
        for x, row in enumerate(raw):
            c = 0
            for y in reversed(row):
                assert 0 <= y < n < 1 << h
                seen = marks[y]
                marks[y] = True
                probes += 2
                c = adc(h, c, 0, int(not seen))
                columns += h
                stats['duplicates' if seen else 'first'] += 1
            assert c == len(set(row)) < 1 << h
            for y in row:
                marks[y] = False
                probes += 1
            assert not any(marks)
            if equal(h, c, n-1):
                result.append(x)
            columns += 2*h
        labels = discovery(raw)
        assert result == [x for x, label in enumerate(labels) if label == S]
        assert result == [x for x, row in enumerate(raw) if set(row) == set(range(n))-{x}]
        assert probes == n+3*e and columns == h*(e+2*n)
        charge = probes*(h+2)+columns
        assert charge <= (n+1+e)*(4*h+6)
        stats.update(hosts=1, empty=n == 0, rows=n, hubs=len(result), occurrences=e,
                     unsorted=any(row != sorted(row) for row in raw), probes=probes,
                     columns=columns, charge=charge)
        stats['none' if not result else 'one' if len(result) == 1 else 'many'] += 1
        return result

    for limit, symmetric in ((4, False), (5, True)):
        for raw in hosts(limit, symmetric, rng):
            scan(raw)
    # Row 1 has length n-1 but just one target. Row 2 omits vertex 0
    # despite its length. Both true hubs must still be returned in order.
    long = [[8, 2, 1, 4, 5, 3, 7, 6]*1024, [0]*8, [3, 6, 5, 4, 1, 7, 8]*2048,
            [2, 8, 5, 7, 4, 0, 1, 6], [], [], [], [], []]
    assert scan(long) == [0, 3]
    # A greater count cannot occur on a loopless row. Exercise the
    # reverse comparison separately at every tested nonzero width.
    for h in range(1, 5):
        assert not equal(h, (1 << h)-1, (1 << h)-2)
    assert all(stats[k] for k in ('empty', 'unsorted', 'first', 'duplicates', 'none', 'one', 'many'))
    print('universal rows', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    stream = Random(182913)
    arithmetic(stream)
    prefixes(stream)
    restoration(stream)
    universal_rows(stream)
