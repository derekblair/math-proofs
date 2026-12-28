"""Finite checks for the ternary bank, exact binary mail and named line family."""

from collections import Counter
from itertools import product
from math import factorial

from jump_annotation_routes_replay import tape
from jump_bag_table_replay import accepts, advance, keys
from jump_decomposition_replay import cases, exact_width
from jump_modulator_replay import optima
from jump_prime_batch_replay import csize, line


def depth(x):
    """List tails and right-associated pairs, with no unfolding of natural leaves."""
    if isinstance(x, tuple):
        assert len(x) >= 2
        z = depth(x[-1])
        for item in reversed(x[:-1]):
            z = 1 + max(depth(item), z)
        return z
    if isinstance(x, list):
        z = 0
        for item in reversed(x):
            z = 1 + max(depth(item), z)
        return z
    return 0


def banks(stats):
    for n, edges in cases():
        if n > 4:
            break
        w = exact_width(n, set(edges) | {(j, i) for i, j in edges})
        active = {}
        for _ in range(n+1):
            active = advance(n, edges, w, active)
        # Keep a cell for every failed test. A valid empty leaf has one record.
        full = [[(flag, list(bag)) for flag, bag in active.get(key, ())] for key in keys(n)]
        assert len(full) == 3**n <= depth(full) <= csize(full)
        assert any(full)
        for key, cell in zip(keys(n), full):
            assert bool(cell) == (key in active)
            if cell:
                decoded = tuple((flag, tuple(bag)) for flag, bag in cell)
                assert decoded == active[key] and accepts(n, edges, w, key, decoded)
        stats['orders'] += 1
        stats['cells'] += len(full)
        stats['failures'] += full.count([])
    assert stats['failures']
    for n, w, e in product(range(161), range(8), range(7)):
        d, u = 2*e+1, (w+2)**(w+1)
        q, c = n//d, 1+n%11
        assert n+1 <= d*3**q and 2*q*e <= n
        if 3**n <= c*(u+n+1)**e:
            a = c*(2*d)**e
            assert 3**n <= a*u**e*3**(q*e)
            assert 3**n <= (a*u**e)**2
            stats['absorptions'] += 1
        else:
            stats['outside'] += 1


def digits(a):
    word = []
    while a:
        a, digit = divmod(a, 2)
        word.append(digit)
    return word


def unpack(word):
    return sum(d*2**i for i, d in enumerate(word))


def mail(stats):
    answers = []
    for p in (2, 3, 5, 7):
        for rows in ((), ((0, 1, 1),), ((0, 1, 2),), ((0, 1, 1),)*2):
            if p <= 1+sum(d for _, _, d in rows):
                continue
            q = line(p, 1, 0, rows)
            (n, matrix), _, target = q[1]
            edges = {(i, j) for i, row in enumerate(matrix) for j, x in enumerate(row) if x}
            score, count, _ = optima(n, edges)
            assert score == target
            answers.append((q, count))
    # Repeat every question in reverse order and keep its whole code.
    answers += answers[::-1]
    for batch in ([], answers[:1], answers):
        transcript = [(q, digits(a)) for q, a in batch]
        assert [(q, unpack(word)) for q, word in transcript] == batch
        cap = len(batch)+1
        for (q, word), (_, a) in zip(transcript, batch):
            y = csize(q)
            assert len(word) == a.bit_length() <= q[1][0][0]**2+1
            assert csize(word) <= 3*len(word)+1
            assert csize((q, word)) <= y+3*y*y+5
            cap += y+3*y*y+5
        assert csize(transcript) <= cap
        stats['reply occurrences'] += len(batch)
    for n in range(257):
        for a in (2**n-1, 2**n, 2**n+1, factorial(n)):
            word = digits(a)
            assert len(word) == a.bit_length()
            assert csize(word) <= 3*len(word)+1
            assert unpack(word) == unpack(word+[0, 0]) == a
            stats['integer tests'] += 1
            stats['longest'] = max(stats['longest'], len(word))


def lines(stats):
    for k, m in product(range(3), range(5)):
        n = (k+1)*m
        term = ('empty',)
        for i, j in reversed(list(product(range(k+1), range(m)))):
            term = ('fork', ('leaf', i*m+j, i), term)
        code = list(tape(term))
        assert len(code) == 2*n+1
        assert code == [(1, x//m, x) for x in range(n)] + [(0, 0, 0)] + [(2, 0, 0)]*n
        assert csize(((k+1, n, code), ([], []))) <= 6*(k+12)**2*(m+1)**2
        # Witness each register vector with a distinct word using empty panels.
        # Read only the leaf flags, rejecting a second name in the same slot.
        directory = {}
        for row in product([None, *range(m)], repeat=2*(k+1)):
            flags = tuple(row[2*i+d] == j for i, j, d in product(range(k+1), range(m), range(2)))
            slots = [None]*len(row)
            for x, bit in enumerate(flags):
                if bit:
                    v, d = divmod(x, 2)
                    i, j = divmod(v, m)
                    assert slots[2*i+d] is None
                    slots[2*i+d] = j
            assert tuple(slots) == row
            directory[flags] = not any(flags)
        assert len(directory) == (m+1)**(2*(k+1)) and sum(directory.values()) == 1
        assert len(directory) <= depth((0, [], list(directory.values())))
        stats['lines'] += 1
        stats['witnesses'] += len(directory)
        stats['open'] += len(directory)-1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    for test in (banks, mail, lines):
        totals = Counter()
        test(totals)
        print(test.__name__, dict(sorted(totals.items())))
