"""Compare a numerical transition directory against the typed postfix replay.

Populate the fragment used by nonzero entries of a small corpus, once
per palette. All matrices are present. Fail on missing lookups. The
full four-layer domains in the proof are far too large to materialize.
"""

from collections import Counter
from itertools import product
from random import Random

from jump_annotation_dense_replay import (
    BITS, encode, evaluate, feasible, initial, joins, named, pack, passes,
    postfix, unary,
)
from jump_annotation_routes_replay import routes, tape


def corpus(k):
    empty = ('empty',)
    a = ('leaf', 0, 0)
    if k == 1:
        return [empty, a, ('fork', empty, a), ('fork', a, ('leaf', 1, 0))]
    pair = ('fork', a, ('leaf', 1, 1))
    edge = ('link', 0, 1, pair)
    twins = ('paint', 1, 0, pair)
    return [pair, edge, ('link', 1, 0, pair), ('link', 1, 0, edge), twins,
            ('link', 0, 1, ('fork', twins, ('leaf', 2, 1)))]


def collect(k, terms):
    colours = tuple(range(k))
    panels = list(product(BITS, repeat=k*k))
    blank = (pack(initial()), True)
    leaves = {(i, a, b): (pack(initial((i, a, b))), True)
              for i, a, b in product(colours, BITS, BITS)}
    reports = dict.fromkeys([blank, *leaves.values()])
    steps, forks = {}, {}
    for term in terms:
        stack = []
        for op, i, j in tape(term):
            if op == 0:
                next_rows = [blank]
            elif op == 1:
                next_rows = [leaves[i, a, b] for a, b in product(BITS, repeat=2)]
            elif op == 2:
                right, left = stack.pop(), stack.pop()
                next_rows = {}
                for s, t in product(left, right):
                    live, after = joins(s[0], t[0])
                    for p, q in product(panels, repeat=2):
                        want = frozenset(cell for cell, present in
                                         zip(product(BITS, colours, colours), p+q) if present)
                        data, fits = after[want & live]
                        out = (data, s[1] and t[1] and fits and want <= live)
                        forks[s, t, p, q] = out
                        next_rows[out] = None
            else:
                next_rows = {}
                for s in stack.pop():
                    data, fits = unary(s[0], 'paint' if op == 3 else 'link', i, j)
                    out = (data, s[1] and fits)
                    steps[op, i, j, s] = out
                    next_rows[out] = None
            reports.update(dict.fromkeys(next_rows))
            stack.append(next_rows)
        assert len(stack) == 1
    return list(reports), panels, blank, leaves, steps, forks


def renumber(fragment, rng):
    rs, ps, blank, leaves, steps, forks = fragment
    states, panels = list(rs), list(ps)
    rng.shuffle(states)
    rng.shuffle(panels)
    rid = {s: i for i, s in enumerate(states)}
    pid = {p: i for i, p in enumerate(panels)}
    rows, ids = list(rid.values()), list(pid.values())
    rng.shuffle(rows)
    rng.shuffle(ids)
    book = (rows, ids, rid[blank], [ok and passes(s) for s, ok in states], panels,
            {key: rid[out] for key, out in leaves.items()},
            {(op, i, j, rid[s]): rid[out] for (op, i, j, s), out in steps.items()},
            {(rid[s], rid[t], pid[p], pid[q]): rid[out] for (s, t, p, q), out in forks.items()})
    return rid, book


def interpret(book, k, cs, n, code, w, d):
    rows, ids, blank, passing, panels, leaves, steps, forks = book
    mask = (1 << d) - 1
    offset, stack, trace = 0, [], []
    area = len(cs)**2

    def choices(start):
        return [p for p in ids if all(bit == panels[p][i*k+j]
                for bit, (i, j) in zip(w[start:start+area], product(cs, repeat=2)))]

    for op, i, j in code:
        sums = Counter()
        if op == 0:
            sums[blank, 0] = 1
        elif op == 1:
            for flags in product(BITS, repeat=2):
                if all(a == b for a, b in zip(flags, w[offset:])):
                    sums[leaves[i, *flags], int(flags[1])] += 1
            offset += 2
        elif op == 2:
            right, left = stack.pop(), stack.pop()
            for (s, x, a), (t, y, b), p, q in product(
                    left, right, choices(offset), choices(offset+area)):
                sums[forks[s, t, p, q], x+y] += (a*b) & mask
            offset += 2*area
        else:
            for s, x, a in stack.pop():
                sums[steps[op, i, j, s], x] += a
        packed = [(s, x, a) for s, x in product(rows, range(n+1))
                  if (a := sums[s, x] & mask)]
        stack.append(packed)
        trace.append((offset, {(s, x): a for s, x, a in packed}))
    bins = [0]*(n+1)
    if len(w) <= offset:
        for s, x, a in stack.pop():
            if passing[s]:
                bins[x] = (bins[x]+a) & mask
    return trace, tuple(encode(x, d) for x in bins)


def main():
    stats = Counter()
    rng = Random(19669)
    for k in (1, 2):
        terms = corpus(k)
        fragment = collect(k, terms)
        books = [renumber(fragment, rng) for _ in range(2)]
        stats['books'] += len(books)
        stats['fork entries'] += len(fragment[-1])
        stats['unary entries'] += len(fragment[-2])
        stats['report IDs'] += len(fragment[0])
        for term, cs in product(terms, [tuple(range(k)), tuple(reversed(range(k))) + (0,)]):
            labels, arcs, raw = named(term, cs, set())
            n, code = len(labels), tuple(tape(term))
            width = len(routes(n, cs, code)[0])
            assert width == len(raw)
            probes = {(), raw, raw+(False,), (True,)*width, (False, True)*int(width/2)}
            answers = [(named(term, cs, s)[2], len(s)) for s in feasible(labels, arcs)]
            for word, _ in answers:
                for i in range(width):
                    probes.update((word[:i+1], word[:i]+(not word[i],)))
            for w in probes:
                for d in ([width+1] if w else [0, 1, 2, width+1]):
                    trace, words = evaluate(tuple(postfix(term)), n, cs, w, d)
                    expected = Counter(j for z, j in answers if z[:len(w)] == w)
                    assert words == tuple(encode(expected[j] % (1 << d), d) for j in range(n+1))
                    for rid, book in books:
                        numeric, bins = interpret(book, k, cs, n, code, w, d)
                        assert bins == words
                        for (cursor, table), cell in zip(trace, numeric, strict=True):
                            assert cell == (cursor, {(rid[s], j): v for s, vs in table.items()
                                                    for j, v in enumerate(vs) if v})
                            stats['frames'] += 1
                        stats['histograms'] += 1
                        stats['short widths'] += d < width+1
                        stats['overlong'] += len(w) > width
                        stats['repeated colours'] += len(cs) > k
    print('numerical directories', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    main()
