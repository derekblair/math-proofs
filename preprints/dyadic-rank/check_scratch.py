"""Small finite comparisons for measuring and reusing linked scratch arrays."""
from collections import Counter
from itertools import permutations
from math import prod


def directory(rows):
    """Lay out first occurrences in a padded block with poisoned slack."""
    spans, keys, stamps = [], [], [None] * len(rows)
    for x, row in enumerate(rows):
        start = len(keys)
        for y in row:
            if stamps[y] != x:
                stamps[y] = x
                keys.append(y)
        spans.append((start, len(keys)))
    d = len(keys)
    keys.extend([None] * ((1 << d.bit_length()) - 1 - d))
    return spans, keys, d


def survey(spans, keys, d):
    n = len(spans)
    g = n.bit_length()
    h = 2*g
    mask = (1 << h) - 1
    peak = reads = 0
    fee = g+1 + h  # vertex loop termination and initial peak
    for start, stop in spans:
        count = 0
        fee += 2*g+1 + (5*g+1) + (h+1) + h
        for i in range(start, stop):
            lo, hi = spans[keys[i]]
            reads += 1
            diff = hi + (mask ^ lo) + 1
            assert diff >> h == 1 and (diff & mask) == hi-lo
            count += diff & mask
            assert count <= mask
            fee += 2*h+1 + (3*g+1) + (5*g+1) + 2*h
        peak = max(peak, count)
        fee += 2*h+1
    assert reads == d
    touches = min(n, peak)
    fee += (2*h+1) + (g+1) + 4  # clip, test n, request and retire both arrays
    fee += peak*(5*g+1) + touches*(2*g+1)
    return peak, touches, fee


def sweep(n, rows, p):
    if p == 0:
        return [(x, y, 0) for x, y in permutations(range(n), 2)], [], Counter()
    spans, keys, d = directory(rows)
    peak, cap, fee = survey(spans, keys, d)
    g = n.bit_length()
    base = 1 << (2*g)
    assert peak < base and cap < 1 << g
    # The source tag is test instrumentation. A stale cell keeps its old tag.
    nodes, live, heads = [None]*peak, [None]*cap, [0]*n
    headers, images = [], []
    walks = pushes = touches = longest = 0
    for x in range(n):
        used = touched = visits = 0
        fee += 2*g + g  # two cursor resets
        for i in range(*spans[x]):
            a = keys[i]
            for j in range(*spans[a]):
                y = keys[j]
                visits += 1
                if a == x or a == y:
                    continue
                count, prev = divmod(heads[y], base)
                if count == 0:
                    assert touched < cap
                    live[touched] = (x, y)
                    touched += 1
                assert used < peak and count+1 < 1 << g
                nodes[used] = (x, a*base + prev)
                heads[y] = (count+1)*base + used
                used += 1
        walks += visits
        pushes += used
        touches += touched
        longest = max(longest, visits)
        for j in reversed(range(touched)):
            tag, y = live[j]
            assert tag == x
            count, pos = divmod(heads[y], base)
            assert count > 0
            if x != y and count >= p:
                for _ in range(count):
                    assert pos < used
                    tag, word = nodes[pos]
                    assert tag == x
                    a, pos = divmod(word, base)
                    images.append(a)
                assert pos == 0
                headers.append((x, y, len(images)))
            heads[y] = 0
        assert not any(heads)
    assert longest == peak <= min(d, walks)
    bits = g*(3*n + 3*peak + cap)
    limit = g*(4*n + 3*min(d, walks))
    assert bits <= limit
    assert fee == (8*g+7) + n*(18*g+4) + d*(16*g+3) + peak*(5*g+1) + cap*(2*g+1)
    bound = (8*g+7) + n*(20*g+5) + d*(21*g+4)
    assert fee <= bound
    return headers, images, Counter(cases=1, arcs=d, walks=walks, pushes=pushes,
        touches=touches, jobs=len(headers), images=len(images), nodes=peak, live=cap,
        bits=bits, limit=limit, smaller=int(bits < limit), fee=fee, bound=bound)


def compare(rows, p):
    headers, images, stats = sweep(len(rows), rows, p)
    compact = [list(dict.fromkeys(row)) for row in rows]
    expected, data = [], []
    visits = pushes = touches = 0
    loopless = all(x not in row for x, row in enumerate(compact))
    longest = 0
    for x, row in enumerate(compact):
        before = pushes
        buckets = {}
        for a in row:
            for y in compact[a]:
                visits += 1
                if a != x and a != y:
                    buckets.setdefault(y, []).append(a)
                    pushes += 1
        touches += len(buckets)
        longest = max(longest, pushes-before)
        for y in reversed(buckets):
            if x != y and len(buckets[y]) >= p:
                data.extend(reversed(buckets[y]))
                expected.append((x, y, len(data)))
    assert (headers, images) == (expected, data)
    assert (stats["walks"], stats["pushes"], stats["touches"]) == (visits, pushes, touches)
    if loopless:
        assert longest == stats["nodes"] and pushes == visits
    return stats


def cases():
    for n in range(4):
        for mask in range(1 << (n*n)):
            yield [[y for y in range(n) if mask >> (x*n+y) & 1] for x in range(n)]
    yield [[1, 2, 1, 2], [3, 3], [3], []]
    yield [[1, 2, 3], [2, 3], [0, 1], []]  # distinct maxima for nodes and touches
    yield [[3]*257, [3], [3], []]  # nonempty directory with no walks
    yield [[j for j in range(7) if j != i]*2 for i in range(7)]
    yield [list(reversed(range(15)))*2 for _ in range(15)]
    yield [[(i+1) % 15] for i in range(15)]


def signed():
    entries = sums = nonzero = 0
    for rows in ([[1, 1], [2], []], [[2, 1, 2], [3], [3, 3], []],
                 [[j for j in range(5) if j != i]*2 for i in range(5)]):
        n = len(rows)
        for p in range(4):
            weights = [[(i+2*j) % 5 - 2 for j in range(n)] for i in range(p+2)]
            headers, images, _ = sweep(n, rows if p else None, p)
            actual = [[0]*n for _ in weights]
            start = 0
            for x, y, stop in headers:
                for middle in permutations(images[start:stop], p):
                    assignment = (x, y) + middle
                    term = prod(w[a] for w, a in zip(weights, assignment))
                    for line, a in zip(actual, assignment):
                        line[a] += term
                start = stop
            assert start == len(images)
            expected = [[0]*n for _ in weights]
            total = 0
            for a in permutations(range(n), p+2):
                if all(z in rows[a[0]] and a[1] in rows[z] for z in a[2:]):
                    term = prod(weights[i][v] for i, v in enumerate(a))
                    total += term
                    for i, v in enumerate(a):
                        expected[i][v] += term
            assert actual == expected and all(sum(line) == total for line in actual)
            entries += n*len(weights)
            nonzero += sum(value != 0 for line in actual for value in line)
            sums += len(weights)
    print("signed entries, nonzero, row sums", entries, nonzero, sums)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for n in range(5):
        headers, data, stats = sweep(n, None, 0)
        assert headers == [(x, y, 0) for x in range(n) for y in range(n) if x != y]
        assert not data and not stats
    for p in (1, 2, 64):
        totals = Counter()
        for rows in cases():
            result = compare(rows, p)
            totals.update(result)
        print("arity", p, dict(totals))
        if p == 1:
            print("15-cycle", dict(result))
    signed()
