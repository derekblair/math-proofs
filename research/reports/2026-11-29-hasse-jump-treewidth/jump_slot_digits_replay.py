"""Compare numerical extrema words and writes with ordered set partitions."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product


def compress(xs):
    return tuple(len({y for y in xs if y < x}) for x in xs)


@cache
def catalogue(d, p):
    def dense(word):
        levels = tuple(x // d for x in word)
        return compress(levels) == levels

    return tuple(filter(dense, product(range(d*p), repeat=p)))


def rows(n, p):
    return [(j, *word) for j in range(n+1) for word in catalogue(2, p)]


def partitions(xs):
    """Insert the next token into a block or into any gap as a new block."""
    if not xs:
        yield ()
        return
    x = {xs[-1]}
    for blocks in partitions(xs[:-1]):
        for i, group in enumerate(blocks):
            yield blocks[:i] + (group | x,) + blocks[i+1:]
        for i in range(len(blocks)+1):
            yield blocks[:i] + (x,) + blocks[i:]


def subsets(xs):
    for size in range(len(xs)+1):
        yield from map(set, combinations(xs, size))


def encode(xs, blocks, free, d=2):
    rank = {x: i for i, group in enumerate(blocks) for x in group}
    return tuple(d*rank[x] + (x in free) for x in xs)


def decode(xs, word, d):
    rank = compress(tuple(a // d for a in word))
    blocks = tuple({x for x in xs if rank[xs.index(x)] == j} for j in range(len(set(rank))))
    return blocks, {x for x in xs if word[xs.index(x)] % d}


def check_words(stats):
    for d, limit in [(1, 6), (2, 4)]:
        for p in range(limit+1):
            xs = (27, 2, 9, 5, 19, 12)[:p]
            words = catalogue(d, p)
            expected = sorted(encode(xs, groups, flags, d) for groups in partitions(xs)
                              for flags in (subsets(xs) if d == 2 else [set()]))
            assert list(words) == expected and len(set(words)) == len(words)
            stats["raw vectors"] += (d*p)**p
            stats[f"stride {d} words"] += len(words)
            if d == 2:
                assert rows(3, p) == sorted((j, *w) for w in expected for j in range(4))
                stats["rows"] += len(words)*4
            for word in words:
                groups, free = decode(xs, word, d)
                # Transport the same weak order to a different enumeration of the pins.
                for ys in permutations(xs) if p <= 4 else (xs, xs[::-1], tuple(sorted(xs))):
                    changed = tuple(word[xs.index(y)] for y in ys)
                    assert encode(ys, groups, free, d) == changed
                    assert decode(ys, changed, d) == (groups, free)
                    stats["round trips"] += 1


def refine(xs):
    """Stable partitions by principal downsets, including repeated products."""
    out = list(xs)
    for pivot in xs:
        out = [x for x in out if x <= pivot] + [x for x in out if x > pivot]
    return out


def ports(bank, colours):
    return {4*c + 2*bank + direction for c in colours for direction in (0, 1)}


def check_supports(stats):
    for k in range(4):
        legal = set(range(k))
        frames = [(), (0,), (k,), (k+1, k), (41, 41)]
        frames += [tuple(reversed(range(k))) + extra for extra in [(), (k, k), (0, 0)]]
        cases = [(0, 0, 0), (1, 0, 0), (1, k, 0), (2, 0, 0), (4, 0, 1), (31, k, k)]
        cases += [(3, i, j) for i, j in product([0, k, k+1], repeat=2)]
        for (tag, i, j), bank, left, right in product(cases, (0, 1), frames, frames):
            if tag < 2:
                raw, expected = ((), set()) if tag == 0 else ((i,), {i})
            elif tag == 2:
                raw, expected = left + right, set(left) | set(right)
            elif tag == 3:
                raw = tuple(j if x == i else x for x in left)
                expected = (set(left) - {i}) | ({j} if i in left else set())
            else:
                raw, expected = left, set(left)
            out = refine(list(dict.fromkeys(raw)))
            assert out == sorted(expected)
            passed = all(c < k for c in out)
            assert passed == (expected <= legal)
            stats["passing" if passed else "rejected"] += 1
            if not passed:
                continue
            assert len(ports(bank, out)) <= 2*k
            if k == 0:
                assert not out
                stats["empty palette passes"] += 1
            if tag >= 2:
                x = ports(0 if tag == 2 else bank, left)
                assert len(x) <= 4*k
                if tag == 3:
                    assert len(set(left)) <= k+1
                    stats["extra paint colour"] += len(set(left)) == k+1
                if tag == 2:
                    y = ports(1, right)
                    assert x.isdisjoint(y) and len(x | y) <= 4*k
                    assert refine(list(x) + list(y)) == sorted(x | y)
        allowance = (2*k+1)**(2*k)*2**(2*k) + (4*k+1)**(4*k)
        assert (8*k+1)**(4*k) <= allowance**2


def collapse(levels, flags):
    """Identify corresponding incoming and outgoing pins of two colours."""
    extreme = min(levels[::2]), max(levels[1::2])
    bits = []
    for direction, value in enumerate(extreme):
        winners = [i for i in (direction, direction+2) if levels[i] == value]
        bits.append(len(winners) == 1 and flags[winners[0]])
    return tuple(2*x+b for x, b in zip(compress(extreme), bits, strict=True))


def winners(groups, free):
    selected = []
    for blocks, side in [(groups, {0, 2}), (groups[::-1], {1, 3})]:
        group = next(block for block in blocks if side & block)
        selected.append((groups.index(group), len(side & group) == 1 and bool(side & group & free)))
    (a, u), (b, v) = selected
    return 2*(a > b)+u, 2*(b > a)+v


def check_unary(stats):
    for word in catalogue(2, 4):
        groups, free = decode((0, 1, 2, 3), word, 2)
        assert collapse(tuple(x//2 for x in word), [x % 2 for x in word]) == winners(groups, free)
        stats["paints"] += 1
        # Link the outgoing pin of the first colour to the incoming pin of the second.
        a, b = word[1:3]
        if a//2 < b//2:
            actual = (1, word)
        elif a == b and a % 2:
            actual = (-1, (word[0], a-1, b-1, word[3]))
        else:
            actual = None
        first = next(group for group in groups if group & {1, 2})
        if 2 not in first:
            assert actual == (1, word)
            stats["strict links"] += 1
        elif {1, 2} <= first & free:
            assert actual == (-1, encode(range(4), groups, free - {1, 2}))
            stats["tied links"] += 1
        else:
            assert actual is None
            stats["blocked links"] += 1


def labelled(m, table):
    return {key: (m+2*(len(table)-i), m+2*(len(table)-i)+1) for i, key in enumerate(table)}


def check_writes(m, table, lines, stats, modulus=None):
    names = labelled(m, table)
    tags = [(m+2*len(table)+1-pos, key[0]) for key, (pos, _) in names.items()]
    # Builder.batch starts with an existing memory and visits the tail first.
    memory = [-1, 1] + [1-i if i % 2 else i for i in range(2, m+2)]
    for key in reversed(table):
        pos, neg = names[key]
        assert (pos, neg) == (len(memory), len(memory)+1)
        s = pos-2
        block = [[(max(0, s+1-a), max(0, s+1-b)) for a, b in lines[key]], [(s+2, 0)]]
        for emitted, absolute in zip(block, (lines[key], [(0, pos)]), strict=True):
            desired = [(len(memory)-1-min(x, len(memory)-1),
                        len(memory)-1-min(y, len(memory)-1)) for x, y in absolute]
            assert emitted == desired
            stats["saturations"] += sum(x >= len(memory) for pair in absolute for x in pair)
            value = sum(memory[-1-x]*memory[-1-y] for x, y in emitted)
            memory.append(value % modulus if modulus else value)
            stats["writes"] += 1
        assert memory[neg] == (-memory[pos] % modulus if modulus else -memory[pos])
    for i, (address, degree) in enumerate(tags):
        assert address == 2*i+1 and degree == table[i][0]
        assert memory[-1-address] == memory[names[table[i]][0]]
        stats["tags"] += 1


def check_joint(stats):
    # Two banks, both carrying the same colour. Relative order within each bank is fixed.
    children = rows(2, 2)
    mid = 2*len(children)
    left, right = labelled(0, children), labelled(mid, children)
    lines, expected = defaultdict(list), defaultdict(list)
    for x, y in product(children, repeat=2):
        degree = x[0] + y[0]
        if degree > 2:
            continue
        digits = x[1:] + y[1:]
        ranks = tuple(a//2 for a in digits)
        for z in catalogue(1, 4):
            if compress(z[:2]) != ranks[:2] or compress(z[2:]) != ranks[2:]:
                continue
            sign = (len(set(z)) + len(set(ranks[:2])) + len(set(ranks[2:]))) % 2
            key = (degree, *collapse(z, [a % 2 for a in digits]))
            lines[key].append((left[x][sign], right[y][0]))
            stats["negative" if sign else "positive"] += 1
    # The independent sign counts shared levels. Dropping empty blocks yields each child.
    for groups in partitions((2, 0, 3, 1)):
        a = tuple(g & {0, 1} for g in groups if g & {0, 1})
        b = tuple(g & {2, 3} for g in groups if g & {2, 3})
        ties = sum(bool(g & {0, 1}) and bool(g & {2, 3}) for g in groups)
        for flags in subsets(range(4)):
            u, v = encode((0, 1), a, flags), encode((2, 3), b, flags)
            target = winners(groups, flags)
            for i in range(3):
                for j in range(3-i):
                    expected[(i+j, *target)].append((left[(i, *u)][ties % 2], right[(j, *v)][0]))
    assert lines.keys() == expected.keys()
    for key, terms in lines.items():
        lines[key] = refine(terms)
        assert lines[key] == sorted(expected[key])
        stats["repeated products"] += len(terms)-len(set(terms))
    check_writes(2*mid, children, lines, stats)
    assert not stats["saturations"]
    # With no child prefix, saturated products can square the latest value
    # repeatedly. Use the five-bit evaluator for this malformed request.
    check_writes(0, children, lines, stats, modulus=2**5)
    check_writes(7, rows(3, 4), defaultdict(list), stats)


def main():
    stats = Counter()
    check_words(stats)
    check_supports(stats)
    check_unary(stats)
    check_joint(stats)
    assert stats["saturations"] and stats["repeated products"] and stats["extra paint colour"]
    for name, count in sorted(stats.items()):
        print(name, count)


if __name__ == "__main__":
    main()
