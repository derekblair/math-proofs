"""Compare edit scripts with independent group costs and local derivations.

Use explicit tree arities, distinguishing unary padding from a genuine tip.
The full ordered product is counted by its recurrence, without allocating it.
Check the predecessor journal separately against the intersection of all
closed sets and the least heights of finite derivations.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from jump_leaf_interior_replay import search
from jump_leaf_numbered_replay import compile_rules, evaluate, oracle
from jump_leaf_slack_replay import alphabet
from jump_width_profiles_replay import typical


def budget(a):
    return max(1, a)*(4*a+2) + a


def cost(p, parent):
    mask, _, kids = p
    return 1 + (mask ^ parent).bit_count() + sum(cost(x, mask) for x in kids)


@cache
def words(mu, room):
    letters = alphabet(mu, room)
    return tuple(w for d in range(1, 2*len(letters))
                 for w in product(letters, repeat=d) if typical(w) == w)


def compare(a, cap, mu, depth, stats):
    @cache
    def generate(mask, d):
        if not d:
            return Counter()
        room = max(0, cap-mask.bit_count())
        heads = Counter((mask, (i,), ()) for i in alphabet(mu, room))
        # Include ineffective edits and unused budget, as in the Lean lists.
        for x in range(a):
            heads.update(generate(mask | (1 << x), d-1))
            heads.update(generate(mask & ~(1 << x), d-1))
        for w in words(mu, room):
            for l, count in generate(mask, d-1).items():
                heads[mask, w, (l,)] += count
            for j in range(d):
                for l, u in generate(mask, j).items():
                    for r, v in generate(mask, d-1-j).items():
                        heads[mask, w, (l, r)] += u*v
        return heads

    @cache
    def direct(parent, d):
        out = set()
        for mask in range(1 << a):
            left = d - 1 - (parent ^ mask).bit_count()
            if left < 0:
                continue
            room = max(0, cap-mask.bit_count())
            out.update((mask, (i,), ()) for i in alphabet(mu, room))
            for l in direct(mask, left):
                rem = left - cost(l, mask)
                for w in words(mu, room):
                    out.add((mask, w, (l,)))
                    out.update((mask, w, (l, r)) for r in direct(mask, rem))
        return out

    b = 2*(mu+1) + 2*a + (2*mu+2)*4**(2*mu+2)*(1+budget(a))
    for d in range(depth+1):
        for mask in range(1 << a):
            found = generate(mask, d)
            assert set(found) == direct(mask, d)
            assert all(cost(p, mask) <= d for p in found)
            assert found.total() <= b**d
            stats['states'] += 1
            stats['entries'] += found.total()
            stats['distinct per call'] += len(found)
    direct.cache_clear()
    generate.cache_clear()


def local(stats):
    # All partial outputs of the scans, including those never used at a root.
    for mu in (0, 1, 2):
        for cap in (1, 2, 3):
            visit = search(lambda region, boundary, mask: mu, Counter())
            for a in range(min(mu, 2)+1):
                s = (1 << a) - 1
                for edges in (frozenset(), frozenset((3, 6)), frozenset((3, 5, 6))):
                    scan = visit((7, (1,), (2,)), edges, cap, s)
                    for row, pred in scan.steps:
                        mask = row.bag & s
                        seen = row.seen & s
                        below = seen & ~mask
                        level = seen.bit_count() + below.bit_count()
                        room = max(1, below.bit_count()) * (2*level+2)
                        assert cost(row.output, mask) <= room
                        assert cost(row.output, 0) <= budget(a)
                        for j in pred:
                            v = scan.steps[j][0]
                            child = v.bag & s
                            live = v.seen & s
                            drop = level - live.bit_count() - (live & ~child).bit_count()
                            assert (mask ^ child).bit_count() <= drop
                            stats['changed edges'] += child != mask
                        stats['rows'] += 1
                        stats['binary groups'] += len(row.output[2]) == 2
    assert stats['binary groups'] and stats['changed edges']


def check(pool, rules, stats):
    table = [(v, list(map(list, alts))) for v, alts in compile_rules(pool, rules)]
    log = {}
    for i in range(len(table)):
        old = evaluate(table, i)
        for v, alts in table:
            enabled = [xs for xs in alts if set(xs) <= set(old)]
            if v not in old and enabled:
                assert log.setdefault(v, (i, enabled[0])) == (i, enabled[0])
                stats['writes'] += 1
                stats['ties'] += len(enabled) > 1
    assert {pool[i] for i in log} == oracle(pool, rules)
    for v, (i, kids) in log.items():
        assert i == 1 + max((log[x][0] for x in kids), default=-1)
        # All earlier alternatives require a missing or too-late prerequisite.
        for xs in table[v][1]:
            if xs == kids:
                break
            assert any(x not in log or log[x][0] >= i for x in xs)
        else:
            raise AssertionError('no such alternative')
    stats['tables'] += 1


def main():
    stats = Counter()
    for args in ((0, 2, 1, 2), (1, 0, 0, 7), (1, 1, 0, 5), (2, 1, 1, 4)):
        compare(*args, stats)
    print('scripts', dict(stats))
    stats.clear()
    local(stats)
    print('local', dict(stats))
    stats.clear()
    pool = (9, 3)
    alts = [k for d in (2, 1, 0) for k in product(pool, repeat=d)]
    choices = [s for j in range(8) for s in combinations(alts, j)]
    for rows in product(choices, repeat=2):
        check((9, 3, 9), dict(zip(pool, rows)), stats)
    for pool in ((1, 7, 3), (1, 7, 1, 3)):
        choices = [()] + [(k,) for d in range(3) for k in product((1, 7, 3, 4), repeat=d)]
        for rows in product(choices, repeat=3):
            check(pool, dict(zip((1, 7, 3), rows)), stats)
    assert stats['ties']
    print('journal', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
