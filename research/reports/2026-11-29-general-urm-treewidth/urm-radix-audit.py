"""Compare masked fixed-width arithmetic with recounted signs to exact tables.

Both paths use the numbered scan and canonical keys. The modular path
counts distinct ranks on those keys, while the exact path uses surviving
sets on the old scale. The root and index checks enumerate matchings.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path

from urm_nice import normalize

spec = spec_from_file_location("fiber", Path(__file__).with_name("urm-fiber-audit.py"))
fiber = module_from_spec(spec)
spec.loader.exec_module(fiber)
slots = fiber.slots


def live_count(row):
    bag, records = row
    live = {rank for rank, _ in bag if rank >= 0}
    live.update(rank for _, _, rank, _ in records)
    return len(live)


def recount_choices(i, program, maps, keys, weights, required, banned, scratch, stats):
    """Keep the trial order. Only the selected-edge factor depends on degree."""
    def coefficient(kind, source, out, degree, emitted):
        loss = source - live_count(out)
        assert loss >= 0
        value = (-1)**(loss + degree)
        assert value == emitted
        stats["recount_" + kind] += 1
        stats["recount_selected"] += degree
        stats["negative_projection"] += loss % 2
        return value

    if len(keys) == 2:
        for code, out, sign in slots.combine_codes(*keys, scratch):
            yield out, 0, 0, coefficient("join", len(set(code)), out, 0, sign)
        return
    choices = slots.choices(i, program, maps, keys, weights, required, banned, scratch)
    node = program[i]
    child, = node.children
    if not node.edge and len(node.bag) > len(program[child].bag):
        yield from choices
        return
    source = live_count(keys[0])
    kind = "edge" if node.edge else "drop"
    for out, weight, degree, sign in choices:
        yield out, weight, degree, coefficient(kind, source, out, degree, sign)


def tables(program, maps, width, weights, required, banned, stats):
    """One residue per key. Truncate after each addition or multiplication."""
    bits = len(weights) + 1
    mask = (1 << (bits * bits)) - 1
    scratch, pending = Counter(), {}

    def word(x):
        stats["wrapped"] += not 0 <= x <= mask
        return x & mask

    for i, node in enumerate(program):
        children = [pending.pop(j) for j in node.children]
        table = {}
        if not children:
            table[((slots.OFF,) * width, ())] = 0, 1
        else:
            for keys in product(*children):
                vals = [c[k] for c, k in zip(children, keys)]
                for out, w, deg, sign in recount_choices(
                        i, program, maps, keys, weights, required, banned, scratch, stats):
                    x = word(sign << (bits * deg))
                    for weight, residue in reversed(vals):
                        w += weight
                        x = word(x * residue)
                    stats["raw"] += 1
                    if out not in table or w > table[out][0]:
                        table[out] = w, x
                    elif w == table[out][0]:
                        table[out] = w, word(table[out][1] + x)
                        stats["ties"] += 1
                        stats["zero_ties"] += table[out][1] == 0
        pending[i] = table
        yield table


def check(n, edges, bags, stats):
    program = normalize(n, edges, bags, [None] + [0]*(len(bags)-1))
    width = max(1, max(len(x.bag) for x in program))
    maps = fiber.schedule(program, width)
    m = len(edges)
    base = 1 << (m+1)
    modulus = base ** (m+1)
    zero = dict.fromkeys(edges, 0)
    signed = {e: [2**111, -2**111, 0, 7, -9][i % 5] for i, e in enumerate(edges)}
    ok = [s for s in slots.core.matchings(edges) if slots.core.unique_matching(edges, s)]

    def solve(weights, req, ban, compare=False):
        stream = tables(program, maps, width, weights, req, ban, stats)
        if compare:
            reference = slots.evaluate(program, maps, width, weights, req, ban, Counter())
            for tab, exact in zip(stream, reference, strict=True):
                want = {k: (w, sum(c * base**i for i, c in p.items()) % modulus)
                        for k, (w, p) in exact.items()}
                assert tab == want
                stats["tables"] += 1
                stats["rows"] += len(tab)
                stats["zero_rows"] += sum(x == 0 for _, x in tab.values())
        else:
            for tab in stream:
                pass
        stats["roots"] += 1
        if not tab:
            stats["none"] += 1
            return None
        (score, value), = tab.values()
        fields = tuple((value >> (i * (m+1))) & (base-1) for i in range(m+1))
        assert 0 < sum(fields) < base
        return score, fields

    for weights, req, ban in [(zero, set(), set()), (signed, set(), set()),
                              (signed, set(edges[:1]), set(edges[1:2])),
                              (zero, set(edges[:1]), set(edges[:1]))]:
        got = solve(weights, req, ban, True)
        feasible = {s: sum(weights[e] for e in s) for s in ok if req <= s and not s & ban}
        if not feasible:
            assert got is None
            continue
        best = max(feasible.values())
        opt = [s for s in feasible if feasible[s] == best]
        sizes = Counter(map(len, opt))
        assert got == (best, tuple(sizes[i] for i in range(m+1)))
        stats["histograms"] += 1
        for size in [None, *sizes]:
            ordered = sorted((s for s in opt if size is None or len(s) == size),
                             key=lambda s: tuple(e in s for e in edges))
            for index, target in enumerate(ordered):
                yes, no = req.copy(), ban.copy()
                offset, inverse = index, 0
                for e in edges + edges[:1]:
                    ans = solve(weights, yes, no | {e})
                    block = 0
                    if ans:
                        assert ans[0] <= best
                        stats["lower"] += ans[0] < best
                        if ans[0] == best:
                            block = sum(ans[1]) if size is None else ans[1][size]
                    assert (offset >= block) == (e in target)
                    if offset < block:
                        no.add(e)
                    else:
                        yes.add(e)
                        offset -= block
                        inverse += block
                assert offset == 0 and yes == target and inverse == index
                stats["indices"] += 1
    stats["inputs"] += 1


def main():
    stats = Counter()
    for bags in [[range(4)], [(0, 1), (0, 1, 2), (0, 1, 3)],
                 [(0,), (0, 1, 2), (0, 3, 4)]]:
        pairs = sorted(set().union(*(set(combinations(bag, 2)) for bag in bags)))
        for mask in range(1 << len(pairs)):
            check(max(max(b) for b in bags)+1, [e for i, e in enumerate(pairs) if mask >> i & 1],
                  bags, stats)
    check(0, [], [()], stats)
    check(8, [(2*i, 2*i+1) for i in range(4)],
          [(), (0, 1), (2, 3), (4, 5), (6, 7)], stats)
    check(6, [(0, 2), (2, 3), (1, 3), (0, 4), (4, 5), (1, 5)],
          [(0, 1), (0, 1, 2, 3), (0, 1, 4, 5)], stats)
    assert all(stats[k] for k in ("zero_rows", "wrapped", "zero_ties", "lower", "indices"))
    assert all(stats[k] for k in ("recount_edge", "recount_drop", "recount_join",
                                 "recount_selected", "negative_projection"))
    print(stats)


if __name__ == "__main__":
    main()
