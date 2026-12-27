"""Find a short list of independent sets rejecting all unwanted row tuples.

The list is a hint. Lean checks membership in the original enumeration and
covers every tuple surviving the shorter list, including any false positives.
"""
from collections import defaultdict
from itertools import combinations

from floor_extensions import independent_sets


def pair_leaves(sets, k, d, t):
    """Use the same mask order within each size, allowing equal masks."""
    options = [(i, a) for i, group in enumerate(sets) for a in sorted(group)]
    hits = {a: sum(1 << i for i, x in enumerate(sets[k]) if not a & x)
            for _, a in options}

    def visit(pool, slots, budget):
        if not slots:
            assert not budget
            yield ()
            return
        for i, (size, a) in enumerate(pool):
            if slots * size > budget:
                break
            if budget > size + (slots-1)*k:
                continue
            tail = [(s, b) for s, b in pool[i:] if not hits[a] & hits[b]]
            for rest in visit(tail, slots-1, budget-size):
                yield (a,) + rest

    yield from visit(options, d, t)


def cover(sets, k, d, rejected):
    # A k-set is already tested on every pair. A smaller set of size i
    # can reject a tuple only if some k+2-i rows all miss it.
    masks = [a for size in range(max(0, k+2-d), k) for a in sorted(sets[size])]
    groups = defaultdict(int)
    for j, a in enumerate(masks):
        groups[a.bit_count()] |= 1 << j
    hits = [0] * len(masks)
    misses = {}
    for i, xs in enumerate(rejected):
        for x in xs:
            if x not in misses:
                misses[x] = sum(1 << j for j, a in enumerate(masks) if not a & x)
        bad = 0
        for size, bits in groups.items():
            for subset in combinations(xs, k+2-size):
                common = bits
                for x in subset:
                    common &= misses[x]
                bad |= common
        assert bad
        while bad:
            bit = bad & -bad
            hits[bit.bit_length()-1] |= 1 << i
            bad ^= bit
    # Greedy set cover, with deterministic ties in (size, mask) order.
    uncovered = (1 << len(rejected))-1
    chosen = []
    while uncovered:
        j = max(range(len(hits)), key=lambda i: (hits[i] & uncovered).bit_count())
        assert hits[j] & uncovered
        chosen.append((masks[j], masks[j].bit_count()))
        uncovered &= ~hits[j]
    return chosen


def witnesses(g, k, d, t, accepted):
    sets = independent_sets(g, k)
    leaves = set(pair_leaves(sets, k, d, t))
    assert set(accepted) <= leaves
    return cover(sets, k, d, leaves.difference(accepted))


def chunks(g, k, d, t, accepted):
    """Never split a first mask. Zero at the right means no upper bound."""
    assert d > 0
    sets = independent_sets(g, k)
    groups = defaultdict(list)
    for xs in pair_leaves(sets, k, d, t):
        groups[xs[0]].append(xs)
    lo, kept, rejected = 0, [], []
    for mask, leaves in sorted(groups.items()):
        good = [xs for xs in leaves if xs in accepted]
        bad = [xs for xs in leaves if xs not in accepted]
        if (kept or rejected) and (len(kept)+len(good) > 96 or len(rejected)+len(bad) > 2048):
            yield lo, mask, sorted(kept), cover(sets, k, d, rejected)
            lo, kept, rejected = mask, [], []
        kept.extend(good)
        rejected.extend(bad)
    yield lo, 0, sorted(kept), cover(sets, k, d, rejected)


def workloads(sets, k, d, t, *, upper=False, grow=False):
    """Count the pool entries tested by follows, grouped by first mask.

    Model full filters even for paths with no leaves. Bit i in tail[j]
    admits row i after row j, including equality if the signatures permit.
    These counts guide partitioning only. The proofs accept any boundaries.
    """
    masks = [a for group in sets for a in group]
    if grow:
        # Maximal rows coincide with the k-sets on the eleven inputs.
        assert all(any(x & a == a for x in sets[k]) for a in masks)
        masks = sets[k]
    masks = sorted(masks, key=lambda x: (0 if grow else x.bit_count(), x))
    sizes = [0 if grow else x.bit_count() for x in masks]
    hits = [sum(1 << i for i, x in enumerate(sets[k]) if not x & a) for a in masks]
    tails = [sum(1 << j for j in range(i, len(masks)) if not h & hits[j])
             for i, h in enumerate(hits)]

    def visit(pool, left, budget):
        if not left:
            return 0
        width = pool.bit_count()
        count = 0
        while pool:
            bit = pool & -pool
            i = bit.bit_length()-1
            size = sizes[i]
            if left*size > budget:
                break
            if upper or budget <= size+(left-1)*k:
                count += width + visit(pool & tails[i], left-1, budget-size)
            pool ^= bit
        return count

    return {a: len(masks)+visit(tails[i], d-1, t-sizes[i])
            for i, a in enumerate(masks)
            if d*sizes[i] <= t and (upper or t <= sizes[i]+(d-1)*k)}


def intervals(work, limit, records=()):
    """Keep a first mask intact, bounding both search and numbering work."""
    counts = defaultdict(int)
    for xs in records:
        counts[xs[0]] += 1
    assert counts.keys() <= work.keys()
    lo = cost = kept = 0
    for mask, weight in sorted(work.items()):
        if cost and (cost+weight > limit or kept+counts[mask] > 24):
            yield lo, mask
            lo, cost, kept = mask, 0, 0
        cost += weight
        kept += counts[mask]
    yield lo, 0


def join_parts(names):
    if len(names) == 1:
        return names[0]
    i = len(names)//2
    return f'(Between.join {join_parts(names[:i])}\n    {join_parts(names[i:])})'


def numbering_steps(name, n, family, tag, total, width):
    """Check consecutive suffixes backwards. The last decision checks the entire tail."""
    assert width > 0
    last = max(0, total-1)//width*width
    for i in range(last, -1, -width):
        suffix = f'(orders{tag}.drop {i})' if i else f'orders{tag}'
        yield f'private theorem valid{tag}_{i} : recordsValid {name} {n} {family} {suffix} = true :='
        if i == last:
            yield '  by decide +kernel'
        else:
            yield f'  recordsValid_step orders{tag} {i} {width} (by decide +kernel) valid{tag}_{i+width}'
        yield ''


def split_search(g, name, k, d, t, tag, *, records=None, n=None, family='catalogue',
                 limit=200_000, batch=None):
    """Emit separate kernel decisions for the search and the numberings."""
    assert d > 0
    accepted = () if records is None else records
    tests = witnesses(g, k, d, t, accepted)
    work = workloads(independent_sets(g, k), k, d, t)
    lines = [f'def tests{tag} : List (ℕ × ℕ) := {tests}', '',
             f'private theorem sub{tag} : validTests {name} tests{tag} = true := by decide +kernel', '']
    if records is not None:
        entries = [records[x] for x in sorted(records)]
        lines.extend([f'def orders{tag} : List Record :=', '  ['+',\n   '.join(entries)+']', ''])
        if batch:
            lines.extend(numbering_steps(name, n, family, tag, len(entries), batch))
    parts = []
    for i, (lo, hi) in enumerate(intervals(work, limit, accepted)):
        label = f'{tag}_{i}'
        part = f'slice{label}'
        parts.append(part)
        if records is None:
            lines.extend([f'private theorem {part} : Between (completions {name} {k} {d} {t}) (fun _ => False) {lo} {hi} :=',
                          f'  empty_chunk (d := {d-1}) sub{tag} (by decide +kernel)', ''])
        else:
            check = (f'record_chunk_of_valid sub{tag} tuples{label} valid{tag}_0' if batch else
                     f'record_chunk sub{tag} tuples{label} (by decide +kernel)')
            lines.extend([f'private theorem tuples{label} : chunk {name} {k} {d-1} {t} {lo} {hi} tests{tag} =',
                          f'    (recordsBetween orders{tag} {lo} {hi}).map Prod.fst := by decide +kernel', '',
                          f'private theorem {part} : Between (completions {name} {k} {d} {t})',
                          f'    (Recorded {name} {n} {family} orders{tag}) {lo} {hi} :=',
                          f'  {check}', ''])
    finish = 'Between.empty' if records is None else 'coversCuts_of_between'
    return lines, f'  {finish}\n    {join_parts(parts)}'
