"""Synchronize a pair of child profiles and emit the third at each guide bag.

The test never completes adhesions and never solves the union graph as a
fallback. Each guide node runs a local closure over its own vertex set.
A suffix of a child profile is the demand for private space at and below
a candidate position. The demands use their sum, leaving the complementary
capacity to the local bag. A third profile describes the result for the
next guide node. Witnesses are checked independently against the graph.
"""

from collections import Counter, defaultdict
from functools import lru_cache, partial
from itertools import combinations, product

from jump_leaf_guide_replay import allows, check, guides, pairs, width
from jump_leaf_segment_replay import tables as leaf_tables
from jump_width_loads_replay import below
from jump_width_profiles_replay import bits, shape, subsets, typical


# A profile groups a path with one mask, including its last fork.
# A witness stores one nonempty block of actual bags for each load.
# A position (bag, hidden) includes the concrete trees hanging there.
def pack(mask, load, children, block=None, branches=()):
    """Shorten just the new prefix. Move middle blocks to the larger end."""
    word = [load]
    blocks = [block]
    if len(children) == 1 and children[0][0] == mask:
        _, tail, children = children[0]
        word.extend(tail)
        if block is not None:
            rest, branches = branches[0]
            blocks.extend(rest)
    original = tuple(word)
    while len(word) > 1:
        if word[0] == word[1]:
            if block is not None:
                blocks[:2] = [blocks[0] + blocks[1]]
            del word[1]
            break
        lo = hi = word[1]
        for j in range(2, len(word)):
            a, b = word[0], word[j]
            if min(a, b) <= lo and hi <= max(a, b):
                if block is not None:
                    if a < b:
                        blocks[1:j+1] = [sum(blocks[1:j+1], ())]
                    else:
                        blocks[:j] = [sum(blocks[:j], ())]
                del word[1:j]
                break
            lo, hi = min(lo, b), max(hi, b)
        else:
            break
    assert typical(original) == tuple(word)
    result = mask, tuple(word), children
    if block is None:
        return result
    assert len(word) == len(blocks)
    return result, (tuple(blocks), branches)


def materialize(witness):
    blocks, children = witness
    out = tuple(materialize(c) for c in children)
    for block in reversed(blocks):
        for bag, hidden in reversed(block):
            out = ((bag,) + out + hidden,)
    return out[0]


def binary(tree):
    """Restore binary forks without changing the family of nonempty bags."""
    bag, *children = tree
    if not children:
        return (bag,)
    first, *rest = (binary(c) for c in children)
    for child in rest:
        first = bag, first, child
    return first if rest else (bag, first, (0,))


def successors(p):
    c, w, children = p
    return ((c, w[1:], children),) if len(w) > 1 else children


def index(table):
    """An incoming position may advance, or repeat if nonterminal."""
    choices = defaultdict(set)
    seen = set()

    def visit(p):
        if p not in seen:
            seen.add(p)
            children = successors(p)
            choices[p[0], children].add(p)
            if children:
                choices[p[0], (p,)].add(p)
                for c in children:
                    visit(c)

    for root in table:
        visit(root)
    return {k: tuple(sorted(v)) for k, v in choices.items()}


def keep_load(mask, load):
    return load


def realize(steps, top, incoming, outgoing, counts, round_load=keep_load):
    """Expand the local derivation, reading child blocks in path order."""
    def build(state, available):
        b, _, ports, profile = state
        children = steps[state]
        along = [[] for _ in children]
        sources = []
        for i, (p, supply) in enumerate(zip(ports, available)):
            active = [j for j, x in enumerate(children) if x[2][i] is not None]
            tails = [None]*len(children)
            if p is None:
                assert not active and supply is None
            else:
                blocks, kids = supply
                source = blocks[0]
                sources.append(source)
                if len(active) == 1 and children[active[0]][2][i] == p:
                    # Subsequent uses copy only the last bag, never its grafts.
                    counts['input repeats'] += 1
                    tails[active[0]] = ((((source[-1][0], ()),),) + blocks[1:], kids)
                else:
                    next_parts = ((blocks[1:], kids),) if len(blocks) > 1 else kids
                    assert len(next_parts) == len(active)
                    for j, part in zip(active, next_parts):
                        tails[j] = part
            for j, item in enumerate(tails):
                along[j].append(item)

        proofs, retained, hidden = [], [], []
        for j, child in enumerate(children):
            proof = build(child, along[j])
            if child[1] & outgoing & ~b:
                proofs.append(proof)
                retained.append(child[3])
            else:
                hidden.append(materialize(proof))
        block = []
        length = max([1] + [len(s) for s in sources])
        for j in range(length):
            bag, extras = b, ()
            for s in sources:
                bag |= s[min(j, len(s)-1)][0]
                if j < len(s):
                    extras += s[j][1]
            if j == length-1:
                extras += tuple(hidden)
            block.append((bag, extras))
        cost = (b & ~outgoing).bit_count() + sum(p[1][0] for p in ports if p)
        bound = round_load(b & outgoing, cost)
        if bound > cost:
            counts['rounded witness steps'] += 1
        p, proof = pack(b & outgoing, bound, tuple(retained), tuple(block), tuple(proofs))
        assert p == profile
        return proof

    return build(top, [tbl[p] for tbl, p in zip(incoming, top[2])])


def dominates(p, q):
    return below(p[1], q[1]) and all(dominates(x, y) for x, y in zip(p[2], q[2]))


def closure(u, edges, cap, outgoing, cuts, tables, counts, round_load=keep_load):
    """Least fixed point, with a derivation for the first visit to each key."""
    indices = tuple(map(index, tables))
    bags = [b for b in subsets(u, 0) if b.bit_count() <= cap]
    waiting = {b: [] for b in bags}
    steps, queue = {}, []
    results = defaultdict(dict)

    def produce(b, children):
        seen = b
        for c in children:
            seen |= c[1]
        opts = []
        for i, s in enumerate(cuts):
            active = tuple(c[2][i] for c in children if c[2][i] is not None)
            options = indices[i].get((b & s, active), ())
            if not active:
                options += (None,)
            if not options:
                return
            opts.append(options)
        retained = tuple(c[3] for c in children if c[1] & outgoing & ~b)
        for ports in product(*opts):
            load = sum(p[1][0] for p in ports if p)
            if b.bit_count() + load > cap:
                continue
            cost = (b & ~outgoing).bit_count() + load
            bound = round_load(b & outgoing, cost)
            assert cost <= bound <= cap - (b & outgoing).bit_count()
            p = pack(b & outgoing, bound, retained)
            state = b, seen, ports, p
            if state in steps:
                continue
            if bound > cost:
                counts['rounded first derivations'] += 1
            steps[state] = children
            queue.append(state)
            if seen == u and all(x in tbl for x, tbl in zip(ports, tables)):
                group = results[shape(p)]
                if any(dominates(q, p) for q in group):
                    continue
                for q in tuple(group):
                    if dominates(p, q):
                        del group[q]
                group[p] = state

    for b in bags:
        produce(b, ())
    # Every nonredundant child has some name absent at its parent.
    # Thus two equal keys cannot be siblings. Process each pair on
    # reaching its second member, in both orders.
    for child in queue:
        b0, seen, ports, _ = child
        for b in bags:
            if seen & ~b == 0 or not allows(edges, b, b0, seen):
                continue
            if any((p is not None) != bool(seen & s & ~b) for p, s in zip(ports, cuts)):
                continue
            produce(b, (child,))
            for other in waiting[b]:
                if not seen & other[1] & ~b:
                    produce(b, (child, other))
                    produce(b, (other, child))
            waiting[b].append(child)
    counts['closures'] += 1
    counts['states'] += len(steps)
    counts['peak states'] = max(counts['peak states'], len(steps))
    return {p: realize(steps, row, tables, outgoing, counts, round_load)
            for group in results.values() for p, row in group.items()}


def validate(p, proof, boundary, cap, counts):
    c, word, children = p
    blocks, branches = proof
    assert len(blocks) == len(word) and len(children) == len(branches)
    assert typical(word) == word and (children or len(word) == 1)
    counts['long words'] += int(len(word) > 1)
    for load, block in zip(word, blocks):
        assert block and c.bit_count()+load <= cap
        counts['joined blocks'] += int(len(block) > 1)
        for bag, hidden in block:
            assert bag & boundary == c and (bag & ~boundary).bit_count() <= load
            for tree in hidden:
                assert not vertices(tree) & boundary & ~c
    for q, w in zip(children, branches):
        validate(q, w, boundary, cap, counts)


def vertices(tree):
    total = tree[0]
    for c in tree[1:]:
        total |= vertices(c)
    return total


def induced(edges, u):
    return frozenset(e for e in edges if not e & ~u)


def solver(stats, round_load=None):
    """Optionally round each output by a deterministic (cap, mask, load) rule."""
    @lru_cache(maxsize=1024)
    def visit(t, edges, cap, outgoing):
        u = t[0]
        cuts = tuple(c[0] & u for c in t[1:])
        tables = tuple(visit(c, induced(edges, vertices(c)), cap, s)
                       for c, s in zip(t[1:], cuts))
        if not all(tables):
            return {}
        rule = keep_load if round_load is None else partial(round_load, cap)
        out = closure(u, induced(edges, u), cap, outgoing, cuts, tables, stats, rule)
        for p, w in out.items():
            validate(p, w, outgoing, cap, stats)
            check(binary(materialize(w)), vertices(t), edges, cap)
            stats['checked profiles'] += 1
        return out

    return visit


def paired(table, right, edges, boundary, cap, stats):
    """Use a separate hidden-branch table to test complementary loads."""
    adj = {x: sum(e ^ x for e in edges if e & x) for x in bits(right)}
    tip, segment = leaf_tables(adj, boundary, cap)

    def dual(p):
        mask, word, kids = p
        complement = tuple(cap-mask.bit_count()-v for v in word)
        if not kids:
            return tip(mask, complement[0])
        left = dual(kids[0])
        rest = dual(kids[1]) if len(kids) == 2 else tip(0, 0)
        return segment(mask, complement, left, rest)

    found = False
    for p in table:
        success = any(seen == right for _, seen in dual(p))
        stats['dual probes'] += 1
        stats['dual hits'] += int(success)
        found |= success
    return found


def possibilities(guide):
    edges = pairs(guide[0])
    for child in guide[1:]:
        edges |= possibilities(child)
    return edges


def completion(guide):
    edges = frozenset()
    for child in guide[1:]:
        edges |= pairs(guide[0] & child[0]) | completion(child)
    return edges


def sweep(guide, visit, stats, caps, dual=False):
    whole = vertices(guide)
    n = whole.bit_count()
    assert whole == (1 << n)-1
    allowed = sorted(possibilities(guide))
    check(guide, whole, allowed, n)
    fill = completion(guide)
    stats['guides'] += 1
    for size in range(len(allowed)+1):
        for choice in combinations(allowed, size):
            edges = frozenset(choice)
            optimum = width(n, edges)
            upper = width(n, edges | fill)
            stats['guide and graph pairs'] += 1
            for cap in caps:
                result = visit(guide, edges, cap, 0)
                expected = optimum < cap
                assert bool(result) == expected, (guide, edges, cap, optimum)
                stats['trials'] += 1
                if result:
                    tree = binary(materialize(next(iter(result.values()))))
                    check(tree, whole, edges, cap)
                    stats['checked trees'] += 1
                    stats['lost by completing adhesions'] += int(upper >= cap)
                if dual:
                    s, left, right = guide
                    x, y = vertices(left), vertices(right)
                    assert s == x & y
                    table = visit(left, induced(edges, x), cap, s)
                    hit = paired(table, y, induced(edges, y), s, cap, stats)
                    assert hit == expected, (guide, edges, cap, optimum)
                    stats['two-side trials'] += 1


def main():
    small = Counter()
    visit = solver(small)
    for n in range(4):
        for guide, _, _ in guides(n, (-1, 0, 0)):
            if max((guide[0] & c[0]).bit_count() for c in guide[1:]) <= 2:
                sweep(guide, visit, small, (1, 2, 3))
    assert small['checked trees'] and small['lost by completing adhesions']
    print('all single forks through three names with intersections at most two',
          dict(sorted(small.items())), flush=True)

    # At the internal left fork all three intersections differ and each
    # contains two of the three local names. Every permitted edge set.
    nested = Counter()
    guide = (5, (7, (11,), (22,)), (37,))
    sweep(guide, solver(nested), nested, (1, 2, 3), dual=True)
    assert all(nested[k] for k in ('input repeats', 'joined blocks', 'long words',
                                   'lost by completing adhesions', 'dual hits'))
    assert nested['dual hits'] < nested['dual probes']
    print('nested fork on six names, all nine optional edges',
          dict(sorted(nested.items())), flush=True)

    # Two three-name ports with one private hub on each side. Completing
    # the intersection in K_{3,2} loses the positive width-two trial.
    large = Counter()
    guide = (7, (15,), (23,))
    visit = solver(large)
    for hubs in [(3, 3), (7, 3), (7, 7)]:
        edges = frozenset(x | h for h, leaves in zip((8, 16), hubs) for x in bits(leaves))
        for cap in (2, 3, 4):
            expected = width(5, edges) < cap
            result = visit(guide, edges, cap, 0)
            assert bool(result) == expected
            if result:
                check(binary(materialize(next(iter(result.values())))), 31, edges, cap)
                large['checked trees'] += 1
            large['trials'] += 1
    print('three-name intersections', dict(sorted(large.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
