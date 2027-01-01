"""Keep the first successful guide tree and read both optima from it.

Use the component directory for the trials, a separate subset table for
the tape, and the tagged cover-arc table on that tape for the list.
Only afterwards compare with elimination and every linear extension.
"""

from collections import Counter
from random import Random

from jump_guide_build_replay import check as build
from jump_joint_replay import extensions, on_tape
from jump_leaf_adaptive_replay import forks, improved, propose, valid
from jump_leaf_adhesion_replay import glue, graph, induced, local, setup
from jump_leaf_guide_replay import check, width
from jump_profiles_replay import covers, orders, rename
from jump_width_completion_replay import measure
from jump_width_holes_replay import adjacency
from jump_width_inherit_replay import tape
from jump_width_profiles_replay import subsets


def convert(g):
    return (g[1], *(convert(child) for child in g[2:]))


def bags(g):
    yield g[0]
    for child in g[1:]:
        yield from bags(child)


def first(n, guide, edges, stats):
    full = (1 << n)-1
    nodes, fill = setup(guide)
    completed = edges | fill
    check(guide, full, edges, n+1)
    for k in range(n+1):
        tree = glue(guide, completed, k+1)
        if tree is not None:
            stats['local success'] += 1
            return k, tree
        current = improved(n, edges, k)
        adj = graph(full, current)
        for u, _ in nodes:
            need = induced(u, completed)
            if (valid(adj, current, need, propose(adj, current, u, need))
                    and local(u, need, 0, k+1) is None):
                stats['local rejection'] += 1
                break
        else:
            tree = local(full, edges, 0, k+1)
            if tree is not None:
                stats['fallback success'] += 1
                return k, tree
            stats['fallback rejection'] += 1
    raise AssertionError('missing success')


def reuse(n, guide, edges, w, stats):
    """Hold each chosen map fixed when checking all earlier trials."""
    full = (1 << n)-1
    nodes, fill = setup(guide)
    current = improved(n, edges, w)
    adj = graph(full, current)
    maps = []
    for u, _ in nodes:
        need = induced(u, edges | fill)
        assignment = propose(adj, current, u, need)
        if not valid(adj, current, need, assignment):
            return
        maps.append((need, assignment))
    stats['certified searches'] += 1
    for k in range(w):
        more = improved(n, edges, k)
        assert current <= more
        adj = graph(full, more)
        assert all(valid(adj, more, need, f) for need, f in maps)
        assert glue(guide, edges | fill, k+1) is None
        stats['earlier budgets with fixed maps'] += 1


def main():
    stats = Counter()
    rng = Random(19610217)
    for n in range(7):
        full = (1 << n)-1
        for i, rel in enumerate(orders(n)):
            perm = list(range(n))
            rng.shuffle(perm)
            order = rename(rel, perm)
            arcs = covers(n, order)
            edges = frozenset((1 << x) | (1 << y) for x, y in arcs)
            adj = adjacency(n, arcs)
            if i % 3 == 0:
                result = build(adj, int(n >= 6), 2, Counter())
                stats['guide failed' if result is None else 'guide found'] += 1
                guide = (full,) if result is None else convert(result)
            elif i % 3 == 1 and n:
                # An extra adhesion can create a spurious width obstruction.
                guide = (full, (full ^ 1,), (0,))
            else:
                # Isolate the first vertex with its actual contacts.
                guide = (full & ~1, (adj.get(1, 0) | (full & 1),), (0,))

            w, tree = first(n, guide, edges, stats)
            check(tree, full, edges, w+1)
            assert forks(tree) <= n + 2*forks(guide)
            rows = set(bags(tree))
            directory = {0} | {x for b in rows for x in subsets(b, 0)}
            assert len(directory) <= (2*forks(tree)+1)*2**(w+1)+1
            out = tape(adj, rows)
            assert out is not None and len(out) == 2*n+1
            assert w == width(n, edges) == measure(n, arcs, out)
            jumps, word = on_tape(n, order, arcs, out)
            literal = list(extensions(n, order))
            best, neg_tag = min((cost, -tag) for cost, tag, _ in literal)
            assert jumps == best and (jumps, -neg_tag, word) in literal
            reuse(n, guide, edges, w, stats)
            stats['orders'] += 1
    assert all(stats[key] for key in ['local success', 'local rejection', 'fallback success',
                                      'fallback rejection', 'guide failed', 'guide found',
                                      'earlier budgets with fixed maps'])
    print('through six names, both optima and tie tag', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
