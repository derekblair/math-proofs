"""Check the numerical completion fold, its storage bound and tape extraction.

The Boolean service uses only the target incidence order. A second
elimination test sees the tentative graph on the original vertices.
"""

from collections import Counter
from itertools import combinations, product
from random import Random

from jump_width_completion_replay import accepts, extract, measure
from jump_width_machine_replay import decide, direct, local, question


def size(pairs):
    # A unary natural x costs x+1, a pair one extra, a list one per cons and nil.
    return 1 + sum(x+y+4 for x, y in pairs)


def edges(n, base, saved):
    def present(i, j):
        return i == j or (min(i, j), max(i, j)) in base or any(
            (i == x and j == y) or (i == y and j == x) for x, y in saved)

    return {(i, j) for i in range(n) for j in range(n) if present(i, j)}


def run(n, base, stats):
    low = local(n, base)
    guess = 0
    for _ in range(n if low == 2 else 0):
        initial = base | {(j, i) for i, j in base}
        guess += not decide(guess+2, question(initial, n))
    w = low + guess
    assert w == direct(n, base)

    jobs = [(i, j) for i in range(n) for j in range(n)
            if i < j and (i, j) not in base] if w >= 2 else []
    if w <= 1:
        assert not jobs
        stats['local'] += 1
        return

    vertices = frozenset(range(n))
    original = frozenset(base)
    rejected, saved = [], []
    for i, pair in enumerate(jobs):
        assert size(saved) <= size(jobs[:i]) <= size(jobs)
        proposal = [pair] + saved
        graph = edges(n, base, proposal)
        answer = decide(w, question(graph, n))
        assert answer == accepts(vertices, original | {pair}, w)
        stats['trials'] += 1
        if answer:
            original |= {pair}
            saved = proposal
            stats['inserted'] += 1
        else:
            rejected.append(pair)
            stats['rejected'] += 1
    assert size(saved) <= size(jobs)
    assert base | frozenset(saved) == original
    assert all(not accepts(vertices, original | {p}, w) for p in rejected)
    tape = extract(range(n), base, base | frozenset(saved))
    assert measure(n, base, tape) == w
    stats['tapes'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    totals = Counter()
    for n in range(6):
        for bits in product((False, True), repeat=n*(n-1)//2):
            run(n, frozenset(p for p, b in zip(combinations(range(n), 2), bits) if b), totals)
    assert totals['local'] + totals['tapes'] == 1100
    assert totals['inserted'] and totals['rejected']
    print('all simple graphs through five vertices', dict(totals))

    totals = Counter()
    rng = Random(83196)
    for n in range(6, 9):
        for _ in range(8):
            run(n, frozenset(p for p in combinations(range(n), 2) if rng.getrandbits(1)), totals)
    for a, b in ((3, 3), (3, 4), (4, 4)):
        run(a+b, frozenset(product(range(a), range(a, a+b))), totals)
    assert totals['local'] + totals['tapes'] == 27
    print('seeded inputs and complete bipartite orders', dict(totals))

    totals = Counter()
    for n in range(5):
        jobs = list(combinations(range(n), 2))
        for replies in product((False, True), repeat=len(jobs)):
            saved = []
            for i, answer in enumerate(replies):
                if answer:
                    saved.insert(0, jobs[i])
                assert size(saved) <= size(jobs[:i+1]) <= size(jobs)
                totals['prefixes'] += 1
            totals['patterns'] += 1
    print('arbitrary replies on empty graphs at budget two', dict(totals))
