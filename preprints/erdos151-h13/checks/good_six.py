"""Count double graphs passing the good-six test at (132, 2, 24, 40).

Only the eight labels are reduced up to permutations of the six marks.
Within each representative all edge sets are counted, including those
related by a symmetry of the labels. No private graph is presumed to exist.
"""
from collections import Counter
from itertools import combinations, permutations

MARKS = range(6)


def families():
    seen = set()
    for labels in combinations(combinations(MARKS, 2), 8):
        if labels in seen:
            continue
        freq = [sum(a in pair for pair in labels) for a in MARKS]
        if min(freq) < 2 or max(freq) > 4:
            continue
        orbit = {tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in labels))
                 for p in permutations(MARKS)}
        assert labels == min(orbit) and seen.isdisjoint(orbit)
        seen.update(orbit)
        missed = {j for i in MARKS if freq[i] == 4 for j in MARKS
                  if j != i and tuple(sorted((i, j))) not in labels}
        good = [i for i in MARKS if freq[i] == 2 and i not in missed]
        assert sum(freq) == 16 and len(good) >= 2
        yield labels, good, len(orbit)
    assert len(seen) == 2625


def graphs(labels, good):
    edges = [(i, j) for i, j in combinations(range(8), 2)
             if set(labels[i]).isdisjoint(labels[j])]
    adj = [set() for _ in labels]
    before, after = Counter(), Counter()

    def visit(k, size):
        if k == len(edges):
            before[size] += 1
            if all(sum(len(adj[i]) for i, pair in enumerate(labels) if a in pair) >= 2
                   for a in good):
                after[size] += 1
            return
        i, j = edges[k]
        visit(k+1, size)
        if adj[i].isdisjoint(adj[j]):
            adj[i].add(j)
            adj[j].add(i)
            visit(k+1, size+1)
            adj[i].remove(j)
            adj[j].remove(i)

    visit(0, 0)
    assert max(before) <= 12 and min(after) >= 2
    return before, after


def main():
    # Each restored pair requires 11 contacts. Sum five and compare
    # with the cost of two partners and the three other private groups.
    assert 9*38-159-132-40 == 11
    assert (2*8+3*3) - (2*4*8+2*7-5*11) == 2
    reps, kept = 0, 0
    all_graphs, passing = Counter(), Counter()
    for k, (labels, good, weight) in enumerate(families(), 1):
        before, after = graphs(labels, good)
        reps += sum(before.values())
        kept += sum(after.values())
        for size in before:
            all_graphs[size] += weight*before[size]
            passing[size] += weight*after[size]
    assert (k, reps, kept) == (10, 75636, 66437)
    assert (sum(all_graphs.values()), sum(passing.values())) == (19271400, 16939635)
    failed = all_graphs-passing
    assert [failed[i] for i in range(13)] == [
        2625, 34740, 202320, 560040, 764640, 539640, 197520, 30240, 0, 0, 0, 0, 0]
    assert sum(failed[i] for i in range(2, 13)) == 2294400
    print('10 label representatives, graphs before and after', reps, kept)
    print('2625 labelled families, graphs before and after', sum(all_graphs.values()),
          sum(passing.values()))
    print('edges, labelled before, passed, failed')
    for size in range(13):
        print(size, all_graphs[size], passing[size], failed[size])
    print('failed with 2 to 12 edges', sum(failed[i] for i in range(2, 13)))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
