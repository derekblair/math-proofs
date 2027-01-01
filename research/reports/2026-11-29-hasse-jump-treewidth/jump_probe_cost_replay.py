"""Check bounded search against the recursive separator test.

Reuse only the cut routine and the reference test from the schedule replay.
The stack has no recursion fuel. Check its potential, list encodings, idle
suffix and early exits separately from the recursive reference.
"""

from itertools import combinations, product

from jump_schedule_search_replay import attempt, instances, split


def list_size(sizes):
    return 1 + sum(1 + size for size in sizes)


def pair_size(job):
    return 1 + sum(list_size(x + 1 for x in vertices) for vertices in job)


def probe(n, edges, t):
    k = t + 1
    names = list(range(n))
    stack = [(names, [])]
    status = True
    active = peak = forks = 0
    record_bound = 2 * (n * n + n + 1) + 1
    space = (2*n + 2) * (record_bound + 1) + 1 + 3

    def potential():
        return sum(2*len(set(d) - set(b)) + 1 for d, b in stack)

    for i in range(2*n + 2):
        assert len(stack) <= i + 1
        size = 1 + (1 + int(status)) + list_size(map(pair_size, stack))
        assert size <= space
        peak = max(peak, size)
        if not stack:
            continue
        before = potential()
        assert 0 < before <= 2*n + 1 - i
        d, a = stack.pop()
        active += 1
        assert d == sorted(set(d)) and set(d) <= set(names)
        assert set(a) <= set(d)
        b = [x for x in names if x in a][:4*k]
        assert b == a
        if len(d) > 5*k + 1:
            marks = set(b + [x for x in d if x not in b][:4*k + 1 - len(b)])
            assert len(marks) == 4*k + 1
            result = split(edges, set(d), marks, k)
            if result is None:
                # The default from forkSplit cannot pass the balance test.
                assert 4 * len(marks & set(d)) > 3 * len(marks)
                stack.clear()
                status = False
            else:
                sep, left, right = result
                assert sep <= set(d) and len(sep) <= k
                assert left <= set(d) - sep and right == set(d) - sep - left
                assert 4 * max(len(left & marks), len(right & marks)) <= 3 * len(marks)
                assert not any((x, y) in edges for x in left for y in right)
                forks += 1
                for region in (right | sep, left | sep):
                    stack.append((sorted(region), sorted(region & (marks | sep))))
        assert potential() < before
    assert not stack and active <= 2*n + 1
    return status, active, forks, peak


def search(mask):
    # Test the accumulator at every clock tick, including after success.
    t = 0
    expected = next((i for i, bit in enumerate(mask) if bit), len(mask))
    for _ in mask:
        assert t <= expected
        if not mask[t]:
            t += 1
    assert t == expected
    return t


def extra_graphs():
    for n in (13, 21, 41):
        yield n, [(i, i+1) for i in range(n-1)], 1
        yield n, [(0, i) for i in range(1, n)], 1
    # Height-two orders. Include failure in a dense component with earlier
    # isolated vertices, and successive rejections at t=0 and t=1.
    for offset, a, b in ((0, 3, 4), (4, 3, 4), (0, 6, 6)):
        yield offset+a+b, [(offset+i, offset+a+j) for i in range(a) for j in range(b)], a


def main():
    # Put the complete bipartite component on the left and the two
    # isolated vertices on the right. A failed left child must discard
    # the unvisited right leaf. Compare both the answer and the step count.
    dense = {(i, j) for i in range(3) for j in range(5, 9)}
    edges = dense | {(j, i) for i, j in dense}
    assert split(edges, set(range(9)), set(range(5)), 1) == (
        set(), {0, 1, 2, 5, 6, 7, 8}, {3, 4})
    assert attempt(9, edges, 0) == (False, 1)
    assert probe(9, edges, 0)[:3] == (False, 2, 1)
    print("Left child rejected in two steps including the root, right leaf discarded")
    masks = 0
    for length in range(13):
        for mask in product((False, True), repeat=length):
            search(mask)
            masks += 1
    graphs = probes = failures = nested = active = peak = repeated = 0
    for n, pairs, width in [*instances(), *extra_graphs()]:
        edges = {(x, y) for u, v in pairs for x, y in ((u, v), (v, u))}
        answers = []
        for t in range(n+1):
            ok, steps, forks, size = probe(n, edges, t)
            reference, count = attempt(n, edges, t)
            assert ok == reference and steps == count + int(not ok)
            answers.append(ok)
            probes += 1
            peak = max(peak, size)
            active = max(active, steps)
            if ok:
                assert steps == 2*forks + 1 and t <= width
                break
            failures += 1
            nested += int(forks > 0)
        else:
            raise AssertionError("no passing guess")
        repeated += int(t >= 2)
        assert search((answers + [False]*n)[:n]) == t
        assert 3**(4*(t+1)+1) <= (5*width+11)**(10*width+18)
        graphs += 1
    assert nested and repeated
    print(f"{masks} masks, {graphs} graphs, {probes} probes, {failures} failures "
          f"({nested} below root), graphs with successive failures {repeated}, "
          f"max {active} active steps, peak code size {peak}")


if __name__ == "__main__":
    main()
