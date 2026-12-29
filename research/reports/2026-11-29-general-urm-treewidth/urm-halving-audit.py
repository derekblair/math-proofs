"""Check the marker halver at every read and quotient push, including stale cells."""
from collections import Counter, deque
from itertools import product


def check(n, suffix, free, spare, stats):
    prefix = (1,)*n+(0,)
    src, spent = deque(prefix+suffix), deque(free)
    dst, holes = deque([0]), deque(spare)
    odd = paid = reads = writes = 0
    pc = "read"
    start = size = len(src)+len(spent)+len(dst)+len(holes)
    budget = 3*(n+1)+2*(n//2)
    while pc != "done":
        if pc == "read":
            bit = src.popleft()
            spent.appendleft(bit)
            reads += 1
            paid += 3
            if not bit:
                pc = "done"
            elif odd:
                pc = "give"
            else:
                odd = 1
        else:
            assert pc == "give" and odd
            dst.appendleft(1)
            if holes:
                holes.popleft()
            writes += 1
            paid += 2
            odd, pc = 0, "read"
        now = len(src)+len(spent)+len(dst)+len(holes)
        assert size <= now == start+max(0, writes-len(spare)) <= start+n//2
        assert paid <= budget
        size = now

    assert (reads, writes, odd, paid) == (n+1, n//2, n%2, budget)
    assert tuple(src) == suffix and tuple(spent) == prefix[::-1]+free
    assert tuple(dst) == (1,)*(n//2)+(0,) and tuple(holes) == spare[n//2:]
    stats.update(cases=1, dirty=bool(free or spare), reads=reads, writes=writes,
                 work=paid, reused=min(writes, len(spare)))


if __name__ == "__main__":
    words = [x for k in range(4) for x in product((0, 1), repeat=k)]
    stats = Counter()
    for args in product(range(17), words, words, words):
        check(*args, stats)
    for k, delta in product((5, 7, 9, 11), (-1, 0, 1)):
        n = (1 << k)+delta
        for spare in ((), (0, 1)*(n//4), (1,)*(n//2+1)):
            check(n, (1, 0, 1), (0,), spare, stats)
    assert stats["cases"] == 17*15**3+36
    print("Halving paths", stats)
