"""Exact synthetic admission control; no crypto, I/O, or external effects."""
from dataclasses import dataclass
from itertools import product
from functools import cached_property


@dataclass(frozen=True)
class Node:
    kind: str
    left: "Node | None" = None
    right: "Node | None" = None

    @cached_property
    def size(self):
        if self.kind == "leaf":
            return 1
        return self.left.size + self.right.size

    @cached_property
    def states(self):
        if self.kind == "leaf":
            return 2
        a, b = self.left.states, self.right.states
        return a * b if self.kind == "parallel" else a + b - 1

    def request(self, rank, i):
        """Return (accepted, newRank). Caller must commit atomically."""
        if not 0 <= rank < self.states or not 0 <= i < self.size:
            raise ValueError((rank, i))
        if self.kind == "leaf":
            return (not bool(rank), 1)
        a = self.left.states
        if self.kind == "parallel":
            rb, ra = divmod(rank, a)
            if i < self.left.size:
                accepted, ra = self.left.request(ra, i)
            else:
                accepted, rb = self.right.request(rb, i - self.left.size)
            return accepted, ra + a * rb
        if i < self.left.size:
            if rank >= a - 1:
                return False, rank
            return self.left.request(rank, i)
        if rank < a - 1:
            return False, rank
        accepted, rb = self.right.request(rank - a + 1, i - self.left.size)
        return accepted, a - 1 + rb

    def prerequisite(self, i):
        if self.kind == "leaf":
            return 0
        k = self.left.size
        if i < k:
            return self.left.prerequisite(i)
        cross = (1 << k) - 1 if self.kind == "series" else 0
        return cross | (self.right.prerequisite(i - k) << k)


leaf = Node("leaf")


def all_trees(n):
    if n == 1:
        yield leaf
        return
    for k in range(1, n):
        for a, b in product(all_trees(k), all_trees(n - k)):
            for mode in ("parallel", "series"):
                yield Node(mode, a, b)


def control(t):
    prereq = [t.prerequisite(i) for i in range(t.size)]
    reached = {0: 0}
    todo = [0]
    for rank in todo:
        done = reached[rank]
        for i, needs in enumerate(prereq):
            bit = 1 << i
            accepts = not (done & bit) and done & needs == needs
            ok, nxt = t.request(rank, i)
            assert ok == accepts
            expected = done | bit if accepts else done
            assert expected == reached.setdefault(nxt, expected)
            if nxt not in todo:
                todo.append(nxt)
    count = sum(all(not (mask >> i & 1) or mask & needs == needs
                    for i, needs in enumerate(prereq))
                for mask in range(1 << t.size))
    assert count == len(set(reached.values())) == len(reached) == t.states
    return len(reached)*t.size


if __name__ == "__main__":
    for n in range(1, 8):
        count = tests = 0
        for t in all_trees(n):
            tests += control(t)
            count += 1
        print(f"{n} operations: {count} expression trees; {tests} state/request checks", flush=True)
