"""Check supplied unary bit-access tapes against direct array updates.

The command stream is an input. Nothing in this comparison synthesizes it
from the solver or from a gate count.
"""
from collections import Counter, deque
from itertools import chain, product
from random import Random


def execute(xs, code):
    memory, source = deque(xs), deque(code)
    saved, answers = [], []
    work = 2*len(xs)+2*len(code)
    while source:
        work += 4
        if source.popleft():
            saved.append(memory.popleft())
            work += 4
            continue
        write, value = source.popleft(), source.popleft()
        old = memory.popleft()
        answers.append(old)
        memory.appendleft(old ^ (write & (value ^ old)))
        work += 13
        while saved:
            memory.appendleft(saved.pop())
            work += 5
        work += 1
    work += 1
    assert not saved
    chronological = deque()
    while answers:
        chronological.appendleft(answers.pop())
        work += 5
    work += 1+2*(len(memory)+len(chronological))
    return list(memory), list(chronological), work


def check(xs, ops, stats):
    code = list(chain.from_iterable([1]*i+[0, w, b] for i, w, b in ops))
    cost = sum(i for i, _, _ in ops)
    m, n = len(xs), len(ops)
    assert len(code) == cost+3*n
    bits, output = list(xs), []
    for i, w, b in ops:
        output.append(bits[i])
        if w:
            bits[i] = b
    memory, answers, work = execute(xs, code)
    assert memory == bits and answers == output
    assert work == 15*cost+31*n+4*m+2 <= 52*max(1, m, n)**2
    stats.update(cases=1, empty=not ops, accesses=n, distance=cost, work=work,
                 writes=sum(w for _, w, _ in ops), changed=memory != list(xs))


if __name__ == "__main__":
    small, large = Counter(), Counter()
    for m in range(5):
        commands = list(product(range(m), (0, 1), (0, 1)))
        for xs in product((0, 1), repeat=m):
            for length in range(4):
                for ops in product(commands, repeat=length):
                    check(xs, ops, small)
    print("Exhaustive memory traces", small)
    rng = Random(581970)
    for m in (1, 2, 5, 13, 64, 127):
        for _ in range(100):
            last = rng.randrange(m)
            ops = [(rng.choice((0, m-1, last, rng.randrange(m))),
                    rng.randrange(2), rng.randrange(2)) for _ in range(64)]
            check(rng.choices((0, 1), k=m), ops, large)
    print("Long memory traces", large)
