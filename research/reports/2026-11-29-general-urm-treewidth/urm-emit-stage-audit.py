"""Route four masks from two payloads and retain every spent tape."""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path

spec = spec_from_file_location("emit", Path(__file__).with_name("urm-emit-audit.py"))
emit = module_from_spec(spec)
spec.loader.exec_module(emit)


def stage(timer, bits):
    b = len(timer)
    source = list(reversed(bits))
    saved, parked, outputs = [], [], []
    size = b + len(source)
    work = 0
    for ceiling in (5, 9):
        held, new_timer, ordered = [], [], []
        while timer:
            timer.pop()
            new_timer.append(1)
            if source:
                saved.append(source.pop())
                held.append(saved[-1])
                size += 3
                work += 12
            else:
                held.append(0)
                size += 2
                work += 8
            assert size <= len(bits)+ceiling*b
        work += 1
        while held:
            ordered.append(held.pop())
            size += 1
            work += 5
            assert size <= len(bits)+ceiling*b
        work += 1
        parked.extend((b, b))
        outputs.append(ordered)
        timer = new_timer
    parked.extend((len(saved), len(bits)))
    while saved:
        source.append(saved.pop())
        work += 5
        assert size <= len(bits)+11*b
    work += 1
    assert tuple(reversed(source)) == bits and timer == [1]*b
    assert sum(parked)+3*b == size and sum(parked) <= len(bits)+8*b
    assert work <= 44*b+5
    return timer, outputs, sum(parked), work


def check(b, left, right, stats):
    clock, (a, u), kept, p = stage([1]*b, left)
    clock, (c, v), held, q = stage(clock, right)
    assert len(clock) == b
    counts = Counter()
    ok, _ = emit.replay(a, c, u, v, counts)
    x, y = left+(0,)*(2*b), right+(0,)*(2*b)
    assert ok == (x[:b] == y[:b] and not any(i and j for i, j in zip(x[b:2*b], y[b:2*b])))
    assert kept+held+17*b <= len(left)+len(right)+33*b
    fee = p+q+counts["work"]
    assert fee <= 168*b+12 <= 34*(5*b+3)
    stats.update(inputs=1, accepted=ok, stage=p+q, total=fee, restored=2)
    if min(len(left), len(right)) >= 2*b:
        assert fee == 168*b+12
        stats["complete"] += 1


if __name__ == "__main__":
    stats = Counter()
    for b in range(4):
        for bits in product((0, 1), repeat=4*b):
            check(b, bits[:2*b]+(1, 0), bits[2*b:]+(0, 1, 1), stats)
    for b in range(1, 6):
        for i, j in product(range(2*b+1), repeat=2):
            if min(i, j) < 2*b:
                check(b, tuple(k % 2 for k in range(i)), (1,)*j, stats)
    print("Staged join compatibility", stats)
