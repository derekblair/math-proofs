"""Step the selector with eight control states and two Boolean flags.

The controller sees only the next bit or stop on each head. Widths and
counters belong to the test harness. Compare the complete physical state
with the earlier grouped passes, then run the stepped reader in both walks.
"""
from collections import Counter, deque
from functools import partial
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("files", Path(__file__).with_name("urm-spindle-register-audit.py"))
files = module_from_spec(spec)
spec.loader.exec_module(files)
Head, raw, index = files.Head, files.raw, files.index
NEXT, GATHER, DELIVER, KEEP, DROP, REWIND, OUTPUT, HALT = range(8)
PHASES = ("next", "gather", "deliver", "keep", "drop", "rewind", "output")


class Controller:
    __slots__ = ("pack", "rows", "dst", "pc", "locked", "take")

    def __init__(self, pack, rows):
        self.pack, self.rows, self.dst = pack, rows, Head()
        self.pc, self.locked, self.take = NEXT, False, False

    def step(self):
        """One transition, returning its charge to the observer."""
        p, pc = self.pack, self.pc
        if pc == NEXT:
            bit = self.rows.get()
            if bit is None:
                self.pc = REWIND
                return 1
            self.take = bool(bit) and not self.locked
            self.locked = self.locked or bool(bit)
            self.pc = GATHER
            return 6
        if pc == GATHER:
            if p.clock.get() is None:
                self.pc = DELIVER
                return 1
            bit = p.source.get()
            p.fresh.put(1)
            if bit is None:
                p.held.put(0)
                return 8
            p.saved.put(bit)
            p.held.put(bit)
            return 12
        if pc == DELIVER:
            bit = p.held.get()
            if bit is None:
                self.pc = KEEP if self.take else DROP
                return 1
            p.ordered.put(bit)
            return 5
        if pc == KEEP or pc == DROP:
            bit = p.ordered.get()
            if bit is None:
                p.clock, p.fresh = p.fresh, p.clock
                self.pc = NEXT
                return 1
            if pc == KEEP:
                p.stack.put(bit)
                return 5
            return 3
        if pc == REWIND:
            bit = p.saved.get()
            if bit is None:
                self.pc = OUTPUT
                return 1
            p.source.put(bit)
            return 5
        if pc == OUTPUT:
            bit = p.stack.get()
            if bit is None:
                self.pc = HALT
                return 1
            self.dst.put(bit)
            return 5
        raise AssertionError("step after halt")


def run(machine, stats):
    p = machine.pack
    k, d, n = len(machine.rows.live), len(p.clock.live), len(p.source.live)
    bound = k*(32*d+9)+3
    visits, charges = [0]*7, [0]*7
    spent = 0
    while machine.pc != HALT:
        pc = machine.pc
        cost = machine.step()
        visits[pc] += 1
        charges[pc] += cost
        spent += cost
        assert 1 <= cost <= 12 and spent <= bound
    h = int(machine.locked)
    real = min(n, k*d)
    assert visits == [k+1, k*(d+1), k*(d+1), h*(d+1), (k-h)*(d+1), real+1, h*d+1]
    assert spent == 25*k*d+7*h*d+9*k+3-9*(k*d-real)
    assert sum(visits) <= spent
    stats.update(dict(zip(PHASES, visits, strict=True)))
    stats.update(captures=1, steps=sum(visits), work=spent, padded=k*d-real, hits=h)
    return spent, charges[GATHER]+charges[DELIVER]


def snapshot(p):
    return tuple((tuple(h.live), tuple(h.free)) for h in
                 (p.clock, p.source, p.saved, p.fresh, p.held, p.ordered, p.stack))


def small():
    stats = Counter()
    observed = []

    def remember(bits=None):
        h = Head(bits)
        observed.append(h)
        return h

    for d, k, n in product(range(4), range(4), range(7)):
        for word in product((0, 1), repeat=k+n):
            flags, data = word[:k], word[k:]
            ref, actual = (files.Pack(raw.marks(d), deque(data)) for _ in range(2))
            for i, head in enumerate(actual.heads):
                head.free.extend([1, i % 2, 0])
                ref.heads[i].free.extend([1, i % 2, 0])
            # Keep both packs in their returned states for the second pass.
            with patch.object(files, "Head", remember):
                for mask in (flags, flags[::-1]):
                    observed.clear()
                    answer = ref.capture(deque(mask), Counter())
                    rows, dst = observed
                    machine = Controller(actual, Head(deque(mask)))
                    cost, _ = run(machine, stats)
                    actual.work += cost
                    assert actual.work == ref.work and snapshot(actual) == snapshot(ref)
                    assert (actual.clock is actual.heads[0]) == (ref.clock is ref.heads[0])
                    assert machine.locked == (answer is not None)
                    for a, b in ((machine.rows, rows), (machine.dst, dst)):
                        assert a.live == b.live and a.free == b.free
                    stats.update(multi=sum(mask) > 1, hit_empty=machine.locked and not d)
            stats["files"] += 1
    assert all(stats[name] for name in (*PHASES, "hit_empty", "multi", "padded"))
    print("Two consecutive stepped captures per stale file", stats)


class SteppedPack(files.Pack):
    def __init__(self, timer, source, *, stats):
        super().__init__(timer, source)
        self.stats = stats

    def capture(self, selectors, z):
        k, d = len(selectors), len(self.clock.live)
        flags, data = tuple(selectors), tuple(self.source.live)
        slots = k*d
        missing = max(0, slots-len(data))
        machine = Controller(self, Head(selectors))
        cost, fields = run(machine, self.stats)
        self.work += cost
        self.calls += 1
        assert not selectors and machine.locked == any(flags)
        assert not (self.saved.live or self.fresh.live or self.held.live or
                    self.ordered.live or self.stack.live)
        assert self.clock.live == raw.marks(d) and tuple(self.source.live) == data
        assert fields == 17*slots+2*k-4*missing
        if machine.locked:
            i = flags.index(1)*d
            assert tuple(machine.dst.live) == (data+(0,)*missing)[i:i+d]
        else:
            assert not machine.dst.live
        z.update(picks=1, offers=k, hits=machine.locked, hit_empty=machine.locked and not d,
                 later_hits=sum(flags)-machine.locked, pick_work=cost, pick_fields=fields,
                 measured=fields, field_work=fields, reads=slots, missing=missing,
                 padded_bits=missing, spindles=k, steps=2*(slots+k), repeat_picks=self.calls > 1)
        return machine.dst.live if machine.locked else None


if __name__ == "__main__":
    small()
    programs, walks = Counter(), Counter()
    with patch.object(files, "Pack", partial(SteppedPack, stats=programs)), \
            patch.object(raw, "play", files.play):
        raw.arbitrary()
        raw.assembled()
    print("Stepped program selections", programs)
    with patch.object(files, "Pack", partial(SteppedPack, stats=walks)), \
            patch.object(index, "session", files.checked_session):
        index.assembled()
    print("Stepped walk selections", walks)
