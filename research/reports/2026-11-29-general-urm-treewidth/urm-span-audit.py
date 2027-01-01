"""Check sums of independent physical peaks inside complete program passes.

Use the old file interpreter for execution. Replay every field at its live
cursor and every selector on a clone of its full incoming pack. Summing the
individual maxima covers every tuple of independently chosen pauses.
Check elementary selector counts and charges on that same replay, from
the individual calls through each suffix of the solve.
"""
from collections import Counter
from copy import deepcopy
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from random import Random
from unittest.mock import patch


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


relay = load("relay")
room, needle = relay.room, relay.needle
files, control = room.files, room.control
raw, Head, cells = room.raw, room.Head, room.cells


def run(m, s, r, mode, rng, stats):
    c, d = 1+s+(m+1)**2, 2+s
    t, a = r*r+2*r+(2*r+1)*(c+m), m*d
    bits = rng.choices((0, 1), k=t+a) if mode is None else [mode]*(t+a)
    program, bank = raw.Tape(bits[:t]), raw.Tape(bits[t:])
    kit = tuple(map(raw.marks, (c, m, d, r)))
    first, j = program.field, 0
    readers, picks, packs, issues = [], [], [], []
    boundary = retained = 0
    limit = 2*(a+r*c)+5*(d+c)+t+c+m+2*r+d
    extra = 7*t+5*(2+2*(c+m+r))+3*(m+2*a+6*d)+2*(r+2*r*c+6*c)
    reserve = 64*(t+(3*r+1)*a+r*r*c+(r+1)*c+r+2)
    assert limit+extra <= reserve

    def field(timer, ledger, **kwargs):
        nonlocal boundary
        if not readers:
            assert not picks
            occupied = sum(cells(*p.heads) for p in packs)
            boundary = occupied+t+c+m+j+d+r
            assert boundary <= limit
        heads = (Head(timer.copy()), Head(program.src.copy()), Head(program.saved.copy()),
                 Head(), Head(), Head())
        assert len(program.src)+len(program.saved) == t
        pc, peak = needle.CLOCK, cells(*heads)
        while pc != needle.STOP:
            pc, _ = needle.step(pc, heads)
            peak = max(peak, cells(*heads))
            stats["field_steps"] += 1
        assert peak <= t+5*len(timer)
        readers.append(peak)
        result = first(timer, ledger, **kwargs)
        assert result == (heads[5].live, heads[3].live)
        assert (program.src, program.saved) == (heads[1].live, heads[2].live)
        return result

    class Pack(room.Pack):
        def __init__(self, *args):
            super().__init__(*args)
            packs.append(self)

        def capture(self, flags, ledger):
            shadow = deepcopy(self)
            machine = control.Controller(shadow, Head(flags.copy()))
            heads = (*shadow.heads, machine.rows, machine.dst)
            peak = cells(*heads)
            actions = paid = 0
            while machine.pc != control.HALT:
                for charge in relay.actions(machine):
                    peak = max(peak, cells(*heads))
                    actions += 1
                    paid += charge
                stats["selector_steps"] += 1
            assert peak <= len(flags)+2*len(self.source.live)+6*self.width
            start = self.work
            result = super().capture(flags, ledger)
            assert actions <= paid == self.work-start
            picks.append((peak, actions, paid))
            assert control.snapshot(shadow) == control.snapshot(self)
            assert result == (machine.dst.live if machine.locked else None)
            return result

    def write(word, scratch, dst, ledger):
        nonlocal j, retained
        last = j == r
        assert (len(readers), len(picks)) == ((3, 2) if last else (7, 5))
        assert (dst is packs[0].source) == (not last)
        peaks, counts, charges = zip(*picks)
        bound = (32*(a+j*c)+9*(m+j)+6 if last else
                 32*(3*a+2*j*c)+9*(3*m+2*j)+15)
        assert sum(counts) <= sum(charges) <= bound
        issues.append((sum(counts), sum(charges), bound))
        measured = boundary+sum(readers)+sum(peaks)
        assert measured <= limit+extra
        retained += measured
        stats["max_joint"] = max(stats["max_joint"], measured)
        stats.update(fields=len(readers), selectors=len(picks), terminals=last, blocks=not last)
        readers.clear()
        picks.clear()
        j += 1
        room.original_write(word, scratch, dst, ledger)
        if last:
            retained += cells(dst)

    program.field = field
    ledger = Counter()
    with patch.object(files, "Pack", Pack), patch.object(files, "write", write):
        trace, rest, _ = files.play(program, bank, kit, ledger)
    assert not rest and j == r+1
    # Include the terminal pin even for an empty suffix. The next k blocks
    # start with r-k registers and scan each growing register file twice.
    actions = paid = cap = 0
    for k, (count, charge, bound) in enumerate(reversed(issues)):
        actions += count
        paid += charge
        cap += bound
        v = (2*k+1)*(r-k)+k*k
        assert actions <= paid <= cap == 32*((3*k+1)*a+v*c)+9*((3*k+1)*m+v)+15*k+6
    assert actions <= paid == ledger["pick_work"] <= ledger["file_work"]
    assert cap <= reserve
    stats.update(selector_actions=actions, selector_work=paid, selector_bound=cap)
    retained += sum(cells(*p.heads) for p in packs)
    assert retained <= (r+2)*(limit+extra) <= reserve**2
    session = reserve+m*(reserve+64*(a+1))
    assert (m+1)*cap <= session
    assert (m+1)*(r+2)*(limit+extra) <= session**2
    stats["max_retained"] = max(stats["max_retained"], retained)
    reference = raw.seq.Interpreter(m, s, bits[:t], r, Counter())
    assert reference.run(bits[t:], 1, trace.__getitem__) == trace[-1]
    stats.update(solves=1, empty=not r)


if __name__ == "__main__":
    stats, rng = Counter(), Random(670197)
    for case in product(range(5), (1, 3, 8), range(7), (0, 1, None)):
        run(*case, rng, stats)
    assert stats["terminals"] == stats["solves"]
    print("Joint parser and selector peaks", stats)
