"""Check per-head bounds during lookup and after every named register write.

Use the existing stepped selector for short files, including stale capacity.
Use the grouped capture with fresh starts for the longer named solves. Its
returned packs persist across all blocks. No cumulative space meter is used.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("control", Path(__file__).with_name("urm-spindle-control-audit.py"))
control = module_from_spec(spec)
spec.loader.exec_module(control)
files, Head = control.files, control.Head
cells, raw, index = files.cells, files.raw, files.index
original_play, original_write = files.play, files.write


class Pack(files.Pack):
    def __init__(self, timer, source):
        super().__init__(timer, source)
        # The older test adds arbitrary stale cells exceeding the row widths.
        # Start this test with exactly the live words, as in startDeck.
        for h in self.heads:
            h.free = []
        self.width = len(timer)

    def bounded(self, length):
        d = self.width
        assert len(self.source.live)+len(self.saved.live) == length
        assert max(cells(self.source), cells(self.saved)) <= length
        for h in self.clock, self.fresh, self.held, self.ordered, self.stack:
            assert cells(h) <= d
        assert cells(*self.heads) <= 2*length+5*d

    def capture(self, selectors, z):
        length = len(self.source.live)
        self.bounded(length)
        hit = super().capture(selectors, z)
        self.bounded(length)
        return hit


def short():
    stats = Counter()
    phases = set()
    for d, k, n in product(range(4), range(4), range(7)):
        for bits in product((0, 1), repeat=k+n):
            flags, data = bits[:k], bits[k:]
            pack = Pack(raw.marks(d), deque(data))
            # Saturate several initially vacant heads. Leave the others blank.
            pack.saved.free = [1]*n
            pack.fresh.free = [0]*d
            pack.stack.free = [1]*d
            for mask in flags, flags[::-1]:
                machine = control.Controller(pack, Head(deque(mask)))
                while True:
                    phases.add(machine.pc)
                    pack.bounded(n)
                    assert cells(machine.rows) == k and cells(machine.dst) <= d
                    assert cells(*pack.heads, machine.rows, machine.dst) <= k+2*n+6*d
                    if machine.pc in (control.GATHER, control.DELIVER, control.KEEP, control.DROP):
                        left = len(pack.clock.live)
                        pending = left+len(pack.held.live)+len(pack.ordered.live)
                        assert left+len(pack.fresh.live) == d
                        assert pending <= d and (not machine.take or pending+len(pack.stack.live) <= d)
                    if machine.pc == control.HALT:
                        break
                    machine.step()
                    stats["steps"] += 1
                assert machine.locked == any(mask)
                assert tuple(pack.source.live) == data and not pack.stack.live
                start = d*mask.index(1) if any(mask) else 0
                expected = (data+(0,)*(k*d))[start:start+d] if any(mask) else ()
                assert tuple(machine.dst.live) == expected
                stats.update(scans=1, padded=k*d > n, multi=sum(mask) > 1,
                             zero_width_hit=not d and any(mask))
    assert phases == set(range(8))
    print("Nine heads at every selector transition", stats)


def named():
    stats = Counter()

    def monitored(program, bank, kit, z, **kwargs):
        c, m, d, r = map(len, kit)
        t, a = len(program.src), len(bank.src)
        assert t == sum(2+2*(c+m+j) for j in range(r))+c+m+r and a == m*d
        packs = []
        count = 0

        def make(*args):
            p = Pack(*args)
            packs.append(p)
            return p

        def boundary(j):
            regs, sockets = packs
            regs.bounded(j*c)
            sockets.bounded(a)
            assert len(program.src)+len(program.saved) == t
            occupied = cells(*regs.heads, *sockets.heads)
            assert occupied <= 2*(a+j*c)+5*(d+c)
            measured = occupied+t+c+m+j+d+r
            ceiling = 2*(a+r*c)+5*(d+c)+t+c+m+r+d+r
            assert measured <= ceiling
            stats["peak"] = max(stats["peak"], occupied)
            stats["bound"] = max(stats["bound"], 2*(a+j*c)+5*(d+c))
            stats["boundaries"] += 1

        def write(word, scratch, dst, ledger):
            nonlocal count
            regs, sockets = packs
            if count == 0:
                boundary(0)
            assert scratch is regs.stack and len(word) == c
            original_write(word, scratch, dst, ledger)
            if dst is regs.source:
                count += 1
                boundary(count)
            else:
                assert count == r and cells(dst) == c
                assert cells(*regs.heads, *sockets.heads, dst) <= 2*(a+r*c)+5*(d+c)+c
                stats["answers"] += 1

        with patch.object(files, "Pack", make), patch.object(files, "write", write):
            result = original_play(program, bank, kit, z, **kwargs)
        regs, sockets = packs
        assert count == r and not regs.source.live and cells(regs.source) == r*c
        assert cells(*regs.heads, *sockets.heads) <= 2*(a+r*c)+5*(d+c)
        stats.update(blocks=count, solves=1, selections=regs.calls+sockets.calls)
        return result

    with patch.object(files, "play", monitored), patch.object(index, "session", files.checked_session):
        index.assembled()
    assert stats["solves"] == stats["answers"] > 0
    assert stats["boundaries"] == stats["blocks"]+stats["solves"]
    print("Named file packs including vacated cells", stats)


if __name__ == "__main__":
    short()
    named()
