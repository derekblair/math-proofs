"""Re-use each child and its turn heads across the complete aligned filter.

The earlier replay supplies actual payloads, mask setup, proposals, comparisons,
meter checks and pop order. Replace just the source and child-copy operations.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("align", Path(__file__).with_name("urm-align-audit.py"))
align = module_from_spec(spec)
spec.loader.exec_module(align)


class Head:
    def __init__(self, xs=(), stale=()):
        self.live = deque(xs)
        self.free = deque(stale)

    def put(self, x):
        if self.free:
            self.free.popleft()
        self.live.appendleft(x)

    def get(self):
        x = self.live.popleft()
        self.free.appendleft(x)
        return x

    def cells(self):
        return len(self.live)+len(self.free)


class Source:
    def __init__(self, xs, stale):
        self.word = Head(xs, stale)
        self.left, self.right = Head(), Head()
        self.initial = tuple(xs), tuple(stale)
        self.calls = 0
        self.previous = None

    def __len__(self):
        return len(self.word.live)

    def refresh(self, stats):
        x, l, r = self.word, self.left, self.right
        made = Head()
        n = len(self)
        assert not l.live and not r.live
        assert l.cells() == r.cells() == (n if self.calls else 0)
        limit = x.cells()+3*n
        # Pops preserve capacity. Each push can increase it by one
        # and never decreases it. Check the bound after every push.
        actions, work = 0, 0
        while x.live:
            a = x.get()
            l.put(a)
            r.put(a)
            assert x.cells()+l.cells()+r.cells() <= limit
            actions += 4
            work += 8
        actions += 1
        work += 1
        for src, dst in ((l, x), (r, made)):
            while src.live:
                dst.put(src.get())
                assert x.cells()+l.cells()+r.cells()+made.cells() <= limit
                actions += 2
                work += 5
            actions += 1
            work += 1
        assert actions == 8*n+3 and work == 18*n+3
        assert (tuple(x.live), tuple(x.free)) == self.initial
        assert not l.live and not r.live and not made.free
        assert made.live == x.live == l.free == r.free
        assert x.cells()+l.cells()+r.cells()+made.cells() == limit
        stats.update(forks=1, bits=n, actions=actions, work=work,
                     repeat=int(self.calls > 0), empty=int(n == 0),
                     stale=int(bool(x.free)))
        stats["peak"] = max(stats["peak"], limit)
        self.calls += 1
        return self, made.live, work


def replay(run):
    stats = Counter()
    original_copy, original_measure, original_check = align.copy, align.measure, align.check

    def copy(xs):
        if isinstance(xs, Source):
            return xs.refresh(stats)
        return original_copy(xs)

    def measure(b, w, xs):
        # Alternate pristine and stale sources without changing live data.
        stale = (1, 0, 0, 1, 0) if stats["sources"] % 2 else ()
        stats["sources"] += 1
        s = Source(xs, stale)
        result = original_measure(b, w, s)
        assert result[0] is s and s.calls == 1
        return result

    def check(b, w, measured, *args):
        group = [row[0] for row in measured]
        before = [s.calls for s in group]
        result = original_check(b, w, measured, *args)
        for s, old in zip(group, before, strict=True):
            assert s.calls == old+1
        s = group[0]
        if s.previous is not None:
            stats["after_hit" if s.previous else "after_miss"] += 1
        s.previous = result[0]
        stats.update(visits=1, pair=int(len(group) == 2))
        stats["max_visits"] = max(stats["max_visits"], s.calls-1)
        return result

    with patch.object(align, "copy", copy), patch.object(align, "measure", measure), \
            patch.object(align, "check", check):
        run()
    assert stats["repeat"] == stats["visits"]+stats["pair"]
    assert stats["forks"] == stats["repeat"]+stats["sources"]
    assert stats["work"] == 18*stats["bits"]+3*stats["forks"]
    assert stats["actions"] == 8*stats["bits"]+3*stats["forks"]
    print(run.__name__, "persistent child heads", stats)
    return stats


if __name__ == "__main__":
    small = replay(align.synthetic)
    assert small["empty"] and small["stale"]
    full = replay(align.replay)
    assert full["after_hit"] and full["after_miss"]
    assert full["visits"] == 38541
