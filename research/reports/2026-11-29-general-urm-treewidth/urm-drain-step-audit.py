"""Continue subtraction at its stopped control point, or clear three heads.

The subtraction path is the existing elementary shuttle replay. Compare
with integer arithmetic, including when a right suffix remains unread.
Replay the new comparison in both cell score orders and the new cleanup
in both named walks. The named filter keeps its existing implementation.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("shuttle", Path(__file__).with_name("urm-shuttle-audit.py"))
shuttle = module_from_spec(spec)
spec.loader.exec_module(shuttle)
gate, cells, decision = shuttle.gate, shuttle.cells, shuttle.decision
FIRST, SECOND = ("first",), ("second",)
CONTROLS = shuttle.POINTS.union(range(len(shuttle.TABLE)), {FIRST, SECOND, ("halt", 0), ("halt", 1)})


def discard(left, right, temp, pc):
    """One pop per action. Failed pops advance the phase or halt."""
    heads = left, right, temp
    cap = cells(*heads)
    actions = fee = 0
    while pc[0] != "halt":
        assert pc in CONTROLS
        if pc == FIRST:
            src, nxt = right, SECOND
        elif pc == SECOND:
            src, nxt = temp, ("done", 0)
        else:
            assert pc[0] == "done"
            src, nxt = left, ("halt", pc[1])
        if src.get() is None:
            pc = nxt
            fee += 1
        else:
            fee += 3
        actions += 1
        assert cells(*heads) == cap
    assert pc in CONTROLS
    return pc[1], actions, fee


def compare(left, right, temp, stats):
    d, r = len(left.live), len(right.live)
    mask = (1 << d)-1
    x, y = gate.value(left.live), gate.value(right.live) & mask
    delta = list(gate.wires(d, (x-y) & mask))
    before = left.free.copy(), right.free.copy(), list(right.live)
    cap = cells(left, right)+max(d, cells(temp))
    steps = stats["pair_actions"]
    c, work = shuttle.shuttle(("subtract", 0, 0), left, right, temp, 1, stats)
    carry, pops, paid = discard(left, right, temp, ("done", c))
    assert carry == (x >= y)
    assert not left.live and left.free == before[0]+delta
    assert list(right.live) == before[2][d:] and right.free == before[1]+before[2][:d]
    assert not temp.live and cells(left, right, temp) == cap
    actions = stats["pair_actions"]-steps+pops
    assert actions == 13*d+3 and work+paid == 23*d+3-2*max(0, d-r)
    stats.update(comparisons=1, comparison_steps=actions, comparison_work=work+paid, padded=d > r,
                 suffix=d < r, empty=not d, zero_difference=x == y, borrow=x < y)
    return carry, work+paid


def cleanup(marker, permit, unused, stats):
    heads = marker, permit, unused
    expected = [h.free+list(h.live) for h in heads]
    n = sum(len(h.live) for h in heads)
    carry, steps, paid = discard(unused, marker, permit, FIRST)
    assert not carry and steps == n+3 and paid == 3*n+3
    assert all(not h.live for h in heads) and [h.free for h in heads] == expected
    stats.update(cleanups=1, clear_steps=steps, clear_work=paid, all_empty=not n)
    return paid


def short():
    stats = Counter()
    assert len(CONTROLS) == 1074
    for d, r in product(range(6), repeat=2):
        for x, y, stale in product(range(1 << d), range(1 << r), (0, 3, 7)):
            tmp = shuttle.Head()
            tmp.free.extend(i % 2 for i in range(stale))
            compare(decision.head(gate.wires(d, x)), decision.head(gate.wires(r, y)), tmp, stats)
    assert stats["borrow"] and stats["zero_difference"] and stats["padded"] and stats["suffix"]
    print("Comparisons with stale cells and independent widths", stats)
    stats.clear()
    words = [w for width in range(5) for w in product((0, 1), repeat=width)]
    for s, d, u in product(words, repeat=3):
        cleanup(decision.head(s), decision.head(d), decision.head(u), stats)
    assert stats["all_empty"] == 1
    print("Three-head cleanup with stale cells", stats)


class Core(shuttle.Core):
    def pair(self, op, x, y, a=0, b=0):
        if op != "compare":
            return super().pair(op, x, y, a, b)
        bit, paid = compare(x, y, self.tmp, self.stats)
        self.work += paid
        return bit


class Walk(shuttle.Walk):
    def finish(self, marker, permit, unused):
        # The failed pop on the outer mark tape is separate.
        self.work += 1+cleanup(marker, permit, unused, self.stats)


def sessions():
    core, stats = Core(), Counter()

    def session(channels, rank, value, selected, totals):
        before = core.stats.copy()
        z = Counter()
        result = decision.session(channels, rank, value, selected, z)
        delta = core.stats-before
        assert delta["comparisons"] == 2*z["blocks"]
        assert z["decision_cleanups"] == z["accepted"]
        stats.update(comparisons=delta["comparisons"], comparison_steps=delta["comparison_steps"],
                     comparison_work=delta["comparison_work"], cleanups=z["decision_cleanups"],
                     clear_steps=z["decision_clear_steps"], clear_work=z["decision_clear_work"])
        totals.update(z)
        return result

    with patch.object(shuttle.raw, "operate", core.operate), patch.object(decision, "Controller", Walk), \
            patch.object(shuttle.index, "walk", decision.walk), patch.object(shuttle.index, "session", session):
        shuttle.index.assembled()
    assert stats["comparisons"] and stats["cleanups"]
    print("Named core comparisons and walk cleanup", stats)


if __name__ == "__main__":
    short()
    sessions()
