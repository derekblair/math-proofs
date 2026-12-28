"""Run the four-head fork and the score split, including scratch release.

Check every Boolean map of the last-position flag and the current bit.
Replay the raw evaluator and both index walks with physical forks and
splits. The serial arithmetic and independent answer checks are shared.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("index", Path(__file__).with_name("urm-raw-index-audit.py"))
index = module_from_spec(spec)
spec.loader.exec_module(index)
raw, cells, turn = index.raw, index.cells, index.turn
Head = raw.Head


def stale(word=(), size=0):
    h = Head(deque(word))
    h.free.extend(i % 2 for i in range(size))
    return h


def fork(src, image, totals, *, used=False):
    dst, left, right = (stale(size=n if used else 0) for n in (5, 3, 1))
    heads = src, dst, left, right
    cap, before = cells(*heads), cells(src)
    data, free = tuple(src.live), src.free.copy()
    d = len(data)
    work = 0
    while (x := src.get()) is not None:
        left.put(x)
        right.put(image(int(not src.live), x))
        work += 8
        assert cells(src) == before and cells(*heads) <= cap+2*d
    work += 1
    work += turn(left, src)
    assert tuple(src.live) == data and src.free == free
    work += turn(right, dst)
    assert not left.live and not right.live
    assert cells(*heads) <= cap+3*d
    assert work == 18*d+3 and len(dst.live) == d
    totals.update(forks=1, fork_work=work, source_bits=d, stale_forks=used)
    return dst, work


def drain(h):
    work = 1
    while h.get() is not None:
        work += 3
    return work


def pop_zero(h):
    bit = h.get()
    return (0, 1) if bit is None else (bit, 3)


def split(timer, word, z, totals, *, saved=None):
    """Consume one socket copy and place the three outputs on separate heads."""
    t, x = tuple(timer.live), tuple(word.live)
    d, a = len(t), len(x)
    cap = cells(timer, word)
    _, p = pop_zero(timer)
    _, q = pop_zero(timer)
    bit, r = pop_zero(word)
    saved = Head() if saved is None else saved
    assert not saved.live and not saved.free
    flag, fresh, held, ordered = (Head() for _ in range(4))
    flag.put(bit)
    work = p+q+r+2
    assert work == 11-2*(2-min(2, d))-2*(a == 0)
    assert cells(timer, word, flag) == cap+1
    tape = raw.Tape()
    tape.src, tape.saved = word.live, saved.live
    heads = timer, word, saved, fresh, held, ordered
    prev = z["field_work"]
    ordered.live, fresh.live = tape.field(timer.live, z, free=[h.free for h in heads],
                                         scratch=True)
    work += z["field_work"]-prev
    work += drain(saved)+drain(fresh)
    assert not any(h.live for h in (timer, saved, fresh, held))
    width = max(0, d-2)
    missing = max(0, width-max(0, a-1))
    assert list(flag.live) == [x[0] if x else 0]
    assert tuple(ordered.live) == x[1:1+width]+(0,)*missing
    assert tuple(word.live) == x[1+width:]
    assert cells(flag, *heads) <= cap+1+4*width
    assert work == p+q+r+2+23*width+4-7*missing
    assert work <= 23*width+15 <= 4+(17*d+2)+3*(3*d+1)+6
    totals.update(splits=1, slice_work=work, empty=not a, short_clock=d < 2,
                  missing=missing, residues=bool(word.live))
    return flag, ordered, word, work, cells(flag, *heads)


class Ports:
    """Accumulate the scope of the second Lean counter on one play."""

    def __init__(self, c, d):
        self.work = 0
        self.stats = Counter()
        self.cap = 5*(18*d+3+4+17*d+2+3*(3*d+1)+6)+5*(18*c+3)+6*(12*c+4)+8*(3*c+1)+20
        self.edge = 18*d+3+4+17*d+2+3*(3*d+1)+6+(12*c+4)+2*(3*c+1)
        assert d <= c and self.cap <= 512*(c+1)

    def copy(self, word):
        x = Head(word)
        y, fee = fork(x, lambda last, bit: bit, self.stats)
        self.work += fee
        return x.live, y.live

    def cut(self, timer, word, z):
        bit, key, mass, fee, _ = split(Head(timer), Head(word), z, self.stats)
        self.work += fee
        return bit.live.popleft(), key.live, mass.live

    def edge_word(self, timer, base, offer, z):
        if offer is None:
            self.work += drain(Head(timer))
            return base
        scratch = Head()
        bit, key, mass, fee, _ = split(Head(timer), Head(base), z, self.stats, saved=scratch)
        row = Head(offer)
        _, pop = pop_zero(row)
        self.work += fee+pop+turn(row, scratch)+turn(scratch, mass)
        self.work += drain(bit)+drain(key)
        assert not scratch.live
        z["edge_updates"] += 1
        return mass.live

    def assemble(self, flag, key, coeff):
        x, tmp, dst = Head(key), Head(), Head(coeff)
        price = turn(x, tmp)+turn(tmp, dst)
        price += turn(Head(deque([flag])), tmp)+turn(tmp, dst)
        assert not tmp.live and price == 10*(len(x.free)+1)+4
        self.work += price
        return dst.live


def exhaustive():
    z = Counter()
    for table in product((0, 1), repeat=4):
        def image(last, bit):
            return table[2*last+bit]

        for d in range(9):
            for xs in product((0, 1), repeat=d):
                src = stale(xs, 4)
                dst, _ = fork(src, image, z, used=True)
                assert tuple(dst.live) == tuple(table[2*(j == d-1)+x] for j, x in enumerate(xs))
    print("All maps on tail flags and bits", z)
    z, fields = Counter(), Counter()
    for d, a in product(range(7), range(9)):
        for xs in product((0, 1), repeat=d+a):
            timer, word = stale(xs[:d], 3), stale(xs[d:], 5)
            cap = cells(timer, word)
            copy, fee = fork(timer, lambda last, bit: bit, z)
            flag, _, mass, work, space = split(copy, word, fields, z)
            assert tuple(timer.live) == xs[:d]
            # The two emptied fork scratch heads each retain d cells.
            assert cells(timer)+space+2*d <= cap+7*d+1
            assert work+fee <= (18*d+3)+4+(17*d+2)+3*(3*d+1)+6
            assert drain(flag)+drain(mass) <= 3*(a+1)+2
    assert z["splits"] == fields["spindles"] and z["missing"] == fields["padded_bits"]
    print("Score splits with arbitrary clocks, short words and stale heads", z)


def replay():
    z = Counter()

    def physical_fork(self, xs, image=lambda last, bit: bit):
        # The serial interface transfers ownership of the input deque.
        src = Head(xs.copy())
        xs.clear()
        made, fee = fork(src, image, z)
        self.extra += fee
        return src.live, made.live

    def physical_parts(socket, word, fields):
        flag, key, mass, _, _ = split(Head(socket), Head(word), fields, z)
        return flag.live.popleft(), key.live, mass.live

    def physical_start(self, selector, totals):
        answer, data = index.Tapes().fork(self.solve(self.bank, totals))
        self.socket, timer = index.Tapes().fork(self.socket)
        flag, key, mass, fee, _ = split(Head(timer), Head(data), Counter(), z)
        cost = fee+drain(flag)+drain(mass)
        assert cost <= 23*(len(self.socket)-2)+15+3*len(answer)+2
        self.objective, self.selector = key.live, deque(selector)
        z.update(roots=1)
        return list(answer)

    with patch.object(raw.serial.Tapes, "fork", physical_fork), \
         patch.object(raw, "parts", physical_parts), \
         patch.object(index.Supply, "start", physical_start):
        raw.arbitrary()
        print("Physical operations in arbitrary evaluations", z)
        z.clear()
        index.assembled()
        assert z["roots"] and z["splits"] and not z["missing"]
        print("Physical operations in named sessions", z)


if __name__ == "__main__":
    exhaustive()
    replay()
