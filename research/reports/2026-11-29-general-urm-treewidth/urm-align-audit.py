"""Drive the packet filter from the scheduled payloads, without parsed child ports.

Use the earlier slot sweep, full loads, proposal bank, offer router, serial
tests and pop-order check. This audit measures and splits the physical payload
and builds the aligned inputs. The independent circuit gets parsed children.
"""
from collections import Counter, deque
from itertools import product
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from random import Random
from unittest.mock import patch


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    obj = module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj


offer, slot = map(load, ("offer", "slot-supply"))
roster, code = offer.roster, offer.code


def copy(xs):
    saved, other = [], []
    cost = 1
    for x in xs:
        saved.append(x)
        other.append(x)
        cost += 8
    a, b = deque(), deque()
    for s, t in ((saved, a), (other, b)):
        while s:
            t.appendleft(s.pop())
            cost += 5
        cost += 1
    assert tuple(a) == tuple(b) == tuple(xs) and cost == 18*len(xs)+3
    return tuple(a), b, cost


def measure(b, w, xs):
    kept, src, cost = copy(xs)
    rev = deque()
    for _ in range(b):
        rev.appendleft(src.popleft())
        cost += 6
    cost += 1
    for _ in range(b*(1+w)):
        src.popleft()
        cost += 4
    cost += 1
    k, m = 3*w, 0
    while src:
        src.popleft()
        if k:
            k -= 1
        else:
            k = 3*w
            m += 1
        cost += 6
    assert k == 3*w and len(xs) == b*(2+w)+m*(1+3*w)
    assert cost+1 == 18*len(xs)+6*b+4*b*(1+w)+6*m*(1+3*w)+6
    assert cost+1 <= 16*code.side_price(b+m, w)+6
    return kept, m, rev, cost+1


def enable(rev, q):
    result, cost = deque(), 1
    for _ in range(q):
        result.appendleft(1)
        cost += 3
    while rev:
        result.appendleft(rev.popleft())
        cost += 5
    return list(result), cost+1


def child(b, w, m, q, j, xs):
    kept, src, cost = copy(xs)
    saved = [deque() for _ in range(3)]
    for _ in range(b):
        x = src.popleft()
        for s in saved:
            s.appendleft(x)
        cost += 10
    cost += 1
    gap = b+2*m*w+m
    for _ in range(gap):
        src.popleft()
        cost += 4
    cost += 1
    ranks, _, _, rest, work = offer.route(0, b+m, 0, 0, w, src)
    # readRanks runs only one block, omitting three empty phases.
    cost += work-3
    assert not rest
    all_on, c = enable(saved[0], q)
    own, f = enable(saved[1], m)
    other, g = enable(saved[2], j)
    cost += c+f+g
    assert cost == 18*len(xs)+25*b+4*gap+(b+m)*(25*w+5)+3*(q+m+j)+12
    assert cost <= 16*code.side_price(b+m, w)+3*(q+j)+12
    return kept, all_on, own, other, ranks, cost


def finish(kept, passed, stack):
    # Consume the retained packet, including the discard path.
    n, cost = len(kept), 0
    if passed:
        scratch = deque()
        for src, dst in ((kept, scratch), (scratch, stack)):
            while src:
                dst.appendleft(src.popleft())
                cost += 5
            cost += 1
        stack.appendleft(1)
        cost += 2
        assert cost == 10*n+4
    else:
        while kept:
            kept.popleft()
            cost += 3
        cost += 1
        assert cost == 3*n+1
    assert not kept
    return cost


def check(b, w, measured, cached, raw, cols, expected, stats, stack):
    join = len(measured) == 2
    x, m = measured[0][:2]
    j = measured[1][1] if join else 0
    q = m+j+int(not join)
    packet, spare, split = copy(raw)
    full, left, right, rest, fee = offer.route(b, int(not join), m, j, w, packet)
    assert not rest
    keep, mask, own, other, ranks, a = child(b, w, m, q, j, x)
    assert x == keep and own == cols[0].active+[1]*m and ranks == cols[0].ranks
    assert mask == cols[0].active+[1]*q
    first, second, dup = copy(own)
    dense, r = roster.density(list(zip(mask, full, strict=True)), w)
    l, s = roster.side(list(zip(first, second, ranks, left, strict=True)), w, w)
    route = a+fee+4*len(mask)+1+dup+8*len(left)+2
    passed, work = dense & l, r+s+1
    if join:
        y = measured[1][0]
        keep, _, own, _, ranks, a = child(b, w, j, 0, 0, y)
        assert y == keep and own == cols[1].active+[1]*j and ranks == cols[1].ranks
        assert other == cols[0].active+[1]*j
        t, cost = roster.side(list(zip(other, own, ranks, right, strict=True)), w, w)
        route += a+8*len(right)+2
        passed &= t & cached
        work += cost+7
        stats["different masks"] += other != own
    verdict, fixed, gates = expected
    assert (passed, dense) == (verdict, fixed)
    actual = split+finish(spare, passed, stack)
    reserved = 28*len(raw)+7
    assert actual <= reserved <= 14*code.fixed_price(len(mask), w)+7
    assert route+reserved <= 32*gates and work <= 32*gates
    stats.update(handoff=reserved, handoff_used=actual)
    stats.update(visits=1, admitted=passed, alignment=route, tests=work, gates=gates,
                 old_bits=len(x)+(len(y) if join else 0))
    return passed, dense, gates


def synthetic():
    rng = Random(19768)
    stats = Counter()
    for b, m, j, join in product(range(4), range(4), range(4), (False, True)):
        if j and not join:
            continue
        # The circuit oracle requires space for every comparison count.
        w = max(7*b+1, b+m+j+int(not join)).bit_length()
        for _ in range(20):
            def random_bits(n):
                return tuple(rng.randrange(2) for _ in range(n))
            sizes = (m, j) if join else (m,)
            xs = [random_bits(b*(2+w)+v*(1+3*w)) for v in sizes]
            measured = [measure(b, w, x) for x in xs]
            assert [a[1] for a in measured] == list(sizes)
            cols = [code.parse_child(b, v, w, x)[0] for v, x in zip(sizes, xs, strict=True)]
            mask, _ = enable(measured[0][2], m+j+int(not join))
            raw = random_bits(w*len(mask))
            words = [list(raw[k:k+w]) for k in range(0, len(raw), w)]
            expected = code.test_words(w, mask, cols, words, Counter())
            cache = join and cols[0].active == cols[1].active and not any(
                a and c for a, c in zip(cols[0].covered, cols[1].covered, strict=True))
            stack = deque([0, *code.SUFFIX])
            ok = check(b, w, measured, cache, raw, cols, expected, stats, stack)[0]
            assert list(stack) == ([1, *raw] if ok else [])+[0, *code.SUFFIX]
    assert stats["different masks"] and stats["admitted"]
    print("Arbitrary rows and packets", stats)


def replay():
    results = {kind: Counter() for kind in ("add", "join")}
    words, decisions = [], []
    read, inspect, deliver = slot.loads.load_row, slot.feed.emit.replay, slot.loads.deliver

    def keep_row(*args):
        data = read(*args)
        words.append(data)
        return data

    def keep_bit(*args):
        result = inspect(*args)
        decisions.append(result[0])
        return result

    def screen(b, tag, rows, src, totals):
        before = totals["work"]+totals["dimensions"]
        delivered = deliver(b, tag, rows, src, totals)
        setup = totals["work"]+totals["dimensions"]-before+2*len(src)
        join = len(src) == 2
        group = Counter()
        width = (7*b+1).bit_length()
        measured = [measure(b, width, xs) for xs in words]
        words.clear()
        assert [x[1] for x in measured] == [len(row[1]) for row in rows]
        mask, paid = enable(measured[0][2], sum(x[1] for x in measured)+int(not join))
        paid += sum(x[3] for x in measured)
        cache = decisions.pop() if join else None
        pending = []
        stack = deque([0, *code.SUFFIX])
        fetch, circuit = code.fetch_record, code.test_words

        def capture(layout, d, tape, stats, kind):
            packet = fetch(layout, d, tape, stats, kind)
            if kind == "raw" and packet is not None:
                assert not pending and packet[0][0] == 1
                pending.append(packet[0][1:])
            if kind == "compact":
                for bit in (packet[0] if packet is not None else (0,)):
                    assert stack.popleft() == bit
                assert bytes(stack) == tape[::-1]
            return packet

        def compare(d, layout, cols, z, stats):
            assert layout == mask and width == d
            expected = circuit(d, layout, cols, z, stats)
            return check(b, d, measured, cache, pending.pop(), delivered, expected, group, stack)

        stats = Counter()
        with patch.object(code, "fetch_record", capture), patch.object(code, "test_words", compare):
            _, charge = code.sweep(rows[0], rows[1] if join else None, stats)
        code.check_controls(stats)
        assert bytes(stack) == code.SUFFIX
        assert not pending and group["visits"] == stats["raw codes"]
        assert stats["admitted"] == group["admitted"]
        clock = len(mask)*(5*width)+group["visits"]*len(mask)*(10*width+6)
        assert charge == group["gates"]+clock
        assert clock == stats["mask gates"]+stats["advance gates"]
        assert paid <= 16*charge
        observed = charge+group["alignment"]+group["handoff"]+group["tests"]+paid
        assert observed+setup <= 224*charge
        group.update(clock=clock, filter_total=observed)
        group.update(groups=1, measurement_and_seed=paid, load_setup=setup)
        results["join" if join else "add"].update(group)
        return delivered

    with patch.object(slot.loads, "load_row", keep_row), patch.object(slot.feed.emit, "replay", keep_bit), \
            patch.object(slot.loads, "deliver", screen):
        delivery, totals = slot.replay()
    assert not words and not decisions
    combined = results["add"]+results["join"]
    assert combined["groups"] == totals["groups"]
    assert combined["load_setup"] == sum(totals[k] for k in ("dimensions", "marker_work", "work"))
    work = delivery+combined["filter_total"]
    assert combined["handoff"] == 28*925763+7*38541
    assert work == 1497854347
    print("Setup, delivery and aligned filters", work)
    for kind, counts in results.items():
        print(kind, "aligned filter", counts)


if __name__ == "__main__":
    synthetic()
    replay()
