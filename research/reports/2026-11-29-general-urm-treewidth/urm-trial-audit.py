"""Exercise the trial circuits, including command generation and row routing.

Compare each ordered group after canonicalization. The Python reference
ranks just the live tokens. The reindexing circuit counts every bag slot.
The join code generator, canonicalization and linking are shared.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("producer", Path(__file__).with_name("urm-producer-audit.py"))
producer = module_from_spec(spec)
spec.loader.exec_module(producer)
slots, load = producer.slots, producer.link.load
forest, projection, reindex, matching = map(load, ("forest", "projection", "reindex", "matching"))
gather, compression = map(load, ("gather", "compression"))
wires, value = matching.wires, matching.value


def indices(v, m, d):
    return (v+m)**2*(6*d+1+5*(d+1))


def costs(b, v, m, d):
    sign = (7*b+2)*(2*((v+m)*(2*d+3)+1)+3)
    return (forest.price(m, d) + compression.price(v, m, d)
            + sign + indices(v, m, d) + gather.price(v, m, d))


def edge_extra(b, m, d):
    return 6*(d+1)+3*d+m+2*d+1+6+2*b


def trial_limit(b, d):
    return costs(b, 7*b+1, 6*b+1, d) + edge_extra(b, 6*b+1, d)


def check_prices():
    """Compare the factored prices in the paper with the circuit charges."""
    cases = 0
    for b in range(17):
        top, limit = 7*b+1, 6*b+1
        d = top.bit_length()
        cell = 6*d+1+5*(d+1)

        def column(n, width):
            return n**2*(2*(d+1)+2+3*width)

        for v in range(top+1):
            for r in range(limit+1):
                choose = v*(v*(r*(4*d+4+cell)+6*(d+1)+3)+(v+r)*(1+3*d)
                            + r*(4*d+5)+r*(r*(6*(d+1)+3)+2))
                update = v*((v+r)*(2*d+4)+6*r*d+5*d+1+2*r*(5*d+2))
                pack = (2*v+r+(v+2)*v*cell+(r+1)*r*cell
                        + 2*r*(2*v*cell+v*(2*d+3)+3*(d+1))
                        + column(v, d+3)+3*column(r, d+2))
                assert v*compression.command_price(v, r, d) == choose
                assert v*compression.update_price(v, r, d) == update
                assert compression.price(v, r, d) == r+choose+update
                assert gather.price(v, r, d) == pack
                mask = (2*r)**2*(2*d+1)+r*(r*(6*(d+1)+1)+5*r*(2*r)**2+1)+4*r+1
                sign = (top+1)*(2*((v+r)*(2*d+3)+1)+3)
                total = mask+sign+(v+r)**2*cell+r+choose+update+pack
                assert total == costs(b, v, r, d)
                assert total+6*(d+1)+3*d+r+(2*d+1)+6+2*b <= trial_limit(b, d)
                cases += 1
    print("Trial price comparisons", cases)


def rank_fields(d, ranks, enabled):
    assert all(0 <= x < 2**d for x in ranks)
    numbers, gates = reindex.circuit(d, [wires(d, r) for r in ranks], enabled)
    live = [x for x, on in zip(ranks, enabled, strict=True) if on]
    assert numbers == [sum(y < x for y in live) for x in ranks]
    return numbers, gates


def finish(b, private, old, new, ranks, covered, pairs, words, stats):
    """Use original occurrence IDs before compression and when routing back."""
    v, m, top = b+private, len(pairs), 7*b+1
    d = top.bit_length()
    assert v <= top and m <= 6*b+1 and len(words) == m
    ends = [(x if x >= 0 else b-1-x, y if y >= 0 else b-1-y) for x, y in pairs]
    assert all(0 <= z < v for e in ends for z in e)
    ports = [wires(d, z) for e in ends for z in e]
    keep, passed, mask_cost = forest.circuit(ports, words)
    labels = [value(word[1:]) for word in words]
    edges = [(*e, labels[i], words[i][0]) for i, e in enumerate(ends)]
    expected, ok = forest.reference(edges)
    assert passed == ok and keep == [i in expected for i in range(m)]
    terminals = {i for i, on in enumerate(new) if on}
    remaining, active, compressed, compression_cost = compression.check(
        d, v, edges, keep, passed, terminals, stats)
    stats["failed scans"] += not passed
    disabled = [0]*private
    base = ranks+disabled
    assert max(base+labels, default=0) <= top
    sign, sign_cost = projection.project(top, base, labels, old+disabled, new+disabled, active)
    before = {r for r, live in zip(ranks, old) if live} | set(labels)
    after = {ranks[i] for i in terminals} | {labels[i] for i in range(m) if active[i]}
    assert sign == (-1)**len(before-after)
    bag_mask = [1]*b+disabled
    numbers, index_cost = rank_fields(d, base+labels, bag_mask+active)
    # Feed every updated port to the gather circuit, even for deleted edges.
    fields, routed, gather_cost = gather.check(
        d, bag_mask, remaining, active, compressed, new+disabled, covered+disabled,
        [word[0] for word in words], numbers, stats)
    charge = mask_cost + compression_cost + sign_cost + index_cost + gather_cost
    assert charge == costs(b, v, m, d)
    if not passed:
        return None, charge
    # Convert the gathered selected bit back to the Python low score bit.
    bag = tuple((r, c) if live else slots.OFF for live, c, r in fields)
    result = tuple((x, y, r, 1-selected) for x, y, r, selected in routed)
    return ((bag, result), sign), charge


def measured(b, op, states, stats):
    kind, d = op[0], (7*b+1).bit_length()

    def bill(amount, price):
        assert amount == price <= trial_limit(b, d)
        stats[kind] += 1
        stats["gates"] += amount

    if kind == "leaf":
        yield ((slots.OFF,)*b, ()), 0, 1
        return
    bag, edges = row = states[0]
    m = len(edges)
    private = sum(len(slots.ghosts(es)) for _, es in states)
    old = [int(r >= 0) for r, _ in bag]
    covered = [c for _, c in bag]
    ranks = [max(0, r) for r, _ in bag]
    pairs = [(x, y) for x, y, _, _ in edges]
    if kind == "add":
        x = op[1]
        assert not old[x]
        yield row, 0, 1
        for new in range(2 * slots.core.ranks(*row) + 1):
            # Convert the Python gap/equality choice into the code on live pins.
            a = [2*r+1 for r, _ in bag] + [2*r+1 for _, _, r, _ in edges]
            a[x] = new
            code = [sum(0 <= y < z for y in a) for z in a]
            assert max(code) <= b+m+1
            numbers, charge = rank_fields(d, code, [1]*(b+m))
            bill(charge, indices(b, m, d))
            out = tuple((numbers[i], c) if i == x or old[i] else slots.OFF
                        for i, c in enumerate(covered))
            es = tuple((u, v, numbers[b+i], f) for i, (u, v, _, f) in enumerate(edges))
            yield (out, es), 0, 1
    elif kind == "edge":
        x, y = op[1:3]
        for take in (0, 1):
            g = matching.score.Signed()
            _, live, allowed, cover = matching.edge_guard(
                g, old, covered, x, y, take, d, ranks[x], ranks[y])
            _, words = matching.edge_words(g, d, ranks[x], ranks[y], take,
                                            [(r, 1-f) for _, _, r, f in edges])
            out, charge = finish(b, private, old, old, ranks, cover, pairs+[(x, y)], words, stats)
            bill(charge+g.count, costs(b, b+private, m+1, d)+edge_extra(b, m+1, d))
            stats["unused scans"] += not live or not allowed
            if not live and not take:
                yield row, 0, 1
            if live and allowed and out:
                yield out[0], take, out[1]*(-1)**take
    elif kind == "drop":
        x = op[1]
        g = matching.score.Signed()
        ok = matching.drop_guard(g, old[x], covered[x])
        new = old.copy()
        new[x] = covered[x] = 0
        moved = [tuple(-1-private if i == x else i for i in e) for e in pairs]
        words = [[g.xor(1-f, 1)]+wires(d, r) for _, _, r, f in edges]
        out, charge = finish(b, private+1, old, new, ranks, covered, moved, words, stats)
        bill(charge+g.count, costs(b, b+private+1, m, d)+m+2)
        stats["unused scans"] += not ok
        if ok and out:
            yield out[0], 0, out[1]
    else:
        assert kind == "join"
        right, other = states[1]
        shift = len(slots.ghosts(edges))
        pairs.extend(tuple(i if i >= 0 else i-shift for i in e[:2]) for e in other)
        for code in slots.mirror.join_codes(*states):
            g = matching.score.Signed()
            pins = iter(code)
            ranks = [next(pins) if on else 0 for on in old]
            cover = [g.either(c, e) for c, (_, e) in zip(covered, right, strict=True)]
            words = [[g.xor(1-f, 1)]+wires(d, next(pins)) for _, _, _, f in edges+other]
            assert next(pins, None) is None
            out, charge = finish(b, private, old, old, ranks, cover, pairs, words, stats)
            bill(charge+g.count, costs(b, b+private, len(pairs), d)+len(pairs)+b)
            if out:
                yield out[0], 0, out[1]


def compare_raw(actual, reference, stats):
    """Explain every discrepancy before canonicalization, keeping vertex
    names, endpoint orientations, flags and tie order fixed.
    """
    if actual == reference:
        return
    live = producer.raw(actual)
    bag, edges = live
    ordered = tuple(sorted(edges, key=lambda e: e[2:], reverse=True))
    assert (bag, ordered) == reference, (actual, reference, live)
    changed_rank, moved = actual != live, edges != ordered
    assert changed_rank or moved
    stats["different raw rows"] += 1
    if changed_rank and moved:
        stats["raw both"] += 1
    elif changed_rank:
        stats["raw ranks"] += 1
    else:
        stats["raw order"] += 1


def main():
    check_prices()
    original, stats = producer.trials, Counter()

    def run(b, op, states, totals):
        before, budget = stats["gates"], totals["candidate allowance"]
        ref = list(original(b, op, states, totals))
        got = list(measured(b, op, states, stats))
        visits = totals["candidate allowance"] - budget
        assert stats["gates"] - before <= visits * trial_limit(b, (7*b+1).bit_length())
        for (x, a, p), (y, c, q) in zip(got, ref, strict=True):
            assert (slots.least(x), a, p) == (slots.least(y), c, q)
            compare_raw(x, y, stats)
        stats["emissions"] += len(got)
        stats["groups"] += 1
        return got

    # Also replay the normalized script, ordered tables and linked program.
    with patch.object(producer, "trials", run):
        producer.main()
    assert all(stats[k] for k in ("edge", "drop", "join", "add", "unused scans", "failed scans"))
    assert stats["emissions"] == 2042 and stats["different raw rows"] == 520
    assert all(stats[k] for k in ("raw ranks", "raw order", "raw both"))
    assert sum(stats[k] for k in ("edge", "drop", "join")) == stats["gather rows"]
    assert stats["compression runs"] == stats["gather rows"]
    assert stats["compression gates"] == (stats["initial gates"]+stats["command gates"]
                                          + stats["update gates"])
    assert stats["rejected runs"] == stats["failed scans"]
    assert stats["rejected with retained edges"] > 0
    assert stats["gather rows"] - stats["unused scans"] == 1140
    print("Combined trial gates", stats)


if __name__ == "__main__":
    main()
