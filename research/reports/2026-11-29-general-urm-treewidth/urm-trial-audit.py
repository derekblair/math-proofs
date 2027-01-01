"""Exercise the trial circuits, including command generation and row routing.

Compare each ordered group after canonicalization. The Python reference
ranks just the live tokens. The reindexing circuit counts every bag slot.
Run both padded array order and the older Python order. The array replay
sorts only the reference extensions. Canonicalization and linking are shared.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("producer", Path(__file__).with_name("urm-producer-audit.py"))
producer = module_from_spec(spec)
spec.loader.exec_module(producer)
slots, load = producer.slots, producer.link.load
forest, projection, reindex, matching = map(load, ("forest", "projection", "reindex", "matching"))
gather, compression, table = map(load, ("gather", "compression", "table-scan"))
admission = table.admission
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


def admission_price(b, d, states):
    """Price one full padded test from dimensions alone, ignoring activity."""
    lengths = [len(edges) for _, edges in states]
    h = b+sum(lengths)+(len(states) == 1)
    # Count each masked comparison and addition, then equality, guard and AND.
    density = indices(0, h, d)+h*(2*(d+1)+1+2+1)
    # Each old comparison includes both activity bits. Each axis pays its guard.
    pair = 6*(d+1)+(6*d+2)+2
    sides = sum((b+m)*((b+m)*(pair+2+1)+2+1) for m in lengths)
    return density+sides+(1 if len(states) == 1 else 5*b+3)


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


def measured(b, op, states, stats, lex):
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
    if kind in ("add", "join"):
        right = states[1] if kind == "join" else None
        codes, price = admission.stream_codes(row, right, stats, compare_orders=lex)
        stats["gates"] += price
        # In array order each pop goes straight to its trial. Prepending
        # the successes implements a right fold in the generator's order.
        outputs = deque()
        if not lex:
            codes = reversed(admission.legacy_order(list(codes)[::-1], row, right, stats))
    if kind == "add":
        x = op[1]
        assert not old[x]
        for candidate in codes:
            # Keep the bag padding. The inserted pin precedes the old edges.
            pins = iter(candidate)
            code = [next(pins) if on else 0 for on in old]
            code[x] = next(pins)
            code.extend(pins)
            assert len(code) == b+m
            assert max(code) <= b+m+1
            numbers, charge = rank_fields(d, code, [1]*(b+m))
            bill(charge, indices(b, m, d))
            out = tuple((numbers[i], c) if i == x or old[i] else slots.OFF
                        for i, c in enumerate(covered))
            es = tuple((u, v, numbers[b+i], f) for i, (u, v, _, f) in enumerate(edges))
            outputs.appendleft(((out, es), 0, 1))
        yield row, 0, 1
        yield from outputs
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
        for code in codes:
            g = matching.score.Signed()
            pins = iter(code)
            ranks = [next(pins) if on else 0 for on in old]
            cover = [g.either(c, e) for c, (_, e) in zip(covered, right, strict=True)]
            words = [[g.xor(1-f, 1)]+wires(d, next(pins)) for _, _, _, f in edges+other]
            assert next(pins, None) is None
            out, charge = finish(b, private, old, old, ranks, cover, pairs, words, stats)
            bill(charge+g.count, costs(b, b+private, len(pairs), d)+len(pairs)+b)
            if out:
                outputs.appendleft((out[0], 0, out[1]))
        yield from outputs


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


def replay(lex):
    original, stats = producer.trials, Counter()

    def run(b, op, states, totals):
        before, budget = stats["gates"], totals["candidate allowance"]
        reads, writes = stats["reads"], stats["writes"]
        bank_reads = stats["bank reads"]
        child_reads, child_writes = stats["child reads"], stats["child writes"]
        fetches = stats["child fetches"]
        controls = stats["controls"]
        proposals, tests = stats["raw codes"], stats["admission gates"]
        ref = list(original(b, op, states, totals))
        for item, (y, c, q) in zip(measured(b, op, states, stats, lex), ref, strict=True):
            x, a, p = item
            assert (slots.least(x), a, p) == (slots.least(y), c, q)
            compare_raw(x, y, stats)
            stats["emissions"] += 1
            yield item
        visits = totals["candidate allowance"] - budget
        assert len(ref) <= visits
        d = (7*b+1).bit_length()
        assert stats["gates"] - before <= visits * (trial_limit(b, d)+admission.limit(b, d))
        bits = stats["reads"] - reads
        assert bits == stats["writes"] - writes
        bank_bits = stats["bank reads"]-bank_reads
        assert bank_bits <= visits*2*(7*b+2)*(d+1)
        assert 2*(bits-bank_bits) <= visits*(4*((7*b+1)*d+2)+4*(5*b+10*b*d))
        if op[0] in ("add", "join"):
            assert 0 < stats["controls"]-controls <= 7*visits
            count = stats["raw codes"]-proposals
            assert stats["admission gates"]-tests == count*admission_price(b, d, states)
            h = b+sum(len(es) for _, es in states)+(op[0] == "add")
            assert bank_bits == (count+1)*(d+1+h*(d+1))
            # Untagged fields, charged once regardless of the number of proposals.
            child_bits = sum(2*b+2*d*len(es)+len(es)+d*(b+len(es)) for _, es in states)
            assert stats["child fetches"] == fetches+1
            assert stats["child reads"]-child_reads == stats["child writes"]-child_writes == child_bits
            assert bits-child_bits-bank_bits <= 2*visits*((7*b+1)*d+2)
        else:
            assert stats["controls"] == controls
            assert stats["raw codes"] == proposals and stats["admission gates"] == tests
            assert bits == 0 and stats["child fetches"] == fetches
        stats["groups"] += 1
        stats["leaf groups"] += op[0] == "leaf"

    # Also replay the normalized script, ordered tables and linked program.
    with patch.object(producer, "trials", run):
        producer.main(table.TapeTables(stats))
    assert stats["left scans"] == 4
    assert stats["right scans"] == stats["left rows"] == 21
    assert stats["right rows"] == stats["join sweeps"] == 215
    assert stats["add rows"] == stats["insert sweeps"]
    assert 2*stats["edge rows"] == stats["edge"] and stats["drop rows"] == stats["drop"]
    assert stats["table rows"]-stats["left rows"] == stats["groups"]-stats["leaf groups"]
    assert stats["table markers"] == 2*(stats["table scans"]+stats["table rows"])
    assert stats["table scans"] == 133 and stats["table rows"] == 2164
    assert stats["subtree checks"] == 129
    assert stats["root stored"]+stats["right stored"] == 1983+215-2164
    assert stats["stores"] == 129 and stats["stored bits"] == 79774
    assert stats["boundaries"] == 2171 and stats["strict decreases"] == 59
    assert stats["table reads"] == stats["table writes"] == 2*85366
    assert stats["stack reads"] == stats["stack writes"] == 81499
    assert stats["stack tag gates"] == 40875 and stats["stack length gates"] == 3081260
    assert stats["stack gates"] == stats["stack tag gates"]+stats["stack length gates"] == 3122135
    assert stats["stack markers"]+stats["stack tags"] == 7894
    assert stats["stack controls"] == 7894+stats["stack carry tests"] == 81499+stats["emissions"]
    assert stats["insert hits"]+stats["insert misses"] == stats["emissions"]
    assert stats["insert hits"] == 59 and stats["insert misses"] == 1983
    assert stats["insert probes"] == (81978 if lex else 81990)
    assert stats["insert comparison gates"] == (7337904 if lex else 7339044)
    assert stats["insert width gates"] == (160079575 if lex else 160139055)
    assert stats["insert held bits"] == (4167727 if lex else 4169193)
    q = stats["stack reads"]-stats["stores"]-stats["emissions"]
    installed = stats["stored bits"]-stats["stores"]-stats["insert misses"]
    pairs = stats["insert paired bits"]
    assert stats["insert query bits"] == q == 79328 and installed == 77662
    assert pairs == (3627963 if lex else 3628527)
    assert stats["insert comparison gates"] == 2*pairs+stats["insert probes"]
    extra = 2*q+installed+2*pairs
    assert stats["insert reads"] == 2*stats["insert held bits"]+stats["insert misses"]+extra
    assert stats["insert writes"] == stats["insert reads"]+stats["stored bits"]
    assert stats["insert controls"] == (16704858 if lex else 16709856)
    assert stats["table markers"]+stats["table tags"] == 2*8329
    assert stats["table controls"] == 2*8329+stats["table carry tests"]
    assert stats["table controls"] == stats["table reads"]+2*stats["table rows"] == 175060
    assert stats["table tag gates"] == 85000 and stats["table length gates"] == 6451530
    assert stats["table gates"] == stats["table tag gates"]+stats["table length gates"] == 6536530
    assert stats["script reads"] == stats["script writes"] == 152043
    assert stats["script tree checks"] == 13
    assert stats["script payload reads"] == q
    assert stats["script dimensions"] == stats["stack tags"] == 5723
    assert stats["script framing"] == 18735
    assert stats["script carry tests"] == stats["stack carry tests"] == 75647
    assert stats["script counts"] == 2171 and stats["script groups"] == 6499
    assert stats["header reads"] == stats["header writes"] == stats["header tests"] == 8670
    assert stats["header moves"] == stats["header left"]+stats["header right"] == 17340
    assert stats["return reads"] == stats["return writes"] == stats["return steps"] == 258
    assert stats["return tests"] == 2*stats["stores"] == 258
    assert stats["return moves"] == stats["return left"]+stats["return right"] == 516
    assert stats["script controls"] == (stats["script framing"]+stats["script carry tests"]
                                        +stats["header tests"]+stats["return tests"]) == 103310
    assert stats["script gates"] == stats["stack gates"] == 3122135
    assert stats["waiting blocks"] == 4 and stats["waiting rows"] == 21
    assert stats["waiting reads"] == stats["waiting writes"] == 11785
    assert stats["waiting moves"] == stats["waiting scratch transfers"] == stats["waiting tests"] == 50
    assert stats["waiting work"] == 23720
    for name in ("controls", "gates", "rows"):
        charges = [stats[kind+" writer "+name] for kind in ("raw", "collection", "link")]
        assert len(set(charges)) == 1
        stats["writer "+name] = sum(charges)
    assert stats["writer rows"] == 3*stats["emissions"]
    assert stats["writer controls"] == 3*stats["stack tags"] == 17169
    assert stats["writer gates"] == 3*141865
    for name in ("reads", "writes", "controls"):
        stats["total "+name] = sum(stats[prefix+name] for prefix in
                                    ("", "table ", "stack ", "insert ", "script ", "writer "))
    # Both sets of pop tests are in script controls. Each tape has its own transfers.
    for name in ("reads", "writes"):
        stats["total "+name] += stats["header "+name]+stats["return "+name]
    assert stats["bank reads"] == stats["bank writes"] == 1352374
    assert stats["peak bank bits"] == 36
    assert stats["peak raw bits"] == 26 and stats["peak code bits"] == 209
    assert stats["reads"]+stats["table reads"] == 2512644
    assert stats["controls"]+stats["table controls"] == 133807+stats["table carry tests"]
    assert stats["total reads"] == (18584795 if lex else 18588855)
    assert stats["total writes"] == (18664569 if lex else 18668629)
    assert stats["total writes"]-stats["total reads"] == stats["stored bits"]
    stats["total traffic"] = (stats["total writes"]+stats["total reads"]
                              +stats["header moves"]+stats["return moves"])
    assert stats["total traffic"] == (37267220 if lex else 37275340)
    assert stats["total controls"] == (17201087 if lex else 17206085)
    # The operand meter is the other projection of the same traversal.
    stats["with waiting"] = stats["total traffic"]+stats["total controls"]+stats["waiting work"]
    assert stats["with waiting"] == (54492027 if lex else 54505145)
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
    assert stats["admitted"] == stats["add"] + stats["join"]
    assert stats["raw codes"] == 38541
    assert stats["disabled targets"] and stats["disabled pairs"]
    admission.check_controls(stats)
    assert stats["reads"] == stats["writes"] == 975112+stats["child reads"]+stats["bank reads"]
    assert stats["raw reads"] == 925763 + stats["raw codes"] + stats["insert sweeps"] + stats["join sweeps"]
    generation = stats["mask gates"] + stats["advance gates"]
    assert stats["reference bank gates"] == 34080
    assert stats["gates"] - generation - stats["admission gates"] == 40906753
    # The outer framedPrepare meter excludes the comparison and rendering
    # gates already assigned to the inner producer.
    stats["outer gates"] = (stats["gates"] + stats["insert width gates"]
                            + stats["stack gates"] + stats["table gates"] + stats["writer gates"]
                            + stats["script gates"])
    assert stats["outer gates"]-stats["script gates"] == (353440867 if lex else 353500347)
    assert stats["outer gates"] == (356563002 if lex else 356622482)
    print("Array order" if lex else "Legacy order", stats)
    return stats


def main():
    check_prices()
    legacy = replay(False)
    vertex = slots.vertex_details

    def ordered_vertex(row, x, add, stats, **kwargs):
        outcomes = iter(vertex(row, x, add, stats, **kwargs))
        if not add:
            yield from outcomes
            return
        yield next(outcomes)
        by_code = zip(admission.gap_codes(row), outcomes, strict=True)
        for _, out in sorted(by_code, key=lambda pair: pair[0]):
            yield out

    def ordered_join(left, right):
        return sorted(slots.mirror.all_codes(left, right))

    # Change the reference, leaving the measured odometer traversal in
    # native order through collection, register assembly and serialization.
    with patch.object(slots, "vertex_details", ordered_vertex), \
            patch.object(slots.mirror, "join_codes", ordered_join):
        lex = replay(True)
    # Only the order of insertion probes affects the collection charge.
    changed = {name for name in set(lex) | set(legacy) if lex[name] != legacy[name]}
    assert changed == {"insert "+k for k in ("probes", "comparison gates", "width gates", "markers", "tags",
                                            "reads", "writes", "controls", "held bits", "paired bits")} | {
        "outer gates", "total reads", "total writes", "total traffic", "total controls", "with waiting"}


if __name__ == "__main__":
    main()
