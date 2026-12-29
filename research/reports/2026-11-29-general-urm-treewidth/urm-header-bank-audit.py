"""Carry the allocator's source through the outline and the reverse bank.

Keep the header word after its width fork. Drive the existing controller
on the turned head itself. Compare both the bank and its charges with a
fresh-source run. Register and client scratch are separate observations.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("tapes", Path(__file__).with_name("urm-tag-tapes-audit.py"))
tapes = module_from_spec(spec)
spec.loader.exec_module(tapes)
bank, header = tapes.bank, tapes.header
preorder = bank.preorder


def prepare(q, bits, d, b, depth, dirty, compare, convert):
    """Give a normalized tree a complete header and a fresh execution."""
    f, h, u, g = ((1, 0)*d, (0, 1)*(q+1), (1,)*(d+3), (1, 0)*b) if dirty else ((),)*4
    packed = header.tag(q)+header.tag(b-1)+bytes(bits)
    (src, ticks, _, _), word = tapes.clock.converted(convert, packed, f, h, u, Counter())
    rest, param, _, _ = header.slot.split(*src, Counter())
    assert rest == bits and len(param.live) == b and ticks == (1,)*d
    free = bytes(src[0][:b][::-1])+bytes(src[1])
    out, tail, ref, machine = compare(bits, d, b, depth, Counter(), free, bytes(g))
    return word, len(u), free, out, tail, ref, machine


def replay(label, run, count, named):
    compare, convert, recover = preorder.compare, header.convert, bank.streamed.recover
    reverse = bank.reverse_bank
    observed, controls, generation = Counter(), Counter(), Counter()
    headers, allocators, nodes = [], [], []

    def store(bits, *args):
        if bits.index(0)+1 == len(bits):
            return convert(bits, *args)
        result, word = tapes.clock.converted(convert, bits, *args)
        assert named and not headers
        headers.append(word)
        return result

    def capture(bits, d, b, n, stats, f=b"", g=b""):
        assert not allocators and not g
        result = compare(bits, d, b, n, stats, f, g)
        allocators.append((bits, d, b, n, f, result))
        return result

    def tally(head, stats):
        old, stats["count_peak"] = stats["count_peak"], 0
        n = recover(head, stats)
        nodes.append((n, stats["count_peak"]))
        stats["count_peak"] = max(old, stats["count_peak"])
        return n

    def admit(column, q, m, s, ds, stats, free=(), spare=()):
        assert not free and not spare
        bits, d, b, n, l, result = allocators.pop()
        N, node = nodes.pop()
        assert N == n and column is result[3].column
        if named:
            word, u = headers.pop(), 0
            out, tail, ref, machine = result
            assert len(l) == b+q+1+2
        else:
            word, u, l, out, tail, ref, machine = prepare(
                q, bits, d, b, n, observed["files"] % 2, compare, convert)
            assert (out, tail, ref) == result[:3]
            assert header.snapshot(machine.column.src) == header.snapshot(column.src)
        assert bytes(tail) == ds
        x, y, w = ref["inputs"], len(out), word.cells()
        src = machine.src
        before = src.cells()
        live, stale = header.snapshot(src)
        vacant = bytes(bits[:x][::-1])+bytes(l)
        assert bytes(stale) == vacant[y:]
        prior = controls["retained"]
        actual = header.fine.fine(bytes(live), d, controls, source=src)
        for event, expected in zip(actual, header.fine.grouped(bytes(live), d, Counter()), strict=True):
            assert event == expected
        assert bytes(src.live) == ds and src.cells() == before
        scratch = controls["retained"]-prior
        assert 2*scratch <= 8+9*y+4*d
        old = tuple(src.free)
        assert bytes(old) == bytes(out[::-1])+vacant[y:] and len(old) == max(len(vacant), y)
        # Bank comparison starts with the same oriented bits on both runs.
        baseline = Counter()
        reference = bank.streamed.Column(d)
        reference.src = preorder.Head(*header.snapshot(column.src))
        answer = reverse(reference, q, m, s, ds, baseline)
        tags, pairs, retired = tapes.checked(word, q, d, generation)
        fresh = Counter()
        with patch.object(bank, "grouped_head", return_value=(tags, pairs)) as port:
            reused = reverse(column, q, m, s, bytes(src.live), fresh, old)
            port.assert_called_once_with(q, d, fresh)
        assert reused == answer and not tags.live
        for key in baseline.keys() | fresh.keys():
            if key not in ("five_peak", "bank_tape_peak", "dirty"):
                assert baseline[key] == fresh[key], key
        for key in ("five_peak", "bank_tape_peak"):
            assert fresh[key] == baseline[key]+len(old)
        # Header conversion, split and preorder have already charged
        # the binary word and the dense source. Count each just once.
        a = machine.peak+3*b+max(u, d)+w+3*d
        retained = machine.rev.cells()+machine.saved.cells()+machine.active.cells()+3*b+max(u, d)+3*d
        assert a == retained+w+before
        high = retained+node+sum(head.cells() for head in retired)+fresh["five_peak"]
        e = column.src.cells()
        assert high == a+node+5*d+2*d*pairs+len(ds)+e+(e if pairs else 0)
        assert high >= a+node+e
        observed.update(files=1, zero=not pairs, growth=y > len(vacant), old=len(old),
                        reused=w+before, dense=len(ds), reads=y)
        observed["saved_charge"] = generation["saved"]
        observed["peak"] = max(observed["peak"], high)
        # The five controller heads stay allocated at admission. The
        # moving input and its free side are already included in high.
        observed["with_controller"] = max(observed["with_controller"], high+scratch)
        observed["setup"] = max(observed["setup"], a)
        # Keep the original bank audit's aggregate convention for its report.
        for key, value in fresh.items():
            if key.endswith("_peak"):
                stats[key] = max(stats[key], value)
            else:
                stats[key] += value
        return reused

    with patch.object(preorder, "compare", capture), patch.object(header, "convert", store), \
            patch.object(bank.streamed, "recover", tally), patch.object(bank, "reverse_bank", admit):
        run()
    assert not headers and not nodes and not allocators
    assert observed["files"] == controls["cases"] == count
    assert observed["reads"] == controls["consumed"]
    print(label, observed, "Controller", controls, flush=True)


if __name__ == "__main__":
    replay("Normalized handoffs", bank.normalized, 166, False)
    replay("Fixture handoffs", lambda: bank.replay(False), 13, True)
    replay("Named handoffs", lambda: bank.replay(True), 9, True)
