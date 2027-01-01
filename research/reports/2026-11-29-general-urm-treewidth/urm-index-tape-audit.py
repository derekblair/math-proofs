"""Replay linker insertions on a marked bit stack and the final root lookup.

The reference scan checks the comparison gates separately. The operand
used in each competition and every child table come from the tape.
"""
from collections import Counter
from contextlib import redirect_stdout
from functools import partial
from importlib.util import module_from_spec, spec_from_file_location
from io import StringIO
from itertools import product
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch


spec = spec_from_file_location("job", Path(__file__).with_name("urm-job-audit.py"))
job = module_from_spec(spec)
spec.loader.exec_module(job)


def charge(stats, reads, writes, tests, price):
    moves = reads+writes
    assert moves*2+tests == price
    stats.update(reads=reads, writes=writes, moves=moves, tests=tests, work=price)


def insert(tape, key, operand, codec, compete, stats):
    """The plain query is supplied by the job loop. The top is at the right."""
    query, held = bytearray(reversed(key)), bytearray()
    q, width = len(key), codec.width
    reads = writes = tests = probes = gates = price = 0
    while True:
        reads += 1
        tests += 1
        if not tape.pop():
            tape.append(0)
            held.append(1)
            writes += 2
            while query:
                held.append(1)
                held.append(query.pop())
                reads += 1
                writes += 2
                tests += 1
            tests += 1
            held.append(0)
            writes += 1
            for bit in codec.encode(operand):
                held.append(bit)
                writes += 1
            price += 21+17*q+7*width
            old, result = None, operand
            break

        probes += 1
        held.append(1)
        writes += 1
        saved, mismatch, u = bytearray(), 0, 0
        while True:
            tag = tape.pop()
            held.append(tag)
            reads += 1
            writes += 1
            tests += 1
            if not tag:
                break
            y = tape.pop()
            held.append(y)
            reads += 1
            writes += 1
            u += 1
            tests += 1
            if query:
                x = query.pop()
                saved.append(x)
                reads += 1
                writes += 1
                mismatch |= x ^ y
                gates += 2
            else:
                mismatch = 1
        tests += 1
        mismatch |= bool(query)
        p = len(saved)
        assert p == min(q, u)
        while saved:
            query.append(saved.pop())
            reads += 1
            writes += 1
            tests += 1
        tests += 1
        assert bytes(reversed(query)) == key
        gates += 1

        word = bytearray()
        for _ in range(width):
            word.append(tape.pop())
            reads += 1
        price += 9*(2*u+2)+9*p+2*u+5
        tests += 1
        if not mismatch:
            old = codec.decode(bytes(word))
            result = compete(operand, old)
            for bit in reversed(codec.encode(result)):
                tape.append(bit)
                writes += 1
            while query:
                query.pop()
                reads += 1
                tests += 1
            tests += 1
            price += 4*width+3*q+2
            break
        for bit in word:
            held.append(bit)
            writes += 1
        price += 9*width

    stats["scratch peak"] = max(stats["scratch peak"], len(held))
    while held:
        tape.append(held.pop())
        reads += 1
        writes += 1
        tests += 1
    tests += 1
    charge(stats, reads, writes, tests, price)
    stats.update(pairs=1, probes=probes, comparisons=gates, hits=int(old is not None),
                 insertions=price)
    return probes, gates, old, result


def drain(tape, codec, stats):
    rows = []
    reads = writes = tests = 0
    price = 3
    while True:
        reads += 1
        tests += 1
        if not tape.pop():
            break
        tmp, key = bytearray(), bytearray()
        while tape.pop():
            tmp.append(tape.pop())
            reads += 2
            writes += 1
            tests += 1
        reads += 1
        tests += 1
        while tmp:
            key.append(tmp.pop())
            reads += 1
            writes += 1
            tests += 1
        tests += 1
        word = bytearray()
        for _ in range(codec.width):
            word.append(tape.pop())
            reads += 1
        rows.append((bytes(reversed(key)), None, codec.decode(bytes(word))))
        price += 12*len(key)+7+2*codec.width
    charge(stats, reads, writes, tests, price)
    stats.update(drains=price, rows=len(rows))
    return rows


def encode(rows):
    """Independent specification for the synthetic inputs, in pop order."""
    def entry(k, x):
        return b"\1"+b"".join(bytes((1, y)) for y in k)+b"\0"+x

    return b"".join(entry(k, x) for k, x in rows)+b"\0"


def synthetic():
    """Include duplicate stored keys, strict prefixes, empty words and older tables."""
    keys = [bytes(xs) for n in range(3) for xs in product(range(2), repeat=n)]
    cases = 0
    for width in range(3):
        codec = SimpleNamespace(width=width, encode=bytes, decode=bytes)
        words = [bytes(xs) for xs in product(range(2), repeat=width)]

        def compete(x, y):
            return bytes(1 ^ a ^ b for a, b in zip(x, y, strict=True))

        for count in range(3):
            for ks, k, x in product(product(keys, repeat=count), keys, words):
                rows = [(a, words[i % len(words)]) for i, a in enumerate(ks)]
                outer = encode([(k, x)]) + k
                tape = bytearray(reversed(encode(rows)+outer))
                stats = Counter()
                probes, gates, old, _ = insert(tape, k, x, codec, compete, stats)
                stop = ks.index(k)+1 if k in ks else count
                assert probes == stop
                assert gates == sum(1+2*min(len(k), len(a)) for a in ks[:stop])
                if k in ks:
                    i = ks.index(k)
                    assert old == rows[i][1]
                    rows[i] = k, compete(x, old)
                else:
                    assert old is None
                    rows.append((k, x))
                assert bytes(reversed(tape)) == encode(rows)+outer
                assert drain(tape, codec, stats) == [(a, None, y) for a, y in rows]
                assert bytes(reversed(tape)) == outer
                assert drain(tape, codec, stats) == [(k, None, x)]
                assert bytes(reversed(tape)) == k
                cases += 1
    assert cases == 2793
    print("Independent insertion cases", cases)


def lookup(key, rows, off, stats):
    """Read plain keys from the final drain, with the operands supplied at fixed ports."""
    temp, query = bytearray(), bytearray()
    reads = writes = tests = gates = probes = 0
    for bit in key:
        temp.append(bit)
        writes += 1
        tests += 1
    tests += 1
    while temp:
        query.append(temp.pop())
        reads += 1
        writes += 1
        tests += 1
    tests += 1
    q = len(key)
    price = 8*q+2
    for tag, _, operand in rows:
        tests += 1
        probes += 1
        mismatch = 0
        for bit in tag:
            reads += 1
            tests += 2
            if query:
                x = query.pop()
                temp.append(x)
                reads += 1
                writes += 1
                gates += 2
                mismatch |= x ^ bit
            else:
                mismatch = 1
        tests += 2
        mismatch |= bool(query)
        assert len(temp) == min(q, len(tag))
        while temp:
            query.append(temp.pop())
            reads += 1
            writes += 1
            tests += 1
        tests += 1
        assert bytes(reversed(query)) == key
        price += 4*len(tag)+9*min(q, len(tag))+5
        gates += 1
        tests += 1
        if not mismatch:
            i, result = probes-1, operand
            stats["hits"] += 1
            break
    else:
        i, result = probes, off
        tests += 1
        price += 1
    while query:
        query.pop()
        reads += 1
        tests += 1
    tests += 1
    charge(stats, reads, writes, tests, price+3*q+1)
    stats.update(queries=1, probes=probes, comparisons=gates)
    return i, result


def synthetic_lookup():
    """Distinct positions expose first-hit errors even when the key is repeated."""
    keys = [bytes(xs) for n in range(3) for xs in product(range(2), repeat=n)]
    cases = 0
    for n in range(4):
        for ks, k in product(product(keys, repeat=n), keys):
            rows = iter((a, None, j) for j, a in enumerate(ks))
            stats = Counter()
            i, result = lookup(k, rows, -1, stats)
            assert i == (ks.index(k) if k in ks else n)
            assert result == (i if i < n else -1)
            seen = ks[:i+1]
            assert stats["probes"] == len(seen) and len(list(rows)) == n-len(seen)
            assert stats["comparisons"] == sum(1+2*min(len(k), len(a)) for a in seen)
            # Even dropping the fixed operand widths from the extent gives enough room.
            assert stats["work"] <= 11*len(k)+4+7*sum(2*len(a)+2 for a in ks)
            cases += 1
    assert cases == 2800
    print("Independent root queries", cases)


def execute(pairs, codec, writer, stats, *, meter, scan):
    """Run the paired prefix in reverse. The list scan is an oracle for one insertion."""
    start = meter["work"]
    pair_work = 0
    tape = bytearray([0])
    charge(meter, 0, 1, 0, 2)
    stats["nodes"] += 1
    meter["nodes"] += 1
    ref = []
    for key, refs, skip, x in reversed(list(pairs)):
        stats["pairs"] += 1
        pair_work += 22+11*len(key)+(17+4*codec.width)*(1+len(refs))
        if skip:
            x = writer.write("skip", x, x)
            stats["skip"] += 1
        for child in reversed(refs):
            x = writer.write("mul", child, x)
            stats["mul"] += 1

        before, cost = writer.stats["probes"], writer.stats["key gates"]
        i = scan(key, ref)
        probes, gates, old, result = insert(tape, key, x, codec,
                                           lambda a, b: writer.write("alt", a, b), meter)
        assert writer.stats["probes"]-before == probes
        assert writer.stats["key gates"]-cost == gates
        if i == len(ref):
            assert old is None and result == x
            ref.append((key, None, x))
        else:
            assert old == ref[i][2] and i+1 == probes
            ref[i] = key, None, result
            stats["alt"] += 1
        meter["table peak"] = max(meter["table peak"], len(tape))
        assert len(tape)-1 <= pair_work

    rows = drain(tape, codec, meter)
    assert not tape and rows == ref
    jobs = pair_work+7
    assert meter["work"]-start <= 15*jobs**2
    meter.update(jobs=jobs, allowance=15*jobs**2)
    return rows


def replay():
    # Keep the original job audit's independent linker, program and trace checks.
    run, assemble = job.trial.replay, job.assemble
    results = {}

    def order(lex):
        meter, root = Counter(), Counter()

        def visit(api, writer, b, parsed, stats):
            scan = writer.scan

            def final(key, rows):
                before, gates = writer.stats["probes"], writer.stats["key gates"]
                expected = scan(key, rows)
                seen, paid = root["probes"], root["comparisons"]
                i, result = lookup(key, iter(rows), writer.off, root)
                assert i == expected
                assert result == (rows[expected][2] if expected < len(rows) else writer.off)
                assert root["probes"]-seen == writer.stats["probes"]-before
                assert root["comparisons"]-paid == writer.stats["key gates"]-gates
                return i

            with patch.object(writer, "scan", final), \
                    patch.object(job, "execute", partial(execute, meter=meter, scan=scan)):
                return assemble(api, writer, b, parsed, stats)

        with patch.object(job, "assemble", visit):
            old = run(lex)
        assert (meter["nodes"], meter["pairs"], meter["hits"]) == (129, 2042, 59)
        assert meter["rows"] == meter["pairs"]-meter["hits"]
        assert meter["work"] == 2*meter["nodes"]+meter["insertions"]+meter["drains"]
        assert meter["jobs"] == 12606929 and root["queries"] == 13
        results["Array" if lex else "Gap"] = meter, root
        return old

    with patch.object(job.trial, "replay", order), redirect_stdout(StringIO()):
        job.replay()
    for name, (stats, root) in results.items():
        print(name, "insertion tape", stats)
        print(name, "root lookup", root)


if __name__ == "__main__":
    synthetic()
    synthetic_lookup()
    replay()
