"""Fold each field from the description into its own job stack.

Only the oracle parses lists. Compare both live stacks before the old job
loop drains them, then check the resulting register trace and program.
Normalization uses the producer's minimizer and the closed gate formula.
"""
from collections import Counter
from contextlib import redirect_stdout
from importlib.util import module_from_spec, spec_from_file_location
from io import StringIO
from itertools import product
from math import factorial
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("attach", Path(__file__).with_name("urm-attach-audit.py"))
attach = module_from_spec(spec)
spec.loader.exec_module(attach)
job = attach.job
stream, trial = job.stream, job.trial


def tap(k, width, tape, pos, counts):
    """Supply fixed lanes in order, with a possibly inconsistent countdown."""
    row = bytearray(k)
    ones = (1,)*len(width)
    lane = 0
    while True:
        width, carry, gates = trial.table.ripple(width, ones)
        counts["length gates"] += gates
        counts["carry tests"] += 1
        counts["controls"] += 1
        if not carry or pos == len(tape):
            return bytes(row), pos
        if lane < k:
            row[lane] = tape[pos]
        lane += 1
        pos += 1
        counts["reads"] += 1


def tap_cases():
    stats = Counter()
    for length in range(6):
        for bits in product(range(2), repeat=length):
            tape = bytes(bits)
            for n, k in product(range(8), repeat=2):
                word = tuple(trial.admission.wires(3, n))
                old, new = Counter(), Counter()
                prefix, end = trial.table.raw_fixed(word, tape, 0, old)
                row, pos = tap(k, word, tape, 0, new)
                assert row == prefix[:k].ljust(k, b"\0") and end == pos and old == new
                stats.update(cases=1, truncated=length < n, discarded=len(prefix) > k,
                             padded=len(prefix) < k)
    print("Port cases", stats)


def gates(b, n, m):
    """Canon.price for the whole candidate bank, independent of key contents."""
    w = max(7*b+1, b+n+m+1).bit_length()
    width = 2*b+m+(b+3*m)*w
    read = m*(b+n)*(4*w+2)+(b+m)**2*(6*w+2)
    test = 2*(2*b+m*(b+n)+m+(b+m)**2)+9
    rows = 2**(2*b+m)*(b+n)**(2*m)*(b+m+1)**(b+m)
    return read+rows*(read+factorial(n)*factorial(m)*(test+1)+3*width)


def postorder(parsed):
    for child in parsed[0]:
        yield from postorder(child)
    yield parsed


def assemble(api, writer, canonical, b, data, depth, suffix, stats):
    oracle, end, rest = api.parse(data, depth, b, writer.v, writer.s, writer.m)
    assert rest == suffix
    reference = postorder(trial.producer.normalize_script(oracle, b))
    codec = job.operand.Waiting(api, writer)
    pos, header, returns = 0, stream.HeaderTape(), stream.HeaderTape()
    raw, tags = Counter(), Counter()

    def supply(width, tape, start, counts):
        k = trial.admission.value(width)
        row, end = tap(k, width, tape, start, counts)
        assert end-start == k
        stats["row_ports"] += k
        return row, end

    def pull(n):
        nonlocal pos
        pos += n
        assert pos <= len(data)
        return data[pos-n:pos]

    def marks():
        """Shared unary stack, popping a mark before each nested field."""
        start = header.head
        header.push(0)
        while pull(1)[0]:
            header.push(1)
        while True:
            header.stats["tests"] += 1
            if not header.pop():
                assert header.head == start
                return
            yield None

    def close(children):
        nonlocal pos
        keys, code = bytearray(), bytearray([0])
        cost, meter = Counter(), Counter()
        for _ in marks():
            n, m, bits, pos = trial.table.raw_row(b, data, pos, raw)
            row = canonical(b, api.keys.decode_fields(b, n, m, bits))
            key = trial.producer.frames.output_row(row, api.keys.tag(row), tags)
            keys.append(0)
            for bit in key:
                keys.extend((bit, 1))
            cost.update(payloads=1, key_work=4+4*len(key), normalization=gates(b, n, m))

        def word(ref, op):
            code.extend(codec.encode(ref))
            code.extend((op & 1, op >> 1, 1))
            cost.update(words=1, word_work=8+2*codec.width)

        def seeds(refs):
            empty = True
            for _ in marks():
                edge, take = pull(2)
                label = list(pull(2*writer.v))
                assert edge or not (take or any(label))
                base = [1-edge, *pull(writer.s+writer.k)]
                seed = api.Source(base, label if edge else None)
                code.extend((0, 0, 1))
                for ref in refs:
                    word(ref, job.MUL)
                word(seed, job.SKIP if edge and not take else job.USE)
                cost.update(actions=1, place_work=6, seed_ports=2+len(label)+len(base)-1)
                meter["tests"] += 4
                empty = False
            meter["tests"] += 1
            cost["empty_groups"] += empty

        if not children:
            seeds(())
        else:
            if len(children) == 2:
                tape = attach.stage(children[1], codec, meter)
            for (_, _, ref), _ in zip(children[0], marks(), strict=True):
                left = codec.decode(codec.encode(ref))
                meter.update(tests=2, reads=codec.width)
                if len(children) == 1:
                    seeds((left,))
                else:
                    before = meter["matches"]
                    for right, _ in attach.scan(tape, marks(), codec, meter):
                        seeds((left, right))
                    assert meter["matches"]-before == len(children[1])
            meter["tests"] += 2
        assert cost["actions"] == cost["payloads"]

        # Independent list parse and original zipped bank. Its first pop
        # checks the two complete stacks, including the stop below the code.
        sub, payloads, groups = next(reference)
        assert len(sub) == len(children)
        assert cost["normalization"] == sum(gates(b, *api.keys.decode(b, k)[:2])
                                            for k in payloads)
        expected, jobs = Counter(), Counter()
        pairs = attach.deliver(payloads, children, groups, codec, expected, writer.stats)
        banks = []

        class Tape(stream.HeaderTape):
            def __init__(self, *args):
                super().__init__(*args)
                banks.append(self)

            def pop(self):
                if self is banks[1] and self.head == self.peak:
                    assert banks[0].cells == keys and self.cells == code
                return super().pop()

        with patch.object(stream, "HeaderTape", Tape):
            rows = job.execute(pairs, codec, writer, jobs)
        assert len(banks) == 2 and [t.cells for t in banks] == [keys, code]
        assert jobs["pairs"] == cost["payloads"] and jobs["words"] == cost["words"]
        pushed = 2+cost["key_work"]+cost["word_work"]+cost["place_work"]
        assert pushed == 2*(len(keys)+len(code)+jobs["pairs"]+jobs["words"])
        assert jobs["work"] == 7+22*jobs["pairs"]+11*jobs["chars"]+(17+4*codec.width)*jobs["words"]
        for kind in ("reads", "writes", "tests"):
            assert meter[kind] == expected[kind]
        stats.update(cost)
        stats.update(nodes=1, repeats=jobs["alt"], pushed=pushed, jobs=jobs["work"],
                     attachment=expected["work"])
        return rows

    with patch.object(trial.table, "raw_fixed", supply):
        root, steps = stream.traverse(lambda: pull(2), close, returns, codec)
    assert next(reference, None) is None and pos == end and data[pos:] == suffix
    assert steps == 2*depth
    returns.check(steps)
    codec.check(Counter())
    codec.tape.check(codec.stats["blocks"], codec.stats["rows"], codec.width)
    header.check(header.stats["tests"])
    initial = (api.radix.slots.OFF,)*b, ()
    i = writer.scan(api.keys.tag(initial), root)
    writer.pin(root[i][2] if i < len(root) else writer.off)
    stats.update(trees=1, description=pos, program=len(writer.tape), header=header.stats["tests"],
                 dimensions=raw["tags"], read_gates=raw["tag gates"]+raw["length gates"],
                 tag_gates=tags["gates"])
    ports = stats["row_ports"] + stats["seed_ports"]
    assert stats["description"] == 2*stats["nodes"]+stats["header"]+stats["dimensions"]+ports
    stats["delivery"] = stats["description"] + 2*ports
    assert stats["delivery"] <= 3*stats["description"]


def replay():
    run, link = trial.replay, stream.link_from_bits
    results = {}

    def order(lex):
        stats = Counter()

        def check(api, writer, canonical, b, data, depth, suffix, totals, encode, fetch):
            expected = job.trace(writer, lambda: link(api, writer, canonical, b, data, depth,
                                                      suffix, totals, encode, fetch))
            other = api.Writer(writer.edges, writer.s, writer.v, writer.h, Counter())
            actual = job.trace(other, lambda: assemble(api, other, canonical, b, data, depth,
                                                       suffix, stats))
            assert actual == expected and other.tape == writer.tape and other.events == writer.events
            assert other.clock == writer.clock and other.stats == writer.stats
            assert other.circuit.count == writer.circuit.count

        with patch.object(stream, "link_from_bits", check):
            old = run(lex)
        assert stats["description"] == old["script reads"] == 152043
        assert stats["read_gates"] == old["script gates"] == 3122135
        assert stats["tag_gates"] == old["link writer gates"] == 141865
        assert stats["header"] == old["header reads"] == 8670
        assert stats["repeats"] == old["insert hits"] == 59 and stats["empty_groups"] == 669
        assert stats["pushed"] == 6180188 and stats["normalization"] == 14070821698595396692
        assert (stats["trees"], stats["nodes"], stats["actions"]) == (13, 129, 2042)
        assert (stats["program"], stats["jobs"], stats["attachment"]) == (2535957, 12606929, 4094136)
        results["Array" if lex else "Gap"] = stats
        return old

    with patch.object(trial, "replay", order), redirect_stdout(StringIO()):
        trial.main()
    assert results["Array"] == results["Gap"]
    for name, stats in results.items():
        print(name, "fused fields", stats)


if __name__ == "__main__":
    tap_cases()
    replay()
