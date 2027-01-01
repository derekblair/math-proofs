"""Count staged compatibility once per actual join pair.

Share the producer fixtures, row encoders, ranking trial generator and
assembly oracle. Compare the order and multiplicity of calls separately
against the full Cartesian products of the two postorder child tables.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


producer, code, masks = map(load, ("producer", "code", "emit-stage"))


def check_pair(b, states, stats):
    d = (7*b+1).bit_length()
    x, y = (tuple(code.write_child(b, d, row)) for row in states)
    timer, (a, u), left, p = masks.stage([1]*b, x)
    timer, (c, v), right, q = masks.stage(timer, y)
    assert timer == [1]*b and left+right+17*b <= len(x)+len(y)+33*b
    test = Counter()
    ok, gates = masks.emit.replay(a, c, u, v, test)
    data = [code.parse_child(b, len(row[1]), d, bits)
            for row, bits in zip(states, (x, y), strict=True)]
    assert tuple(row for _, row in data) == states
    meter = code.score.Signed()
    assert ok == code.compatible(meter, data[0][0], data[1][0])
    assert gates == meter.count == 5*b
    # Only a lower bound on the original charge is needed. Count the
    # compatibility gates and the final three gates for each proposal.
    pins = sum(a)+len(states[0][1])+len(states[1][1])
    visits = (pins+1)**pins
    floor = visits*(5*b+3)
    work = p+q+test["work"]
    assert work == 168*b+12 <= 34*floor
    stats.update(pairs=1, passes=ok, rejects=1-ok, visits=visits, work=work, floor=floor)
    return ok, visits


def audited(tree, b, v, s, m, stats, storage, original_produce, totals):
    calls, actual = [], Counter()
    original = producer.trials

    def trials(width, op, states, counts):
        if op[0] != "join":
            yield from original(width, op, states, counts)
            return
        calls.append(states)
        assert width == b
        ok, visits = check_pair(b, states, actual)
        start = counts["candidate allowance"]
        choices = original(width, op, states, counts)
        if ok:
            yield from choices
        else:
            assert not list(choices)
        assert counts["candidate allowance"]-start == visits

    with patch.object(producer, "trials", trials):
        tape, tables = original_produce(tree, b, v, s, m, stats, storage)

    rows = iter(tables)
    expected = []
    limit = (4*b+2)**(15*b+2)

    def visit(node):
        op, children = node
        built = [visit(child) for child in children]
        if op[0] == "join":
            xs, ys = built
            expected.extend(product(xs, ys))
            actual["joins"] += 1
        table = next(rows)
        assert len(table) <= limit
        return table

    visit(tree)
    assert next(rows, None) is None and calls == expected
    work = len(expected)*(168*b+12)
    assert work == actual["work"] <= 34*actual["floor"]
    assert work <= len(tables)*limit**2*(168*b+12)
    actual.update(inputs=1, nodes=len(tables), with_join=int(bool(actual["joins"])))
    totals.update(actual)
    return tape, tables


if __name__ == "__main__":
    original_produce, totals = producer.produce, Counter()
    with patch.object(producer, "produce", lambda *args: audited(*args, original_produce, totals)):
        producer.main()
    assert totals["rejects"] and totals["passes"] and totals["nodes"] == 129
    print("Staged compatibility through producer tables", totals)
