"""Check nonempty sample setup and release on small Boolean stacks.

Stop at withActive (routed pairedRecursive), check every stack, supply a
result word at zero cost and resume. This tests no recursive solver.
"""
from functools import lru_cache

import check_flow as flow
from check_segments import unary_list, word
from check_width import primitive


def root_charge(h, n, W, t):
    """Include the nonempty dispatch test and the final unary point drain."""
    assert h > 0 and W > 0
    R = h + (h+1)**2
    return (9*W+20)*n + (10*W+27)*R + 20*h + t + 36


STAGES = {
    "ActiveCensus": "packOne packCensus",
    "SlotFrames": "seedSlots",
    "SeededSolver": "initSlots",
    "RootCount": "rootCount",
    "RootReturn": "releaseRoot",
}


@lru_cache(None)
def programs():
    """Read the stage wiring and delegate each elementary flow to check_flow.
    The sample bank adds indexed work registers and Lean's <| application.
    """
    defs = flow.definitions({**STAGES, "PointDispatch": "dispatch", "PairedRun": "pairedSample"})
    assert defs["dispatch"][1] == "Flow.test (emptyCode core) emptySolve (.seq packCensus p)"
    assert " ".join(defs["pairedSample"][1].split()) == (
        "dispatch (.seq initSlots (.seq rootCount (.seq (withActive (routed pairedRecursive)) releaseRoot)))")
    assert "def alu : Wiring Reg := ⟨a,b,c,d,e,f,g⟩" in flow.source("SampleSweep")
    alu = dict(zip(("lhs", "rhs", "out", "factor", "saved", "result", "quo"), "abcdefg", strict=True))
    stages = {name for group in STAGES.values() for name in group.split()}

    def stage(name):
        params, body, _ = defs[name]
        assert not params
        stream = flow.tokens(body)

        def arg():
            token = stream.pop()
            if token == "<":
                assert stream.pop() == "|"
                return call()
            if token == "(":
                value = call()
                assert stream.pop() == ")"
                return value
            if token in stages:
                return stage(token)
            return {"true": True, "false": False}.get(token, token)

        def call():
            op = stream.pop()
            if op == "work":
                return "work" + stream.pop()
            if op in (".seq", ".loop"):
                return op, arg(), arg()
            args = [arg() for _ in defs[op][0]]
            if op == "natWordFlow":
                assert args[0] == "alu"
                return flow.program(op, arguments=[alu, *args[1:]])
            return primitive(op, *args)

        result = call()
        assert not stream
        return result

    return [stage(name) for name in ("packCensus", "initSlots", "rootCount", "releaseRoot")]


def trial(h, counts, W, t, result):
    pack, initialize, count, release = programs()
    R, M, n = len(counts), 2*h+2, sum(counts)
    assert R == h + (h+1)**2

    def enc(value):
        return word(W, value % (1 << W))

    # Include a pending list and an existing record to detect clobbering.
    start = dict(core=[True]*h, size=[True]*n, pw=[True]*W, counts=unary_list(counts),
                 point=[True]*t, z=enc(t), idx=[True]*4, samples=unary_list([2, 1]),
                 tab=enc(t+1) + enc(3))
    start = {key: bits for key, bits in start.items() if bits}
    m = flow.Machine([], 100_000)
    m.stacks.update({key: bits[::-1] for key, bits in start.items()})
    assert m.issue(primitive("emptyCode", "core")) is False
    assert m.contents() == start and m.clock == 1

    m.run(pack)
    target = [bit for x in reversed(counts) for bit in enc(x)]
    packed = dict(start, work0=target)
    assert m.contents() == packed
    assert m.clock == 1 + 3*(n+R)+3 + n*(9*W+13) + R*(9*W+14) + 1

    before = m.clock
    m.run(initialize)
    seeded = dict(packed, work10=[True]*M, work4=unary_list([1]*M))
    assert m.contents() == seeded
    assert m.clock - before == 2*(3*h+3)+2 + (M*3+M+2)
    before = m.clock
    m.run(count)
    assert m.contents() == dict(seeded, work11=[True]*(R-1))
    assert m.clock - before == 4*n + 9*R + 3

    before = m.clock
    m.stacks["total"] = enc(result)[::-1]
    m.run(release)
    start.pop("point", None)
    assert m.contents() == dict(start, total=enc(result))
    assert m.clock - before == R*W+1 + ((M+M+1) + (M+1 + (R-1+1 + (t+1))))
    assert m.clock == root_charge(h, n, W, t)


def simulate():
    if not __debug__:
        raise RuntimeError("enable assertions")
    cases = 0
    for h in (1, 2, 3, 4):
        for extra in (0, 1, 2, 5):
            # Include trailing zeros and vary the last nonzero coordinate.
            for position in ((0, h, h*(h+1)) if extra else (0,)):
                counts = [1]*h + [0]*((h+1)**2)
                counts[h+position] = extra
                for W in (1, 2, 5, 11):
                    for t, result in [(0, 0), (2, 1), (7, -3)]:
                        trial(h, counts, W, t, result)
                        cases += 1
    return cases


if __name__ == "__main__":
    print(f"Checked {simulate()} nonempty root setups and releases with supplied return words.")
