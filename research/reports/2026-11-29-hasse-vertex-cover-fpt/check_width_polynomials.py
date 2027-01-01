"""Check the width plan symbolically for n=0, n=1 and n=2+t, t natural.

This is a Python check of the parsed local code. It checks the guard
conditions on unary heights and the return labels of the three cycles.
It does not certify the Lean compiler embeddings or packed file layout.
"""
from check_flow import unary_labels
from check_lagrange import defs, reader
from check_steps import width_program
from check_width_packets import width_plan
from check_width_stream import decode

poly = reader["polynomial"]
M = 66283


def present(p):
    """Reject a sign or support decision that might depend on t."""
    assert all(c >= 0 for c in p.values())
    assert not p or p.get("", 0) > 0
    return bool(p)


def one_row(code, pc, heights, bands, cycle):
    state = list(heights)
    path = []
    for length, expected in bands:
        length = poly(length)
        assert present(length)
        tree, yes, no = code[pc]
        src, dst, extra = decode(tree)
        live = tuple(map(present, state))
        path.append((pc, live))
        if src >= 0 and not live[src]:
            assert length == poly(1) and expected == 5
            pc = no
            continue
        word = 1
        if src >= 0:
            # A self-loop on the first return must also consume
            # exactly the capacity chosen by the band's search.
            if cycle and pc == yes:
                assert length == state[src]
            state[src] = state[src] - length
            word = 7
        targets = [k for k in (dst, extra) if k >= 0]
        assert src not in targets and len(set(targets)) == len(targets)
        for k in targets:
            state[k] += length
            word = 5*word+4
        assert word == expected
        if length != poly(1):
            assert present(length-1) and src >= 0 and pc == yes
        pc = yes
    path.append((pc, tuple(map(present, state))))
    return pc, tuple(state), path


def verify(n, plan):
    if not __debug__:
        raise RuntimeError("enable assertions")
    code, _, pc, stop = unary_labels(("observe", "width", width_program()), "width")
    state = (n, poly(M)) + (poly(0),)*8
    ticks = poly(0)
    cycles = 0
    assert len(plan) == 12
    for count, bands in plan:
        count = poly(count)
        assert present(count)
        cycle = count != poly(1)
        target, first, path = one_row(code, pc, state, bands, cycle)
        if cycle:
            cycles += 1
            assert len(bands) == 5 and target == pc and present(count-1)
            assert all(label != pc for label, _ in path[1:-1])
            assert path[0][1] == path[-1][1]
            # Per-row changes are signed. Check the last source
            # and destination separately before using either.
            delta = [b+(-1)*a for a, b in zip(state, first, strict=True)]

            def shifted(i):
                return tuple(a+i*d for a, d in zip(state, delta, strict=True))

            last = shifted(count-1)
            again, end, tail = one_row(code, pc, last, bands, True)
            assert again == pc and tail == path and end == shifted(count)
            # Every intermediate height is affine in the row index.
            # Equal supports at both ends certify all empty reads.
            state = end
        else:
            state = first
        pc = target
        ticks += count*sum((poly(length) for length, _ in bands), poly(0))
    assert pc == stop and cycles == 3
    assert state == (n,)+(poly(0),)*5+(8*(M*(n+1))**3,)+(poly(0),)*3
    assert ticks == reader["evaluate"](defs, "Builder.finishCost", poly(M), n)
    return ticks


def cases():
    for n in (poly(0), poly(1), reader["var"]("t")+2):
        yield n, list(width_plan(M, n))


if __name__ == "__main__":
    for n, plan in cases():
        print("Labels", n, "bands", sum(len(row) for _, row in plan), "steps", verify(n, plan))
