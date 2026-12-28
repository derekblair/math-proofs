"""Header-to-halt action frequencies for the paired program on zero labels.

Use the live tapes across the grid, width, sample and reconstruction stages.
Only the postconditions use independent values or clocks. This is a compressed
Python observation, with no claim of kernel verification or chronological
recovery from the histogram.
"""
from functools import lru_cache
import re

import check_flow as flow
from check_affine import checkpoints
from check_empty_clock import prices
from check_lagrange import reader
from check_paired_front import front, read_program
from check_paired_samples import sweep
from check_paired_tape import Tapes, number


def wiring(name):
    body = reader["body"]("Lagrange", name)[1]
    return tuple(re.findall(r"\(l \.(\w+)\)", body))


@lru_cache(None)
def reconstruction():
    """Resolve Lag projections before using the Flow expression reader."""
    keys = "lhs rhs out factor saved result quo".split()
    names = {"l.u": dict(zip(keys, wiring("u"), strict=True)), "l.tb": wiring("tb")}
    definitions = {}
    for op, args in [("popWord", "I I' A B T"), ("bitCode", "A B")]:
        definitions[op] = (args.split(), reader["body"]("GridFilter", op)[1], op == "bitCode")
    for op in ("divFlow", "subFlow"):
        definitions[op] = (["u"], "", False)
    for op in ("pairMul", "pairAdd", "pairMove"):
        args, text = reader["body"]("Pairs", op)
        # Pass the two fields of each pair as separate stack arguments.
        args = re.findall(r"\(([\w' ]+) : ", args)
        expanded = [f"{k}.{field}" for group in args for k in group.split() for field in ("num", "den")
                    if k in ("a", "b", "o")]
        definitions[op] = ((["u"] if op != "pairMove" else []) + expanded + args[-1].split(), text, False)
    for op in ("setup", "oneWeight", "readPoint", "mulWeight", "readRecord", "addTerm",
               "outerStep", "inner", "outer", "innerStep", "finish", "setIndex", "cleanup", "lagrangeFlow"):
        args, text = reader["body"]("Lagrange", op if op == "lagrangeFlow" else "Lag."+op)
        params = " ".join(re.findall(r"\(([\w' ]+) : ", args)).split()
        assert params.pop(0) == "l"
        for key in ("left", "wt", "factor", "out", "acc"):
            pair = wiring(key)
            assert len(pair) == 2
            text = text.replace("l."+key+" ", " ".join("reg."+k for k in pair)+" ")
            names.update({"reg."+k: k for k in pair})
        for k in re.findall(r"\(l \.(\w+)\)", text):
            text = text.replace(f"(l .{k})", "reg."+k)
            names["reg."+k] = k
        text = text.replace("(l P)", "P").replace("(l i')", "i'")
        text = text.replace("(fun o => o != .eq)", "(· != .eq)")
        for k in ("kc", "c2", "pj"):
            names["."+k] = k
        text = text.replace("l.mulWeight", "(l.mulWeight)")
        definitions[op] = (params, text, False)
    return flow.program("lagrangeFlow", arguments=(".work.wd", ".work.out"),
                        local_defs=definitions, constants=names, primitives=("divFlow", "subFlow"),
                        extra={"Pairs": "binInto addInto subInto mulInto"})


class Paired(Tapes):
    def record(self, registers):
        code = read_program(registers)
        pc = ".next"
        while pc:
            tree = code[pc]
            n = 1
            if pc != ".next" and self.s[tree[1]]:
                n = self.s[tree[1]][0][1]
                if pc in (".skip", ".copy"):
                    second = tree[2][self.top(tree[1])]
                    assert second[0] == ".take"
                    n = min(n, self.s[second[1]][0][1])
            nxt = self.issue(tree, n)
            assert (n == 1 or nxt == pc) and (nxt or pc == ".emit")
            pc = nxt

    def run(self, tree):
        if tree[0] == "readFlow":
            self.record(tree[1])
        else:
            super().run(tree)


def observe():
    hist, state, finish = front()
    m = Paired(state)
    m.hist = hist
    sweep(m)
    yield 0, hist.copy()
    seq, setup, (seq2, outer, cleanup) = reconstruction()
    assert seq == seq2 == ".seq"
    m.run(setup)
    seq, (loop, test, term), restore = outer
    assert seq == ".seq" and loop == ".loop"
    i = 0
    while m.issue(test):
        m.run(term)
        i += 1
        if i == 2:
            yield i, hist.copy()
    m.run(restore)
    assert i == 49 and number(m.s["an"]) == number(m.s["ad"]) > 0
    m.run(cleanup)
    hist.update(finish(m.s))
    yield i, hist


def predictions(full):
    expected = {i: tick for i, tick, _, _ in checkpoints()}
    expected[49] = prices(0)[0]
    for i, hist in observe():
        assert all(n > 0 for n in hist.values())
        total = sum(hist.values())
        assert total == expected[i], (i, total, expected[i])
        words = " ".join(f"{z}*{hist[z]}" for z in sorted(hist))
        yield f"PairedActions n 0 terms {i} steps {total} words {words}."
        if i == 2 and not full:
            return


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for row in predictions(True):
        print(row, flush=True)
