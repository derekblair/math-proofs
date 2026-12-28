"""Header-to-halt action frequencies for the paired program on zero labels.

Use the live tapes across the grid, width, sample and reconstruction stages.
Only the postconditions use independent values or clocks. This is a compressed
Python observation, with no claim of kernel verification or chronological
recovery from the histogram.
"""
from collections import Counter
from functools import lru_cache
from math import comb, factorial
import re

import check_flow as flow
from check_affine import checkpoints
from check_empty_clock import prices
from check_lagrange import reader
from check_paired_front import front, read_program, runs
from check_paired_samples import Literal, program, sweep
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


class LiteralReconstruction(Literal):
    """Issue each read, subtraction and signed product at small widths."""

    def run(self, tree):
        if tree[0] == "readFlow":
            code = read_program(tree[1])
            pc = ".next"
            while pc:
                pc = self.issue(code[pc])
        elif tree[0] == "subFlow":
            x, y, out, _, saved, _, _ = (self.stacks[k] for k in tree[1].values())
            carry = 1
            while (a := self.read(x)) is not None:
                carry, d = divmod(a+(not self.take(y))+carry, 2)
                self.put(saved, bool(d))
            while (d := self.read(saved)) is not None:
                self.put(out, d)
        else:
            super().run(tree)


def check_reconstruction():
    # Use 0 or 1 mod 4 terms so the unreduced final denominator is positive,
    # as in the full run. Include an internal gap in the mask.
    steps = 0
    for width, mask in [(4, "1"), (16, "1111"), (24, "110111"), (49, "11111111")]:
        literal = LiteralReconstruction([])
        literal.stacks.update(mask=[v == "1" for v in mask], grid=[True]*len(mask),
                              pw=[True]*width)
        literal.stacks[".work.wd"] = [True]*2
        m = Paired({k: runs(bits) for k, bits in literal.contents().items()})
        literal.run(program())
        sweep(m)
        literal.run(reconstruction())
        m.run(reconstruction())
        assert m.hist == Counter(literal.codes)
        assert literal.contents() == {".work.wd": [True]*2, ".work.out": [True, False]}
        assert {k: t for k, t in m.s.items() if t} == {
            k: runs(bits) for k, bits in literal.contents().items()}
        steps += literal.clock
    return steps


def inventory(hist, state):
    """Reconcile every push and successful read against the current tapes."""
    digits = [0]*5
    for word, n in hist.items():
        assert n > 0
        while word > 1:
            word, d = divmod(word, 5)
            digits[d] += n
        assert word == 1
    for b in (0, 1):
        current = sum(n for t in state.values() for bit, n in t if bit == b)
        # The original source contained a single false delimiter.
        assert digits[3+b]-digits[1+b] == current-(b == 0)
    return digits


def observe():
    hist, state, finish = front()
    m = Paired(state)
    m.hist = hist
    sweep(m)
    inventory(hist, m.s)
    yield 0, hist.copy()
    seq, setup, (seq2, outer, cleanup) = reconstruction()
    assert seq == seq2 == ".seq"
    m.run(setup)
    seq, (loop, test, term), restore = outer
    assert seq == ".seq" and loop == ".loop"
    i, den = 0, 1
    while m.issue(test):
        m.run(term)
        # Postconditions only. The partial sum of the first i weights
        # is 1 - (-1)^i binom(48,i), by Pascal's identity.
        den *= (-1)**i * factorial(i) * factorial(48-i)
        i += 1
        assert number(m.s["ad"]) == den
        assert number(m.s["an"]) == den * (1-(-1)**i * comb(48, i))
        inventory(hist, m.s)
        if i == 2:
            yield i, hist.copy()
    m.run(restore)
    assert i == 49 and number(m.s["an"]) == number(m.s["ad"]) > 0
    m.run(cleanup)
    hist.update(finish(m.s))
    inventory(hist, {".output": [(1, 1)]})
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
