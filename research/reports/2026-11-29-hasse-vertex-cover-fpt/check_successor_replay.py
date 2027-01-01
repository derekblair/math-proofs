"""Exercise the parsed level loop, table writer and finish on small banks.
As in the unit replay, arithmetic calls have their own interpreters.
Summarize the two factorial determinant runs and signed division by
their formulas. Compare every final stack, including the caller suffixes.
"""
from functools import lru_cache
from pathlib import Path
import re

import check_flow as flow
from check_grid_det import det_ticks
from check_interpolation import entries, reference
from check_lagrange import reader
from check_segments import unary_list, word
from check_successor_clock import addresses, ordinary_matrix, successor
from check_unit_clock import cost, finish_ticks
from check_unit_replay import BankMachine, definitions


@lru_cache(None)
def program(entry="pairedFinish"):
    defs, constants = definitions()
    stages = {
        "PairedRun": "pairedCell pairedFlow", "LevelSolver": "finishLevels",
        "LevelLoop": "levelLoop", "SuccessorBlock": "emitBlock",
        "ReplaceBank": "peelBank replaceBank", "RecordBuild": "produce populate",
        "SystemCount": "measure addSlots", "GridLayout": "build",
        "SystemOperands": "finish position levelWord", "SystemDet": "clearTables",
        "EmitPair": "appendFirst appendSecond dispatchWord emitPair",
        "IndexedCell": "withIndices", "MarkColumn": "markColumn keepRank compareColumn",
        "OffsetRank": "offsetRank rankLoop countDigit",
        "ReadIndices": "readBoth readRight saveColumn", "RowDecode": "decodeRow rowSetup",
        "BlockDecode": "decodeBlock decodeColumn splitAddress",
        "FindBlock": "findBlock findStep checkRank retainTuple",
        "OrdinaryRow": "ordinaryWord useSlot releaseDigits", "RowBranch": "rowCase",
        "OffsetMatch": "directMatch shiftMatch copyDigits", "DigitMatch": "matchBits",
        "ConvolutionScan": "ordinaryCE sameSlot scanShifts tryShift",
        "CoefficientWord": "ordinaryPC pcTest writeZero writeOne writeNeg writeWeight",
        "CellOperand": "borrow repay extraCell", "DotOffset": "atOffset",
        "BlockWindow": "exposeBlock restoreBlock", "CellIndex": "cellIndex",
        "OffsetRead": "fetchInitial", "ScaledRow": "scaledWord scaledBody scaledCE scaledPC",
        "PopulationWord": "targetDiff readDigit readTarget eraseRow",
        "ConvolutionWord": "convolutionTerm activeEntry levelProduct",
        "Pairs": "negInto unInto subInto",
    }
    for module, names in stages.items():
        for name in names.split():
            (args, body), = re.findall(
                rf"^(?:private )?def {name}\b([^\n]*?) :=(.*(?:\n  .*)*)", flow.source(module), re.M)
            params = " ".join(re.findall(r"\(([\w' ]+) : ", args)).split()
            body = re.sub(r"\(work (\d+)\)", r"work\1", body.strip())
            body = body.replace("Flow.loop", ".loop").replace("Dot.", "")
            body = body.replace("(cellsOn false)", "cells").replace("borrow ", "borrowSlot ")
            defs["borrowSlot" if name == "borrow" else name] = params, body, False
    assert reader["body"]("PopulationWord", "targetTable")[1] == "⟨work 0,work 56,pw,work 6,work 7,base,den⟩"
    assert reader["body"]("CellBank", "cellsOn")[1] == (
        "⟨if other then work 26 else recordStack true,work 27,pw,work 28,work 29,work 30,total⟩")
    assert reader["body"]("SystemDet", "both")[1] == ".seq (Det.detFlow (wire false)) (Det.detFlow (wire true))"
    assert " ".join(reader["body"]("DigitMatch", "sameBit")[1].split()) == (
        ".take (work 62) fun x => .take (work 61) fun y => if x = y then "
        "if x.isSome then .jump true else .put (work 52) true (.jump false) "
        "else .put (work 52) false (.jump false)")
    constants.update(targetTable=("target",), cells=("bank",), both=("both",), sameBit=("sameBit",))
    defs["subFlow"] = ["u"], "", False
    defs["route"] = [], "childRoute pairedRecursive", False
    return flow.program(entry, local_defs=defs, constants=constants,
                        primitives={"subFlow", "divFlow", "signFlow"})


def signed(W, x):
    assert -2**(W-1) <= x < 2**(W-1)
    return word(W, x % (1 << W))


def value(bits):
    return sum(int(x) << i for i, x in enumerate(bits)) - (int(bits[-1]) << len(bits))


class LevelMachine(BankMachine):
    def issue(self, tree):
        if tree != ("sameBit",):
            return super().issue(tree)
        self.tick()
        x, y = (self.stacks[k].pop() if self.stacks[k] else None for k in ("work62", "work61"))
        if x == y and x is not None:
            return True
        self.stacks["work52"].append(x == y)
        return False

    def run(self, tree):
        op = tree[0]
        if op == "readFlow" and tree[1] == ("target",):
            self.record("work0", "work56", "pw", "den")
        elif op == "readFlow" and tree[1] == ("bank",):
            self.record("work25", "work27", "pw", "total")
        elif op == "subFlow":
            _, wire = tree[1]
            x, y, z, tmp = (self.stacks[wire(k)] for k in (".lhs", ".rhs", ".out", ".saved"))
            carry = 1
            while (bit := self.read(x)) is not None:
                carry, d = divmod(bit+(not y.pop())+carry, 2)
                tmp.append(bool(d))
            while (bit := self.read(tmp)) is not None:
                z.append(bit)
        elif op == "both":
            N, W = len(self.stacks["work40"]), len(self.stacks["pw"])
            for src, dst in [("work41", "den"), ("work42", "save")]:
                bits = self.stacks[src][::-1]
                assert len(bits) == N*N*W and not self.stacks[dst]
                data = [value(bits[i:i+W]) for i in range(0, len(bits), W)]
                d = reference["det"]([data[i::N] for i in range(N)])
                self.stacks[dst] = signed(W, int(d))[::-1]
                self.clock += det_ticks(N, W-1)
        elif op == "divFlow":
            _, wire = tree[1]
            x, y, z = (self.stacks[wire(k)] for k in (".lhs", ".rhs", ".out"))
            W = len(x)
            assert not z and len(y) == W
            q, rem = divmod(value(x[::-1]), value(y[::-1]))
            assert rem == 0
            self.clock += (11+2*x[0]+2*y[0])*(W+1)+cost("Div.ticks", W, W)
            z.extend(signed(W, q)[::-1])
            x.clear()
            y.clear()
        else:
            super().run(tree)


def trial(h, m, p, steps, W, t):
    M, r = len(m), len(p)
    D, B = entries(h)
    matrix = [[D[k][j]+t*B[k][j] for j in range(r+1)] for k in range(M)]

    def coefficient(a, mult):
        return int(reference["reference"](matrix, a, mult)) if min(a, default=0) >= 0 else 0

    def pack(xs):
        return [b for x in xs for b in signed(W, x)]

    cols, _ = addresses(M, r)
    bank = [coefficient(reference["sub"](p, a), reference["bump"](m, k)) for a, k in cols]
    answer = coefficient(p+(steps+1,), m)
    base = dict(pw=[True]*W, core=[True]*h, z=word(W, t), work4=unary_list(m),
                work10=[True]*M, work11=[True]*r, work0=pack(reversed(p)),
                work19=unary_list([3]), work20=pack([steps+1, -5]),
                work24=pack([-13]), work25=pack([7, -1]))
    start = dict(base, work24=pack([coefficient(p, m), -13]), work25=pack(bank+[7, -1]))
    machine = LevelMachine([], 10**100)
    machine.stacks.update({k: v[::-1] for k, v in start.items()})
    machine.run(program())
    assert machine.contents() == {k: v for k, v in dict(base, total=signed(W, answer)).items() if v}
    d = reference["det"](ordinary_matrix(h, m, r, t))
    assert d
    ticks = finish_ticks(h, W, m, p, steps, lambda *args: successor(*args, d < 0))
    print(f"M={M} r={r} steps={steps} t={t} W={W} det={d} value={answer} "
          f"model={ticks} interpreter={machine.clock}.", flush=True)
    assert ticks == machine.clock
    return ticks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    driver = Path(__file__).resolve().parents[3] / "lean/HasseCoverChecks.lean"
    for steps, answer in enumerate((24, 96, 320)):
        n = trial(1, (2,), (1,), steps, 12, 2)
        assert f"Positive.finishedFrame {steps} {answer} {n}" in driver.read_text()
    trial(1, (2,), (), 2, 16, 2)
    trial(1, (1, 2), (1,), 1, 20, 3)
    trial(2, (1, 1), (1, 1), 1, 40, 2)
