"""Small-width execution of rootFlow to test the unit-census clock.

Read the Lean flows, specialize the two handlers and the active routing
closures, and fail on any attempted successor iteration. Use the signed
division time formula for a nonnegative numerator and divisor one.
"""
from functools import lru_cache
import re

import check_flow as flow
from check_grid_det import DetMachine
from check_interpolation import at, records
from check_lagrange import cost, reader
from check_segments import unary_list, word
from check_unit_clock import ISOLATED, unit_root


def definitions():
    stages = {
        "ActiveFrames": "withActive",
        "PositiveSolver": "routed",
        "DimensionRoute": "nextCoordinate search rewind childRoute",
        "Continuation": "tagCall returnLoop recursive",
        "RootSetup": "rootFlow",
        "PairedRun": "pairedRecursive pairedFinish",
        "SlotReturn": "dispatchSlot startSlots afterCell",
        "SlotFrames": "saveSlots restoreSlots",
        "TupleFrames": "park recallTuple",
        "SignedOffsets": "signedDigit signedOffsets offsetShift",
        "InitialBank": "beginBank resumeBank",
        "ResumeShift": "openBlock closeBlock",
        "ResumeOffsets": "advanceDigit checkDigit rejected skipRejected seekOffset",
        "OffsetTraversal": "enterOffset resumeOffset startOffsets",
        "BankSweep": "bankSweep",
        "OffsetSweep": "sumCode digitSum degreeTest bounded offsetSweep",
        "LevelCount": "copyActive startCount countLevels prepareLevels",
        "CloseLevel": "releaseLevel closeLevel",
        "DiscardBank": "discardWord discardBlock",
        "SuccessorDivide": "finishCell",
        "DotLoop": "sumSlots program",
        "DotTerm": "weight term step",
        "DotEntry": "accept powerWord entry",
        "DotRead": "multiplicity readOrigin",
        "GridLayout": "powEntry acceptEntry coreCheck decodeType decodeSlot divLoop outChecks emit",
        "Pairs": "binInto addInto mulInto",
    }
    defs = {}
    for module, names in stages.items():
        for name in names.split():
            (signature, body), = re.findall(
                rf"^def {name}\b([^\n]*?) :=(.*(?:\n  .*)*)", flow.source(module), re.M)
            body = body.strip()
            params = " ".join(re.findall(r"\(([\w' ]+) : ", signature)).split()
            defs[name] = params, body, name in ("rejected", "sumCode")
    for name, args in [("bitCode", "A B"), ("popWord", "I I' A B T"),
                       ("backStep", "I I' P Bt Out Bt' T"),
                       ("addStep", "I I' P Bt Out Bt' X T T' u"),
                       ("addTable", "I I' P Bt Out Bt' X T T' u")]:
        defs[name] = args.split(), reader["body"]("GridFilter", name)[1], name == "bitCode"
    active = reader["body"]("ActiveRoute", "activeRoute")[1].splitlines()
    for name, line in zip(("back", "undo"), active[:2], strict=True):
        prefix = f"let {name} := fun p => "
        assert line.strip().startswith(prefix)
        defs[name] = ["p"], line.strip()[len(prefix):], False
    defs["activeRoute"] = ["negative", "zero", "positive"], " ".join(active[2:]), False
    for name in ("divFlow", "signFlow"):
        defs[name] = ["u"] if name == "divFlow" else ["u", "p", "q"], "", False
    # Specialize function-valued arguments at the only two call sites.
    assert defs["pairedRecursive"][1] == "recursive (handlers (bankHandlers SystemTables.pairedFinish))"
    assert reader["body"]("ScalarReturn", "handlers")[1] == "Flow.seq (deposit cell) (next cell)"
    assert reader["body"]("BankReturn", "bankHandlers")[1] == "if cell then resumeBank finish else beginBank"
    assert reader["body"]("ScalarReturn", "recordStack")[1] == "if cell then work 25 else work 24"
    assert reader["body"]("ScalarReturn", "deposit")[1] == "popWord pw tmp total (recordStack cell) aux"
    defs["pairedRecursive"] = [], "recursive", False
    defs["recursive"] = [], defs["recursive"][1].replace("(returnLoop k)", "returnLoop"), False
    body = defs["returnLoop"][1].replace("(k true)", "cellReturn").replace("(k false)", "scalarReturn")
    defs["returnLoop"] = [], body, False
    defs["scalarReturn"] = [], ".seq (popWord pw tmp total work24 aux) beginBank", False
    defs["cellReturn"] = [], ".seq (popWord pw tmp total work25 aux) (resumeBank pairedFinish)", False
    constants = {"originTable": ("origin",)}
    assert reader["body"]("DotRead", "originTable")[1] == "⟨work 25,work 6,pw,work 7,work 8,base,source⟩"
    for module, name in [("SampleSweep", "alu"), ("ActiveRoute", "flipped"),
                         ("LevelCount", "negateTarget"), ("LevelCount", "inspectCount")]:
        fields = reader["body"](module, name)[1][1:-1].split(",")
        wiring = dict(zip("lhs rhs out factor saved result quo".split(), fields, strict=True))
        constants[name] = ("alu", lambda x, wire=wiring: wire[x.lstrip(".")])
    for key, (args, body, code) in defs.items():
        body = re.sub(r"\(work (\d+)\)", r"work\1", body)
        body = body.replace("work 2 else work 1", "work2 else work1")
        body = body.replace("(fun o => o != .gt)", "(· != .gt)").replace("Dot.program", "program")
        body = body.replace("(copyActive .b)", "(copyActive b)")
        defs[key] = args, body, code
    return defs, constants


@lru_cache(None)
def program():
    defs, constants = definitions()
    assert reader["body"]("LevelSolver", "finishLevels")[1] == "Flow.seq prepare (.seq (levelLoop kernel) close)"
    assert reader["body"]("LevelLoop", "levelLoop")[1].startswith(".loop (unitTop (work 36))")
    defs["finishLevels"] = ["prepare", "kernel", "close"], ".seq prepare (.seq (.loop (unitTop work36) kernel) close)", False
    constants["pairedCell"] = ("unexpectedSuccessor",)
    return flow.program("rootFlow", local_defs=defs, primitives={"signFlow", "divFlow"}, constants=constants)


class BankMachine(DetMachine):
    def run(self, tree):
        op = tree[0]
        if op == "signFlow":
            (_, wire), yes, no = tree[1:]
            src = self.stacks[wire(".lhs")]
            saved = self.stacks[wire(".saved")]
            assert src and not saved
            while (b := self.read(src)) is not None:
                saved.append(b)
            negative = saved[-1]
            while (b := self.read(saved)) is not None:
                src.append(b)
            self.run(yes if negative else no)
        elif op == "divFlow":
            _, wire = tree[1]
            x, y, z = (self.stacks[wire(k)] for k in (".lhs", ".rhs", ".out"))
            W = len(x)
            assert not z and not x[0] and y == [False]*(W-1)+[True]
            self.clock += 11*(W+1) + cost("Div.ticks", W, W)
            z.extend(x)
            x.clear()
            y.clear()
        elif op == "readFlow":
            assert tree[1] == ("origin",)
            self.record("work25", "work6", "pw", "source")
        elif op == "unexpectedSuccessor":
            raise AssertionError("unit census entered the successor loop")
        else:
            super().run(tree)


def trial(pop, W, t):
    h = 2
    m = BankMachine([], 50_000_000)
    root = dict(pw=[True]*W, core=[True]*h, size=[True]*sum(pop), counts=unary_list(pop),
                point=[True]*t, z=word(W, t), work4=unary_list([1]*6), work10=[True]*6,
                work11=[True]*10, work0=[bit for x in reversed(pop) for bit in word(W, x)])
    m.stacks.update({k: v[::-1] for k, v in root.items()})
    m.run(program())
    expected = at(records(h, pop), t)
    assert 0 <= expected < 2**(W-1)
    assert m.contents() == dict(root, total=word(W, expected))
    ticks = unit_root(h, W, pop)
    print(f"n={sum(pop)} W={W} t={t} numerator {expected} model {ticks} interpreter {m.clock}.", flush=True)
    assert ticks == m.clock


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for t in (2, 3, 4):
        trial((1, 1)+(0,)*9, 24, t)
    for W, points in [(32, [2]), (36, [3]), (40, [2, 3, 4, 5])]:
        for t in points:
            trial(ISOLATED, W, t)
