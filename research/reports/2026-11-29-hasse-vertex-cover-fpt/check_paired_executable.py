"""Check the paired controller with selected definitions or full imports.

Include the executable definitions verbatim, in dependency order, then
the complete proof text of HasseDispatchPaired. This checks the selected
declarations only. With --production use the real import closure and
audit all declarations plus each public sample proof in that closure.
Use --headline for the typed targets and --degree for sharpness.
"""
from argparse import ArgumentParser
from collections import Counter
from contextlib import redirect_stdout
from hashlib import sha256
from pathlib import Path
import re
from runpy import run_path
import sys

# Names of executable definitions, grouped by the production file defining
# them. The actual emission order comes from the repository's own graph.
SELECT = """
ActiveCensus packOne packCensus
PointDispatch dispatch
SignedOffsets signedDigit signedOffsets offsetShift
SlotFrames seedSlots saveSlots restoreSlots
SeededSolver initSlots
BankSweep bankSweep
RootCount rootCount
TupleFrames park recallTuple
ActiveFrames withActive
ActiveRoute flipped activeRoute
RootReturn releaseRoot
DimensionRoute nextCoordinate search rewind childRoute
PositiveSolver routed
Continuation tagCall returnLoop recursive
ScalarReturn recordStack deposit handlers
CellBank cellsOn
CellIndex cellIndex
SlotReturn dispatchSlot startSlots afterCell
ResumeOffsets advanceDigit checkDigit rejected skipRejected seekOffset
OffsetTraversal enterOffset resumeOffset startOffsets
ResumeShift openBlock closeBlock
InitialBank beginBank resumeBank
BankReturn bankHandlers
OffsetRank countDigit rankLoop offsetRank
SuccessorBlock emitBlock
OffsetRead fetchInitial
ReplaceBank peelBank replaceBank
SuccessorDivide finishCell
LevelLoop levelLoop
LevelCount negateTarget inspectCount copyActive startCount countLevels prepareLevels
DiscardBank discardWord discardBlock
LevelSolver finishLevels
CloseLevel releaseLevel closeLevel
SystemDet wire both clearTables
DotEntry accept powerWord entry
SystemOperands levelWord position finish
DotRead multiplicity originTable readOrigin
DotTerm weight term step
SystemCount addSlots measure
DotLoop sumSlots program
RecordBuild populate produce
BlockWindow exposeBlock restoreBlock
MarkColumn keepRank compareColumn markColumn
DotOffset atOffset
EmitPair appendFirst appendSecond dispatchWord emitPair
FindBlock checkRank retainTuple findStep findBlock
BlockDecode splitAddress decodeBlock decodeColumn
RowDecode rowSetup decodeRow
ReadIndices saveColumn readBoth readRight
IndexedCell withIndices
RowBranch rowCase
CellOperand extraCell borrow repay
DigitMatch sameBit matchBits
PopulationWord targetTable readTarget readDigit eraseRow targetDiff
ConvolutionWord activeEntry levelProduct convolutionTerm
OffsetMatch copyDigits directMatch shiftMatch
ScaledRow scaledCE scaledPC scaledBody scaledWord
CoefficientWord writeZero writeOne writeNeg writeWeight pcTest ordinaryPC
ConvolutionScan tryShift scanShifts sameSlot ordinaryCE
OrdinaryRow releaseDigits useSlot ordinaryWord
PairedRun pairedFlow pairedCell pairedFinish pairedRecursive pairedSample pairedReconstruction pairedInterpolation
PairedController roundWith controllerWith controllerEntry pairedBody pairedCode pairedMachine
InterpolationSite roundSite controllerSite pairedSite
"""
WANT = {'Hasse'+module: names for module, *names in map(str.split, SELECT.strip().splitlines())}
DECL = re.compile(r"^(?:private )?def ([\w.']+)\b")
SWEEP = "HasseCounting.Stack.SampleSweep"
REPORT = Path(__file__).resolve().parent
ROOTS = ["HasseDispatchHalt", "HasseStepIndex", "HasseStepMeter"]
DRIVER = run_path(str(REPORT / "check-machine.py"))


def pick(path, names):
    text = path.read_text()
    lines = text.splitlines(keepends=True)
    stack, blocks, collected = [], [], []
    for i, line in enumerate(lines):
        if line.startswith('namespace '):
            stack.append(line.split()[1])
            blocks.append(line.rstrip())
        elif line.startswith('end ') and stack and line.rstrip() == 'end ' + stack[-1]:
            stack.pop()
            blocks.append(line.rstrip())
        elif line.startswith('open '):
            blocks.append(line.rstrip())
        elif (match := DECL.match(line)) and match[1] in names:
            j = i+1
            while j < len(lines) and (lines[j].startswith((' ', '\t')) or not lines[j].strip()):
                j += 1
            body = ''.join(lines[i:j]).rstrip('\n')
            if not stack or not '.'.join(stack).startswith(SWEEP) or body not in text:
                raise ValueError((path, match[1], stack))
            blocks.append(f"\n-- {path.name}:{i+1}\n{body}\n")
            collected.append(match[1])
    if stack or Counter(collected) != Counter(names):
        raise ValueError((path, stack, collected, names))
    return '\n'.join(blocks)


def driver():
    with redirect_stdout(sys.stderr):
        paths, graph, requests = DRIVER["plan"]()
    have = DRIVER["dependency_closure"](graph, ROOTS)
    needed = DRIVER["dependency_closure"](graph, ["HasseDispatchPaired"]) - have
    if missing := set(WANT) - needed:
        raise ValueError(f"unexpected module selection: {sorted(missing)}")
    blocks = [*(f"import {root}" for root in ROOTS),
              "set_option maxRecDepth 12000", "set_option maxHeartbeats 5000000"]
    for path in paths:
        if path.stem in WANT:
            blocks.append(pick(path, WANT[path.stem]))
    proof = REPORT / "HasseDispatchPaired.lean"
    imports, body = proof.read_text().split("\n\n", 1)
    if set(imports.splitlines()) != {f"import {name}" for name in graph[proof.stem]}:
        raise ValueError("unexpected proof header")
    names = list(DRIVER["sweep_theorems"](DRIVER["source"](proof)))
    if not names or set(names) - set(requests):
        raise ValueError("missing proof requests")
    blocks += [body, "\n".join("#print axioms "+name for name in names)]
    source = "\n\n".join(blocks).rstrip() + "\n"
    print(f"{len(have)} imported modules. Selected {sum(map(len, WANT.values()))} "
          f"definitions from {len(WANT)} files. SHA-256 {sha256(source.encode()).hexdigest()}",
          file=sys.stderr)
    return source, names


def production(mode="production"):
    """Return the build order and combined audit for the unmodified imports."""
    with redirect_stdout(sys.stderr):
        paths, graph, requests = DRIVER["plan"]()
    if mode == "headline":
        roots = list(DRIVER["HEADLINES"])
        owners = DRIVER["dependency_closure"](graph, roots)
        source, names = DRIVER["headline_driver"](roots, owners)
        return [path for path in paths if path.stem in owners], source, names
    if mode == "degree":
        root = "HasseMachineDegree"
        targets = ("proper_machines", "oneEdge_lower", "paired_degree", "adaptive_degree")
    elif mode == "production":
        root = "HasseDispatchPaired"
        targets = ("pairedBody_eq", "pairedBody_runs", "pairedTrace",
                   "EmptyPaired.execution", "EmptyPaired.probe_iff")
    else:
        raise ValueError(mode)
    owners = DRIVER["dependency_closure"](graph, [root])
    files = [path for path in paths if path.stem in owners]
    names = sorted({name for path in files
                    for name in DRIVER["sweep_theorems"](DRIVER["source"](path))})
    required = {SWEEP+"."+n for n in targets}
    if not required <= set(names) <= set(requests):
        raise ValueError("missing production proof requests")
    head, _, body = DRIVER["audit_sections"](DRIVER["AUDIT"].read_text())
    modules = ",\n    ".join("`"+n for n in sorted(owners))
    source = "\n".join([f"import {root}", head+modules+body,
                        *("#print axioms "+n for n in names)])+"\n"
    return files, source, names


def check_production(log, files, names):
    if re.search("error:|warning:|sorryAx", log):
        raise ValueError("failed production log")
    DRIVER["check_audit"](log, names, {path.stem for path in files})


def check(log, names):
    if re.search("error:|warning:|sorryAx", log):
        raise ValueError("failed Lean log")
    used = DRIVER["check_named_axioms"](log, names)
    print(f"Checked {len(names)} empty-input results with axioms {sorted(used)}")


if __name__ == "__main__":
    parser = ArgumentParser()
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--production", dest="mode", action="store_const", const="production",
                       help="use the full paired imports")
    scope.add_argument("--headline", dest="mode", action="store_const", const="headline",
                       help="check the five headline roots and their target types")
    scope.add_argument("--degree", dest="mode", action="store_const", const="degree",
                       help="check the two sharpness results and all imports")
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--driver", action="store_true")
    action.add_argument("--check", type=Path)
    action.add_argument("--order", action="store_true", help="list production sources in build order")
    args = parser.parse_args()
    if args.mode or args.order:
        files, source, names = production(args.mode or "production")
    else:
        source, names = driver()
    if args.order:
        print(*files, sep="\n")
        sys.exit(0)
    if args.driver:
        sys.stdout.write(source)
    elif args.mode:
        check_production(args.check.read_text(), files, names)
    else:
        check(args.check.read_text(), names)
