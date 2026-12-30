"""Print the dependency order or scoped axiom audit for PR 182.

Run from lean/ as documented in VERIFY-182.md. No build artifacts are read.
The default covers the tranche 101 resume. The bank scopes cover the next
seven failures and the coupled scan, optionally including addressed heads.
The declaration audit itself is shared with the aggregate.
"""
import argparse
from pathlib import Path
import re

FAMILY = Path("MathProofs/DyadicRank")
TARGETS = """MomentLinkRun StoredPivotScan MomentScatter MomentTraceVC
MomentTwinValue ElasticBits SegmentRun ProjectionPass""".split()
HIT = """Emit Pack Read Column Price Sweep Matrix Layout Scan Transcript Budget
Width Batch Merge Factor Plan Strip Host Primes Rounds""".split()
REPAIRS = """CompactBoot CompactRead MomentPackedBoot MomentPackedPatch
MomentRediscoverPlan SlabNested SlabClaimFee""".split()
BANK = """Offsets Reload Price Step Scan Run Rows Feed Merge Project Plan Panel""".split()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["sources", "audit", "roots"])
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--snapshot", action="store_true", help="only the eight old targets")
    scope.add_argument("--bank", action="store_true", help="seven repairs and local cursor scan")
    scope.add_argument("--heads", action="store_true", help="bank scope plus addressed head supply")
    args = parser.parse_args()
    names = TARGETS + ([] if args.snapshot else ["StoredHit"+suffix for suffix in HIT])
    if args.bank or args.heads:
        suffixes = BANK + (["Heads", "Directed"] if args.heads else [])
        names = REPAIRS + ["StoredBank"+suffix for suffix in suffixes]
    audit = Path("DyadicRankAudit.lean").read_text()
    files = {}

    def visit(name):
        if name in files:
            return
        path = FAMILY / (name+".lean")
        source = path.read_text()
        if re.search(r"\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|implemented_by|extern|csimp)\b",
                     source):
            raise ValueError(f"Review source marker in {path}")
        for dep in re.findall(r"^import MathProofs\.DyadicRank\.(\w+)", source, re.M):
            visit(dep)
        files[name] = path

    for name in names:
        visit(name)
    if args.mode == "sources":
        print(*files.values(), sep="\n")
    elif args.mode == "roots":
        for name in names:
            print("MathProofs.DyadicRank."+name)
    else:
        print("import Lean.Util.CollectAxioms")
        for name in names:
            print("import MathProofs.DyadicRank."+name)
        for name in names:
            source = files[name].read_text()
            namespace = re.search(r"^namespace (.*)", source, re.M)[1]
            for thm in re.findall(r"^theorem (\S+)", source, re.M):
                query = f"#print axioms {namespace}.{thm}"
                if query+"\n" not in audit:
                    raise ValueError(f"Missing aggregate query for {namespace}.{thm}")
                print(query)
        footer = audit[audit.rindex("\nopen Lean\n"):]
        if len(re.findall(r"modules == \d+", footer)) != 1:
            raise ValueError("Check the aggregate scope guard")
        print(re.sub(r"modules == \d+", f"modules == {len(files)}", footer))


if __name__ == "__main__":
    main()
