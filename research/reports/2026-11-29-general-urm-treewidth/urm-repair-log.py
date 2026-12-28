"""Inspect the rank-loss and Program repairs in one fresh, plain Lean log.

Run separately from check.sh. This filter cannot establish build provenance,
exit status, absence of other diagnostics, or kernel replay.
"""
from pathlib import Path
import re
import sys

ROOT = "URMForestLift.Reduction."
BITS = ROOT + "Summary.Bits."
REPAIRS = (
    BITS + "indexed_count",
    *(ROOT + "Output." + name for name in ("row_count", "entry_loss")),
    BITS + "RowJoin.combine_loss",
    BITS + "RowJoin.projected_mass",
    *(BITS + "Program." + name for name in (
        "sorted_attach", "instDecidableEqState", "enumerate", "enumeration",
        "solve", "solve_spec",
    )),
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(
    r"^'([^\n]+?)'\s+(?:does not depend on any axioms|"
    r"depends on axioms:\s*\[([^\[\]]*)\])[ \t]*$", re.M
)


def inspect(log):
    if re.search(r"\bsorryAx\b|uses `sorry`", log):
        raise ValueError("placeholder reported")
    seen = {}
    for name, raw in REPORT.findall(log):
        values = {s.strip() for s in raw.split(",")} if raw else set()
        if values - ALLOWED:
            raise ValueError(f"{name} has unexpected dependencies {sorted(values - ALLOWED)}")
        if name in REPAIRS:
            if name in seen:
                raise ValueError(f"duplicate report for {name}")
            seen[name] = values
    missing = set(REPAIRS) - seen.keys()
    if missing:
        raise ValueError(f"missing complete reports for {sorted(missing)}")
    return seen


def self_test():
    good = "\n".join(f"'{n}' depends on axioms: [propext,\n Classical.choice, Quot.sound]"
                     for n in REPAIRS)
    first = f"'{REPAIRS[0]}' does not depend on any axioms"
    inspect(good)
    inspect(good.replace(good.split("]\n")[0] + "]", first))
    for bad in (good.rsplit("\n", 1)[0], good + "\n" + first,
                good.replace("propext", "sorryAx", 1),
                good.replace("Quot.sound", "unexpected", 1),
                good.replace(REPAIRS[1], "Other.row_count"),
                good + "\nwarning: declaration uses `sorry`"):
        try:
            inspect(bad)
        except ValueError:
            continue
        raise AssertionError("accepted invalid fixture")
    print("Synthetic log tests passed (2 accepted, 6 rejected). No Lean evidence.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 -B urm-repair-log.py LOG | --self-test")
    if sys.argv[1] == "--self-test":
        self_test()
    else:
        try:
            reports = inspect(Path(sys.argv[1]).read_text())
        except ValueError as error:
            raise SystemExit(str(error)) from error
        for key in REPAIRS:
            print(key, sorted(reports[key]))
