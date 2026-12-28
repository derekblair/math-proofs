"""Inspect the rank-loss and Program repairs in one fresh, plain Lean log.

Run separately from check.sh. With --all, use the complete set of axiom
queries in this checkout. This filter cannot establish build provenance,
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


def dossier():
    """The six early files query short names in their file's namespace."""
    names = set()
    for path in Path(__file__).resolve().parent.glob("*.lean"):
        for line in path.read_text().splitlines():
            if not line.lstrip().startswith("#print axioms"):
                continue
            _, _, name = line.split()
            if "." not in name:
                name = f"{path.stem}.{name}"
            if name in names:
                raise ValueError(f"duplicate query for {name}")
            names.add(name)
    if missing := set(REPAIRS) - names:
        raise ValueError(f"missing repair queries {sorted(missing)}")
    return names


def inspect(log, required=REPAIRS):
    if re.search(r"\bsorryAx\b|uses `sorry`|\b(?:admit|native_decide)\b", log):
        raise ValueError("placeholder reported")
    seen = {}
    for name, raw in REPORT.findall(log):
        values = {s.strip() for s in raw.split(",")} if raw else set()
        if values - ALLOWED:
            raise ValueError(f"{name} has unexpected dependencies {sorted(values - ALLOWED)}")
        if name in required:
            if name in seen:
                raise ValueError(f"duplicate report for {name}")
            seen[name] = values
    missing = set(required) - seen.keys()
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
    names = dossier()
    extra = sorted(names - set(REPAIRS))
    other = [f"'{n}' does not depend on any axioms" for n in extra]
    full = "\n".join([good, *other])
    inspect(full, names)
    for bad in (full.rsplit("\n", 1)[0], full + "\n" + other[0],
                full.replace(other[0], other[0] + " malformed"),
                full + "\nwarning: uses native_decide", full + "\nadmit"):
        try:
            inspect(bad, names)
        except ValueError:
            continue
        raise AssertionError("accepted invalid dossier fixture")
    print(f"Synthetic log tests passed ({len(names)} queries, 3 accepted, 11 rejected). "
          "No Lean evidence.")


if __name__ == "__main__":
    complete = len(sys.argv) == 3 and sys.argv[1] == "--all"
    if not complete and len(sys.argv) != 2:
        raise SystemExit("usage: python3 -B urm-repair-log.py [--all] LOG | --self-test")
    if sys.argv[1] == "--self-test":
        self_test()
    else:
        try:
            reports = inspect(Path(sys.argv[-1]).read_text(), dossier() if complete else REPAIRS)
        except ValueError as error:
            raise SystemExit(str(error)) from error
        for key in REPAIRS:
            print(key, sorted(reports[key]))
        print(f"Matched {len(reports)} required reports. Check build exit and kernel replay separately.")
