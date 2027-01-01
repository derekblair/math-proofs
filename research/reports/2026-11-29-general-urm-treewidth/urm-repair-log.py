"""Inspect the rank-loss and Program repairs in one fresh, plain Lean log.

Run separately from check.sh. Use --program on the prefix through
URMReachable, before RankCheck. With --all, use the complete set of axiom
queries in this checkout. With --through URMModule, require every query
in that module and its local URM imports, recursively. This filter cannot establish build provenance,
exit status, absence of other diagnostics, or kernel replay.
"""
from pathlib import Path
import re
import sys

ROOT = "URMForestLift.Reduction."
BITS = ROOT + "Summary.Bits."
REPAIRS = (
    BITS + "indexed_count",
    *(ROOT + "Output." + name for name in ("row_count", "resize_loss", "entry_loss")),
    BITS + "RowJoin.combine_loss",
    BITS + "RowJoin.projected_mass",
    BITS + "canonical_count",
    *(BITS + "Program.Radix.Circuit.Static.Forest.RankCheck." + name for name in (
        "trial_loss", "trial_mass", "recount_eq", "recount_join",
        "unary_loss", "recount_forget", "recount_edge", "recount_plan",
        "recount_histogram", "recount_digits", "recount_card", "recount_indices",
    )),
    *(BITS + "Program." + name for name in (
        "instDecidableEqState", "codeKey", "codeKey_injective",
        "codeOrder", "orderedAttach", "sorted_attach",
        "keyedAttach", "keyedAttach_ordered", "keyedAttach_spec", "enumerate_ordered", "enumerate_strict",
        "enumerate", "enumeration", "mem_enumerate", "nodup_enumerate",
        "insertCodes", "joinCodes", "introduce", "join", "compile", "solve", "solve_eval",
        "solve_histories", "solve_spec",
    )),
    "URMChoice.probe", "URMChoice.table", "URMChoice.eval", "URMChoice.histories", "URMChoice.table_exact",
    "URMChoice.rootResult", "URMChoice.history_readout", "URMChoice.readout",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
IMPORTED = "URMProgram imported dependency checks passed"
ERROR = re.compile(
    r"^[ \t]*(?:[^\n]*\.lean(?::\d+){0,2}:[ \t]*)?error(?:\([^\n)]*\))?:", re.M
)
# Recognize the start of a report independently of the complete body.
# Lean may include the source location and an info label in either order.
LOCATION = r"[^\n]*?\.lean(?::\d+){0,2}:[ \t]*"
HEADER = re.compile(
    rf"^[ \t]*(?:info:[ \t]*)?(?:{LOCATION})?(?:info:[ \t]*)?"
    r"'(\S+?)'(?=\s|$)\s*", re.M
)
VERB = re.compile(r"(?:does not depend|depends)\b")
BODY = re.compile(
    r"(?:does not depend on any axioms|"
    r"depends on axioms:\s*\[([^\[\]]*)\])[ \t]*$", re.M
)


def imports(target):
    """Local dossier sources are flat and have one import per line."""
    root = Path(__file__).resolve().parent
    pending = [target]
    paths = set()
    while pending:
        name = pending.pop()
        if not re.fullmatch(r"URM\w+", name):
            raise ValueError(f"invalid module name {name}")
        path = root / f"{name}.lean"
        if not path.is_file():
            raise ValueError(f"missing dossier module {name}")
        if path not in paths:
            paths.add(path)
            pending.extend(re.findall(r"^import (URM\w+)\b", path.read_text(), re.M))
    return paths


def queries(paths):
    """The six early files query short names in their file's namespace."""
    names = set()
    for path in paths:
        for line in path.read_text().splitlines():
            if not line.lstrip().startswith("#print axioms"):
                continue
            _, _, name = line.split()
            if "." not in name:
                name = f"{path.stem}.{name}"
            if name in names:
                raise ValueError(f"duplicate query for {name}")
            names.add(name)
    return names


def dossier():
    names = queries(Path(__file__).resolve().parent.glob("*.lean"))
    if missing := set(REPAIRS) - names:
        raise ValueError(f"missing repair queries {sorted(missing)}")
    return names


def inspect(log, required=REPAIRS):
    if error := ERROR.search(log):
        line = log[error.start():].partition("\n")[0]
        raise ValueError(f"error diagnostic: {line}")
    if re.search(r"\b(?:sorryAx|sorry|admit|native_decide)\b", log):
        raise ValueError("placeholder reported")
    seen = {}
    # A complete earlier report must not hide a malformed second one.
    for header in HEADER.finditer(log):
        name = header.group(1)
        # For queried declarations even a truncated second header matters.
        # Other quoted diagnostics are unrelated unless they start a report.
        if name not in required and not VERB.match(log, header.end()):
            continue
        body = BODY.match(log, header.end())
        if body is None:
            raise ValueError(f"malformed axiom report for {name}")
        raw = body.group(1)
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


def program(log):
    """Require both local reports and the check after importing the object."""
    source = Path(__file__).with_name("URMProgram.lean").read_text()
    names = set(re.findall(r"^#print axioms (\S+)$", source, re.M))
    names.update(("URMChoice.table_exact", "URMChoice.rootResult",
                  "URMChoice.history_readout", "URMChoice.readout"))
    expected = {n for n in REPAIRS if n.startswith((BITS + "Program.", "URMChoice."))
                and ".RankCheck." not in n}
    if missing := expected - names:
        raise ValueError(f"missing Program queries {sorted(missing)}")
    reports = inspect(log, names)
    marker = rf"^[ \t]*(?:info: )?(?:{LOCATION})?(?:info: )?{re.escape(IMPORTED)}[ \t]*$"
    if len(re.findall(marker, log, re.M)) != 1:
        raise ValueError("expected exactly one successful Program import check")
    return reports


def self_test():
    good = "\n".join(f"'{n}' depends on axioms: [propext,\n Classical.choice, Quot.sound]"
                     for n in REPAIRS)
    first = f"'{REPAIRS[0]}' does not depend on any axioms"
    names = dossier()
    extra = sorted(names - set(REPAIRS))
    other = [f"'{n}' does not depend on any axioms" for n in extra]
    full = "\n".join([good, *other])
    early = "\n".join(line for line in full.replace("\n Classical", " Classical").splitlines()
                      if ".RankCheck." not in line)
    prefix = early + "\nURMReachable.lean:4:0: info: " + IMPORTED
    program(prefix)
    subset = queries(imports("URMReachable"))
    assert set(program(prefix)) <= subset < names
    assert set(inspect(full, subset)) == subset
    bad_prefixes = [early, prefix + "\n" + IMPORTED, prefix + " (partial)",
                    prefix + "\nerror: build failed"]
    for leaf in ("enumerate", "enumeration", "solve", "solve_spec"):
        header = f"'{BITS}Program.{leaf}'"
        bad_prefixes.extend([prefix.replace(header, "'Other.missing'"),
                             prefix.replace(header + " depends on axioms: [",
                                            header + " depends on axioms: [sorryAx, ")])
    for log in bad_prefixes:
        try:
            program(log)
        except ValueError:
            continue
        raise AssertionError("accepted invalid Program prefix")
    valid = (
        (good, REPAIRS),
        ("'Other.example' is deprecated\n" + full, names),
        (good.replace(good.split("]\n")[0] + "]", first), REPAIRS),
        (full, names),
        ("info: URMRankLoss.lean:100:0: " + good, REPAIRS),
        ("URMRankLoss.lean:100:0: info: " + full, names),
        ("warning: sample error: in a comment\n  " + full.replace("axioms: [", "axioms:\n ["), names),
    )
    for log, required in valid:
        inspect(log, required)
    invalid = [
        (good.rsplit("\n", 1)[0], REPAIRS),
        (good + "\n" + first, REPAIRS),
        (good.replace("propext", "sorryAx", 1), REPAIRS),
        (good.replace("Quot.sound", "unexpected", 1), REPAIRS),
        (good.replace(REPAIRS[1], "Other.row_count"), REPAIRS),
        (good + "\nwarning: declaration uses `sorry`", REPAIRS),
        (full.rsplit("\n", 1)[0], names),
        (full + "\n" + other[0], names),
        (full.replace(other[0], other[0] + " malformed"), names),
        (full + "\nwarning: uses native_decide", names),
        (full + "\nadmit", names),
    ]
    for name in REPAIRS:
        invalid.append((good.replace(f"'{name}'", "'Other.missing'"), REPAIRS))
    for leaf in ("enumerate", "enumeration", "solve", "solve_spec"):
        report = f"'{BITS}Program.{leaf}' depends on axioms: ["
        assert good.count(report) == 1
        for log, required in ((good, REPAIRS), (full, names)):
            invalid.append((log.replace(report, report + "sorryAx, "), required))
    for suffix in (
        f"'{REPAIRS[0]}'",
        f"'{REPAIRS[0]}' depen",
        f"info: URMRankLoss.lean:100:0: '{REPAIRS[0]}' does not dep",
        f"'{REPAIRS[0]}' depends on axio",
        f"'{REPAIRS[0]}' does not depend on",
        f"info: '{REPAIRS[0]}' depends on axioms: [unexpected]",
        "URMRankLoss.lean:100:0: info: " + first,
        "info: URMRankLoss.lean:100:0: " + first,
        f"'{REPAIRS[0]}' depends on axioms: [unexpected",
        f"'{REPAIRS[0]}' depends on axioms: [extra] (incomplete)",
        "warning: declaration uses 'sorry'",
        "URMProgram.lean:123:4: error: instance synthesis failed",
        "URMProgram.lean:130:8: error(lean.synthInstanceFailed): failed",
        "error: build failed",
    ):
        invalid.extend([(good + "\n" + suffix, REPAIRS), (full + "\n" + suffix, names)])
    for log, required in invalid:
        try:
            inspect(log, required)
        except ValueError:
            continue
        raise AssertionError(f"accepted invalid fixture ending {log[-100:]!r}")
    print(f"Synthetic log tests passed ({len(names)} queries, "
          f"{len(valid)+1} accepted, {len(invalid)+len(bad_prefixes)} rejected). No Lean evidence.")


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) >= 3 else ""
    if len(sys.argv) == 4 and mode == "--through":
        try:
            paths = imports(sys.argv[2])
            log = Path(sys.argv[3]).read_text()
            if any(path.stem == "URMReachable" for path in paths):
                program(log)
            reports = inspect(log, queries(paths))
        except ValueError as error:
            raise SystemExit(str(error)) from error
        print(f"Matched {len(reports)} queries from {len(paths)} dossier modules through "
              f"{sys.argv[2]}. Check build exit and kernel replay separately.")
        raise SystemExit(0)
    if len(sys.argv) != 2 and not (len(sys.argv) == 3 and mode in ("--all", "--program")):
        raise SystemExit("usage: python3 -B urm-repair-log.py [--program|--all|--through URMModule] LOG | --self-test")
    if sys.argv[1] == "--self-test":
        self_test()
    else:
        try:
            log = Path(sys.argv[-1]).read_text()
            reports = program(log) if mode == "--program" else inspect(
                log, dossier() if mode == "--all" else REPAIRS)
        except ValueError as error:
            raise SystemExit(str(error)) from error
        for key in sorted(reports) if mode == "--program" else REPAIRS:
            print(key, sorted(reports[key]))
        print(f"Matched {len(reports)} required reports. Check build exit and kernel replay separately.")
