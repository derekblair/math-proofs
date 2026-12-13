#!/usr/bin/env python3
"""Check exact, documented port diffs; no normalization, downloads or writes.

Origins are existing sibling dossiers pinned by SHA-256. The complete raw diffs
are the marked blocks in audit/PORT_DIFF_LOG.md. Split files are concatenated in
the declared order, retaining every byte; a separately checked per-target hash
table also binds every file boundary. A changed origin, missing/extra module,
target hash mismatch, or difference from a recorded diff is an error. This is a
provenance check, not a replacement for Lean compilation or mathematical review.
"""

import argparse
from dataclasses import dataclass
import difflib
import hashlib
from pathlib import Path
import re
import sys


@dataclass(frozen=True)
class Comparison:
    name: str
    origin: str  # Relative to research/dossiers/.
    revision: str
    sha256: str
    targets: tuple[str, ...]  # Relative to lean/KGen/.


CCKP = "strong-clique-cckp-lemma43-lean/lean/CCKP43/"
LD3 = "strong-clique-c6-free-large-delta-k3-lean/lean/LD3/"
PR188 = "16fdc5e096f7e113f6fc2012abe6251369236874"
PR204 = "1a12b93bb3a772478237e1d927dcb6c9d111f63f"
PR214 = "a5d888222c6ddeb0cfe29c46ae2f65b545d5c2df"
PR217 = "02d4320ace3c902a76e08867b5bbeca3aa5c463a"

COMPARISONS = (
    Comparison("cckp-defs", CCKP + "Defs.lean", PR188,
               "89be60916a0a4142e19f9d141c19a6d434d97cb2020d89881a3bb980eed2631c",
               ("CCKP43M/Defs_A.lean", "CCKP43M/Defs_B.lean")),
    Comparison("cckp-special", CCKP + "Special.lean", PR188,
               "458aec9d157c49de11fc1800a2a8513da7cc37a405d2b7ebfc8e1ea33f63eda8",
               ("CCKP43M/Special_A.lean", "CCKP43M/Special_B.lean")),
    Comparison("cckp-bipartite", CCKP + "BipartitePath.lean", PR188,
               "bbc14f3c876732c11bbec8cd6fcb393c718907098e0980720cb2f748fb597ae9",
               ("CCKP43M/BipartitePath.lean",)),
    Comparison("cckp-path", CCKP + "PathLemma.lean", PR188,
               "b2f45aa84277ca812af481d7a1f4c705b032039dc8c4b65c9285cbaec0d31306",
               ("CCKP43M/PathLemma_A.lean", "CCKP43M/PathLemma_B.lean")),
    Comparison("cckp-claims44-45", CCKP + "Claims44_45.lean", PR188,
               "8e82f386f13257ea8fd662db04f50750ab9843c0afd3d77d314d9df708c625e4",
               ("CCKP43M/Claims44_Helpers.lean", "CCKP43M/Claim44.lean", "CCKP43M/Claim45.lean")),
    Comparison("cckp-claim46", CCKP + "Claim46_Main.lean", PR188,
               "7f8108c55bb7ef48d360130a47fded7ce31f0960d09fbba3a75b7446522ed96c",
               ("CCKP43M/Claim46_Sub1.lean", "CCKP43M/Claim46_Sub2.lean", "CCKP43M/Main.lean")),
    Comparison("kgen-defs", LD3 + "Defs.lean", PR204,
               "99c39cec3f4980e93eca2eb9636024ab1a7d707e94ebb95cd375d1d23f9037b1",
               ("Defs.lean",)),
    Comparison("tutte-berge-easy", LD3 + "TutteBergeEasy.lean", PR204,
               "41d91cd3e6c9f17c9ca21a7066cc6d497e0d28a4018cf4559bc53ef97ef411a1",
               ("TutteBergeEasy.lean",)),
    Comparison("tutte-berge", LD3 + "TutteBerge.lean", PR204,
               "b34494ddc5b250b0ba039740ed30b90453ca0d8db696aeb0a5512167c7c38180",
               ("TutteBerge.lean",)),
    # These two are antecedent comparisons, not claims of an unchanged copy.
    Comparison("hairy-k-from-pr214", "strong-clique-c6-free-delta7-k3-lean/lean/LD7/Sanity.lean", PR214,
               "5ce7eb42b06007910e609a0f1e343ec9cc62378843ece2652f66d049ab9eaa97",
               ("Sanity_HairyK.lean",)),
    Comparison("hairy-k-vs-pr217", "strong-clique-c6-free-delta6-k3-sat-lean/lean/D6/HairyK5_D6_Core.lean", PR217,
               "d4ea7446b2b16789dffa02765da4d5fa4a1b8abf858cc8722cd5d36eb497610c",
               ("Sanity_HairyK.lean",)),
)

# These are the new general-k development, not claimed copies of k=3 files.
NEW_MODULES = frozenset({
    "CycleInterp_Main.lean", "CycleInterp_Perm.lean", "HamAvg.lean",
    "LargeD_Step3.lean", "Main.lean", "SmallD_Bounds.lean", "SmallD_Closure.lean",
    "SmallD_Forest.lean", "SmallD_PermLift.lean", "SmallD_Realize.lean",
    "SmallD_Refute.lean", "SmallD_T0Bounds.lean", "Stability.lean",
    "StabilityUnique.lean", "Step5Bipartite.lean", "UnifiedAccounting.lean",
})


def raw_diff(comparison: Comparison, dossier: Path) -> str:
    origin = (dossier.parent / comparison.origin).read_bytes()
    actual_hash = hashlib.sha256(origin).hexdigest()
    if actual_hash != comparison.sha256:
        raise ValueError(f"{comparison.name}: origin hash mismatch: {actual_hash}")
    target = b"".join((dossier / "lean/KGen" / p).read_bytes() for p in comparison.targets)
    # diff_bytes preserves CRs, whitespace and UTF-8 exactly. Explicit missing-
    # newline markers prevent a trailing-newline edit from escaping the check.
    lines = difflib.diff_bytes(
        difflib.unified_diff, origin.splitlines(keepends=True), target.splitlines(keepends=True),
        fromfile=(comparison.revision + ":research/dossiers/" + comparison.origin).encode(),
        tofile=(" + ".join("lean/KGen/" + p for p in comparison.targets)).encode(),
        n=0,
    )
    return b"".join(line if line.endswith(b"\n") else line + b"\n\\ No newline at end of file\n"
                    for line in lines).decode("utf-8")


def recorded_diffs(log: str) -> dict[str, str]:
    pattern = re.compile(
        r"<!-- PORT-DIFF-BEGIN ([a-z0-9-]+) -->\n```diff\n(.*?)```\n"
        r"<!-- PORT-DIFF-END \1 -->", re.DOTALL)
    pairs = pattern.findall(log)
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate PORT-DIFF block")
    expected = {c.name for c in COMPARISONS}
    if set(result) != expected:
        raise ValueError(f"PORT-DIFF block inventory mismatch: missing={sorted(expected - set(result))}, "
                         f"extra={sorted(set(result) - expected)}")
    if log.count("<!-- PORT-DIFF-BEGIN ") != len(pairs) or log.count("<!-- PORT-DIFF-END ") != len(pairs):
        raise ValueError("malformed PORT-DIFF block")
    return result


def recorded_target_hashes(log: str, expected: set[str]) -> dict[str, str]:
    begin, end = "<!-- TARGET-SHA256-BEGIN -->\n", "<!-- TARGET-SHA256-END -->"
    if log.count(begin) != 1 or log.count(end) != 1:
        raise ValueError("missing or duplicate target SHA-256 table")
    table = log.split(begin, 1)[1].split(end, 1)[0]
    lines = table.splitlines()
    if lines[:2] != ["| KGen file | SHA-256 |", "|---|---|"]:
        raise ValueError("malformed target SHA-256 table header")
    result = {}
    for line in lines[2:]:
        match = re.fullmatch(r"\| `([^`]+)` \| `([0-9a-f]{64})` \|", line)
        if match is None or match[1] in result:
            raise ValueError("malformed or duplicate target SHA-256 row")
        result[match[1]] = match[2]
    if set(result) != expected:
        raise ValueError("target SHA-256 inventory mismatch")
    return result


def check(dossier: Path, print_diffs: bool = False) -> int:
    covered = {p for c in COMPARISONS for p in c.targets}
    if covered & NEW_MODULES:
        raise ValueError("overlapping port/new-module inventory")
    actual = {str(p.relative_to(dossier / "lean/KGen"))
              for p in (dossier / "lean/KGen").rglob("*.lean")}
    expected = covered | NEW_MODULES
    if actual != expected:
        raise ValueError(f"module inventory mismatch: missing={sorted(expected - actual)}, "
                         f"extra={sorted(actual - expected)}")
    log = (dossier / "audit/PORT_DIFF_LOG.md").read_bytes().decode("utf-8")
    recorded = recorded_diffs(log)
    target_hashes = recorded_target_hashes(log, covered)
    for name, expected_hash in target_hashes.items():
        digest = hashlib.sha256((dossier / "lean/KGen" / name).read_bytes()).hexdigest()
        if digest != expected_hash:
            raise ValueError(f"{name}: target hash mismatch: {digest}")
    print(f"OK target SHA-256: {len(target_hashes)}/{len(covered)} exact files")
    failed = False
    for comparison in COMPARISONS:
        diff = raw_diff(comparison, dossier)
        if print_diffs:
            print(diff, end="")
        if diff != recorded[comparison.name]:
            failed = True
            print(f"FAIL {comparison.name}: undocumented raw diff", file=sys.stderr)
            sys.stderr.writelines(difflib.unified_diff(
                recorded[comparison.name].splitlines(keepends=True), diff.splitlines(keepends=True),
                fromfile="recorded-diff", tofile="observed-diff"))
        else:
            print(f"OK {comparison.name}: {len(diff.splitlines())} raw diff lines")
    if failed:
        return 1
    print(f"PORT DIFF PASS: {len(COMPARISONS)} comparisons; {len(covered)} covered modules "
          f"(16 direct ports, 1 generalization); {len(NEW_MODULES)} new modules inventoried; "
          f"{len(actual)} total")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dossier", type=Path, default=Path(__file__).resolve().parents[1],
                        help="dossier root (default: this script's parent dossier)")
    parser.add_argument("--print-diffs", action="store_true", help="also print freshly computed raw diffs")
    args = parser.parse_args()
    try:
        return check(args.dossier.resolve(), args.print_diffs)
    except (OSError, UnicodeError, ValueError) as error:
        print(f"PORT DIFF FAIL: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
