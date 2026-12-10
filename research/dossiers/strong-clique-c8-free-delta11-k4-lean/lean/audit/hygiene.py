#!/usr/bin/env python3
"""Fail-closed source hygiene and complete coverage for the K4D11 dossier."""

from collections import Counter
import os
from pathlib import Path
import re
import sys


MODULE_COUNT = 105
AUDITS = {"audit/AuditAxioms.lean", "audit/AuditTypes.lean"}
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|axiom|opaque|partial|unsafe)\b|native_decide|"
    r"Lean\.ofReduce(?:Nat|Bool)|@\[\s*(?:csimp|extern)\b|"
    r"implemented_by|skipKernelTC"
)


def source_files(dossier: Path) -> list[Path]:
    """Require the exact manifest and both audits to cover every Lean source."""
    source_root = dossier / "lean"
    if not source_root.is_dir():
        raise ValueError(f"missing source directory: {source_root}")
    modules = (dossier / "tools/replay_modules.txt").read_text(encoding="utf-8").splitlines()
    if len(modules) != MODULE_COUNT or len(set(modules)) != MODULE_COUNT:
        raise ValueError(f"expected {MODULE_COUNT} unique modules, got {len(modules)} entries")
    if any(not re.fullmatch(r"K4D11\.[A-Za-z0-9_]+", module) for module in modules):
        raise ValueError("invalid module name in replay_modules.txt")
    expected = {module.replace(".", "/") + ".lean" for module in modules} | AUDITS

    def scan_error(error: OSError) -> None:
        raise error

    actual = set()
    for root, directories, filenames in os.walk(source_root, onerror=scan_error):
        # A skipped symlink directory could hide sources from the coverage census.
        for name in directories:
            if (Path(root) / name).is_symlink():
                raise ValueError(f"symlink source directory: {Path(root) / name}")
        for name in filenames:
            if name.endswith(".lean"):
                actual.add((Path(root) / name).relative_to(source_root).as_posix())
    if not actual or actual != expected:
        raise ValueError(
            f"incomplete source coverage ({len(actual)}/107 files); "
            f"missing={sorted(expected - actual)}, unexpected={sorted(actual - expected)}"
        )
    return [source_root / name for name in sorted(expected)]


def audit(dossier: Path) -> None:
    files = source_files(dossier)
    bad, options = [], []
    decide_count = 0
    decide_examples = Counter()
    for path in files:
        # Read every source strictly: unreadable or invalid text must never pass.
        text = path.read_text(encoding="utf-8")
        decide_count += len(re.findall(r"\bdecide\b", text))
        decide_examples.update(re.findall(r"\(by decide : [^)]*\)|by decide", text))
        for number, line in enumerate(text.splitlines(), 1):
            location = f"{path.relative_to(dossier)}:{number}:{line}"
            if not line.lstrip().startswith("--") and FORBIDDEN.search(line):
                bad.append(location)
            if line.startswith("set_option") and "unusedSectionVars" not in line:
                options.append(location)
    print(f"files: {len(files)} (105 modules + 2 audits)")
    if bad:
        raise ValueError("forbidden source constructs:\n" + "\n".join(bad))
    print(f"decide uses: {decide_count} occurrences")
    for example, count in decide_examples.most_common(20):
        print(f"{count:7d} {example}")
    print("set_option lines:")
    for line in sorted(set(options))[:200]:
        print("  " + line)
    print("HYGIENE PASS (107 files; 0 sorry/admit/native_decide/axiom/unsafe)")


def main() -> int:
    try:
        audit(Path(__file__).resolve().parents[2])
    except (OSError, UnicodeError, ValueError) as error:
        print(f"HYGIENE FAIL: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
