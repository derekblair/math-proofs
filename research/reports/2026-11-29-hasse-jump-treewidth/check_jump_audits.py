"""Offline preflight for the three PR #196 audit sources.

Run python3 -B check_jump_audits.py with the pinned #194 commit in local Git.
This reads the working tree and Git objects only. It checks the current source
conventions (one plain import per line, ordinary quoted strings and nested
comments). It treats interpolated strings as literals, including their holes.
This lexical check cannot establish elaboration, generated declarations,
axiom dependencies, object freshness or kernel acceptance. Counts refer
to queued commands.
"""
import re
from collections import Counter
from functools import cache

from check_jump_star import AUDIT, PIN, REPORT, ROOT, STAR, git, plan


FOCUSED = "HasseJumpSolutionAudit"
FULL = "HasseJumpAudit"
MARKERS = re.compile(r"\b(?:sorry|sorryAx|admit|native_decide|unsafe|axiom)\b")
LITERAL = re.compile(r'--[^\n]*|"(?:[^"\\]|\\.)*"|"|/-', re.S)
COMMENT = re.compile(r"/-|-/")


def strip_text(code, mod):
    """Mask comments and strings while preserving line numbers and token gaps."""
    parts = []
    start = 0
    while match := LITERAL.search(code, start):
        parts.append(code[start:match.start()])
        end = match.end()
        if match[0] == '"':
            raise SystemExit(f"{mod}: unterminated string")
        if match[0] == "/-":
            depth = 1
            while depth:
                token = COMMENT.search(code, end)
                if not token:
                    raise SystemExit(f"{mod}: unterminated comment")
                depth += 1 if token[0] == "/-" else -1
                end = token.end()
        parts.append(" " + "\n" * code.count("\n", match.start(), end))
        start = end
    return "".join(parts) + code[start:]


@cache
def source(mod):
    path = "lean/" + mod.replace(".", "/") + ".lean"
    if mod.startswith(STAR):
        raw = git(ROOT, "show", f"{PIN}:{path}")
    elif mod.startswith("JumpStar"):
        raw = (REPORT / f"{mod}.lean").read_text()
    else:
        raw = (ROOT / path).read_text()
    code = strip_text(raw, mod)
    if hit := MARKERS.search(code):
        line = code.count("\n", 0, hit.start()) + 1
        raise SystemExit(f"{mod}:{line}: forbidden marker {hit[0]}")
    stack = []
    pairs = {")": "(", "]": "[", "}": "{", "⟩": "⟨"}
    for token in re.findall(r"[(){}\[\]⟨⟩]", code):
        if token in pairs:
            if not stack or stack.pop() != pairs[token]:
                raise SystemExit(f"{mod}: unmatched {token}")
        else:
            stack.append(token)
    if stack:
        raise SystemExit(f"{mod}: unclosed {stack[-1]}")
    return code


@cache
def imports(mod):
    result = []
    for line in source(mod).splitlines():
        if re.match(r"\s*(?:(?:public|private|meta|all)\s+)*import\b", line):
            plain = re.fullmatch(r"\s*import\s+([\w.]+)\s*", line)
            if not plain:
                raise SystemExit(f"{mod}: unsupported import {line!r}")
            dep = plain[1]
            if dep.startswith(("MathProofs.", "JumpStar")):
                result.append(dep)
    return result


def closure(root):
    active, seen = set(), set()

    def visit(mod):
        if mod in active:
            raise SystemExit(f"Cycle at {mod} from {root}")
        if mod not in seen:
            active.add(mod)
            for dep in imports(mod):
                visit(dep)
            active.remove(mod)
            seen.add(mod)

    visit(root)
    return seen - {root}


# Public endpoints for all 15 failed modules in the 0606bd543931 build log.
# Use the spelling in the audit (some names are in open namespaces). Private
# helpers are exercised through their callers. Only the compiler can check
# resolution, types and the proofs themselves.
REPAIR_QUERIES = {
    "AnnotationBase": ("HasseJump.Clique.Verifier.base_join",),
    "CliqueClauses": ("HasseJump.WeightedCNF.mem_clauses", "HasseJump.WeightedCNF.clauses_iff",
                      "HasseJump.WeightedCNF.pts_toFormula", "HasseJump.WeightedCNF.cliques_mem"),
    "CountSchedule": ("CountProgram.Builder.assembleFor_spec",),
    "SlotBinary": ("Machine.service_time", "Machine.indexed_time"),
    "AnchorQuery": ("HasseJump.AnchorOrder.query_spec",),
    "OrientFrames": ("Orientation.Displays.join", "Orientation.Displays.transform",
                     "Orientation.Displays.paint", "Orientation.Displays.outside_eq",
                     "Orientation.Displays.faces_eq"),
    "ThinInput": ("Thin.Grid.arc_iff",),
    "PacketDepth": ("HasseJump.Clique.Verifier.PacketDepth.eval_bound",),
    "SignedSpacing": ("HasseJump.Clique.Active.spacing",),
    "GridBlocks": ("HasseJump.Clique.Grid.col_coord", "HasseJump.Clique.Grid.cell_coord"),
    "ExpressionEmbed": ("HasseJump.Clique.Search.Parts.extend",),
    "GridScoreBuild": ("HasseJump.Clique.Grid.encode_quota",),
    "ExpressionLength": ("Search.Shortest.charge",),
    "BagCheck": ("Frontier.BagTree.homeBit_iff", "Frontier.BagTree.validBit_iff"),
    "ExpressionCutPlan": ("HasseJump.Clique.Search.Cuts.of_context",),
}


def check_repairs(deps, code):
    lines = {line.strip() for line in code.splitlines()}
    for stem, names in REPAIR_QUERIES.items():
        mod = f"MathProofs.HasseJump.{stem}"
        if mod not in deps:
            raise SystemExit(f"{FULL}: missing reported module {mod}")
        for name in names:
            for cmd in ("#check", "#print axioms"):
                if f"{cmd} {name}" not in lines:
                    raise SystemExit(f"{FULL}: missing {cmd} {name} for {mod}")
    count = sum(map(len, REPAIR_QUERIES.values()))
    print(f"  Failed snapshot coverage: {len(REPAIR_QUERIES)} modules, {count} paired queries queued")


def check(root, joint):
    deps = closure(root)
    code = source(root)
    if root == AUDIT:
        if deps != joint:
            raise SystemExit(f"Joint sources disagree with plan: {sorted(deps ^ joint)}")
    else:
        var = "modules" if root == FOCUSED else "mods"
        guard = re.findall(rf"\bif {var} != (\d+) \|\|", code)
        if guard != [str(len(deps))]:
            raise SystemExit(f"{root}: guard {guard} disagrees with {len(deps)} imports")
    if root == FULL:
        check_repairs(deps, code)
    families = Counter(m.split(".")[1] if m.startswith("MathProofs.") else "JumpStar"
                       for m in deps)
    counts = ", ".join(f"{k} {v}" for k, v in sorted(families.items()))
    print(f"{root}: {len(deps)} imports ({counts})")
    cmds = ("#print axioms", "example", "#eval show IO", "#eval show CoreM")
    nums = [len(re.findall(rf"^{cmd}\b", code, re.M)) for cmd in cmds]
    if nums[-1] != 1 or not nums[0]:
        raise SystemExit(f"{root}: expected one sweep and explicit axiom queries")
    print("  " + ", ".join(f"{cmd} {n}" for cmd, n in zip(cmds, nums)))
    return deps | {root}


def main():
    print(f"Static checks only. Companion #194 at {PIN}")
    _, joint = plan()
    seen = set()
    for root in (FOCUSED, AUDIT, FULL):
        seen.update(check(root, joint))
    print(f"{len(seen)} distinct sources including audit roots. "
          "Balanced delimiters, no cycles or forbidden markers. Lean unverified.")


if __name__ == "__main__":
    main()
