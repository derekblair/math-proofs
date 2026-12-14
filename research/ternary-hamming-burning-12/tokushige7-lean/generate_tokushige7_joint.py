#!/usr/bin/env python3
"""Generate the Lean hybrid certificates for Tokushige's problem at k = 7 (PR #296).

The 2,444 residual profiles of `Tokushige7Walk.residual7` fall into 32 block shapes. For a
shape, the sum of the eleven one-colour window bounds exceeds a third of the mass (so the
one-colour certificate of `generate_tokushige7.py` fails), but it helps to bound some of the
windows by the *joint* distribution of two colours instead: the joint distribution of a block
counts the differences of colours 0 and 1 together (`TokushigeJoint.distJ`), and a packed block
is `enc (2 ^ 24) (distJ m h)`.

For each shape the generator writes a `JointCert` (`TokushigeJointCheck`): the sorted block
sizes, the groups of equal sizes, a split `split` (1 to 5), the joint window bounds of the
narrow windows `r < split`, the depth of the shard tasks, and the one-colour `Cert` whose
window bounds cover the wide windows `r >= split` (three times each, once per colour). The
split is the smallest one whose total bound is below the mass. Lean checks everything:

* `jointCertOK` checks the cheap facts and the one-colour certificate (its pruned window
  check, `PackedWindows.windowsOK`);
* the joint bounds are checked by cutting the enumeration of all products of bank elements
  into shard tasks (`TokushigeJoint.JTask`): every task's leaves are compared with the joint
  bounds of the `split` narrow windows in one `decide`.

A wrong bound makes the build fail; it cannot make it prove anything false.

    python3 generate_tokushige7_joint.py <repo>/lean            # all modules
    python3 generate_tokushige7_joint.py <repo>/lean --shapes 31 0
    python3 generate_tokushige7_joint.py --plan                 # splits and tasks per shape
"""
from __future__ import annotations

import argparse
import importlib.util
import sys
from functools import lru_cache
from math import comb, prod
from pathlib import Path

sys.set_int_max_str_digits(100000)

W = 24                      # bit width of the packing base
B = 1 << 24                 # every coefficient of a product is below 2 ^ 20
N = 22                      # the length of the words
DATA = Path(__file__).resolve().parent / "joint"
CHUNK_LEAVES = 4000         # leaves per kernel evaluation
MAX_TASK_LEAVES = 6000      # choose the shard depth so that no task has more leaves
NRESIDUAL = 2444


def load_one_colour():
    """`generate_tokushige7.py`, the one-colour certificates (its directory is not a package)."""
    path = Path(__file__).resolve().parent / "generate_tokushige7.py"
    spec = importlib.util.spec_from_file_location("generate_tokushige7", path)
    module = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(module)
    return module


# ---------------------------------------------------------------- joint blocks


def comps(p: int) -> list[tuple[int, int, int]]:
    return [(a, b, p - a - b) for a in range(p + 1) for b in range(p - a + 1)]


def multi(h: tuple[int, int, int]) -> int:
    a, b, c = h
    return comb(a + b + c, a) * comb(b + c, b)


def balanced_of(s: int) -> list[tuple[int, int, int]]:
    q, r = divmod(s, 3)
    if r == 0:
        return [(q, q, q)]
    if r == 1:
        return [(q + 1, q, q), (q, q + 1, q), (q, q, q + 1)]
    return [(q + 1, q + 1, q), (q + 1, q, q + 1), (q, q + 1, q + 1)]


def tau(s: int) -> int:
    q, r = divmod(s, 3)
    return multi((q + (r > 0), q + (r > 1), q))


def dist(m: tuple[int, int, int], h: tuple[int, int, int]) -> list[int]:
    """Joint distribution of the differences of colours 0 and 1: coefficient 23 * x + y."""
    p = sum(h)
    out = [0] * (24 * p + 1)
    for x in comps(h[0]):
        if any(x[i] > m[i] for i in range(3)):
            continue
        for y in comps(h[1]):
            z = tuple(m[i] - x[i] - y[i] for i in range(3))
            if min(z) < 0:
                continue
            code = 23 * (x[0] + y[1] + z[2]) + x[1] + y[2] + z[0]
            out[code] += multi(x) * multi(y) * multi(z)
    return out


def enc(d: list[int]) -> int:
    return sum(v * B ** i for i, v in enumerate(d))


@lru_cache(maxsize=None)
def bank(s: int) -> tuple[int, ...]:
    return tuple(sorted({enc(dist(m, h)) for m in balanced_of(s) for h in comps(s)}))


def bad(lo: int, hi: int, x: int, y: int, z: int) -> int:
    """`TernaryBands.bad lo hi x y z`: 1 if one of the three counts misses `[lo, hi]`."""
    return 0 if (lo <= x <= hi and lo <= y <= hi and lo <= z <= hi) else 1


def win_w(r: int) -> list[int]:
    """The window weights over the 529 final codes (`TokushigeJoint.winW`), with the truncated
    subtraction `22 - x - y` of Lean for the third count."""
    return [bad(max(0, 8 - (r + 4)), 7 + (r + 4), c // 23, c % 23, max(0, 22 - c // 23 - c % 23))
            for c in range(529)]


def rstar(g: list[int]) -> int:
    return enc(list(reversed(g)))


# ---------------------------------------------------------------- shapes


class Shape:
    """One block shape with its joint bounds, its one-colour certificate and its shard plan."""

    def __init__(self, k: int, shape: list[int], joint_bounds: list[int], one_colour):
        self.k = k
        self.shape = shape
        self.joint_bounds = joint_bounds
        self.mass = prod(tau(s) for s in shape)
        self.desc, self.steps, self.marg_bounds, mass, self.mults, self.wevals = (
            one_colour.certificate(shape))
        assert mass == self.mass
        self.split = None
        for r0 in range(0, 12):
            total = (sum(joint_bounds[:r0]) + 3 * sum(self.marg_bounds[r0:]))
            if total < self.mass:
                self.split, self.total = r0, total
                break
        if self.split is None:
            raise SystemExit(f"shape {shape}: no split brings the bound below the mass")
        assert 3 * sum(self.marg_bounds) >= self.mass, "one-colour certificate would do"
        self.groups = groups_of(shape)
        self.depth, self.ntasks, self.max_leaves, self.per_chunk = plan(self.groups)
        self.nchunks = (self.ntasks + self.per_chunk - 1) // self.per_chunk

    @property
    def name(self) -> str:
        return "_".join(map(str, self.shape))


def shape_rows() -> list[tuple[list[int], list[int]]]:
    rows = []
    for line in (DATA / "joint-bounds32.tsv").read_text().splitlines():
        shape, _leaves, _mass, _bound, bounds = line.split("\t")
        rows.append(([int(x) for x in shape.split(",")], [int(x) for x in bounds.split(",")]))
    return rows


def groups_of(shape: list[int]) -> list[tuple[int, int]]:
    groups: list[list[int]] = []
    for s in shape:
        if groups and groups[-1][0] == s:
            groups[-1][1] += 1
        else:
            groups.append([s, 1])
    return [(s, c) for s, c in groups]


# ---------------------------------------------------------------- tasks


def branches(t):
    """The tasks obtained by one further selection (`TokushigeJoint.JTask.branches`)."""
    banks, prev, q, groups = t
    if banks:
        b, bs = banks[0], banks[1:]
        return [(bs, x, q * x, groups) for x in b if prev <= x]
    if not groups:
        return [t]
    count, bank_ = groups[0]
    gs = groups[1:]
    if count == 0:
        return [((), prev, q, gs)]
    return [(tuple([bank_] * (count - 1)), x, q * x, gs) for x in bank_]


@lru_cache(maxsize=None)
def leaves_count(banks, prev, groups) -> int:
    """The number of leaves of a task (`JTask.leaves`); the product `q` does not matter."""
    if banks:
        b, bs = banks[0], banks[1:]
        return sum(leaves_count(bs, x, groups) for x in b if prev <= x)
    if not groups:
        return 1
    count, bank_ = groups[0]
    gs = groups[1:]
    if count == 0:
        return leaves_count((), prev, gs)
    return sum(leaves_count(tuple([bank_] * (count - 1)), x, gs) for x in bank_)


def start(groups):
    return ((), 0, 1, tuple(groups))


def task_shards(depth: int, t) -> list:
    cur = [t]
    for _ in range(depth):
        cur = [u for s in cur for u in branches(s)]
    return cur


def plan(groups: list[tuple[int, int]]) -> tuple[int, int, int, int]:
    """Shard depth, tasks at that depth, the most leaves of a task, the tasks per chunk."""
    banks = tuple((c, bank(s)) for s, c in groups)
    depth = 0
    while True:
        tasks = task_shards(depth, start(banks))
        maxleaves = max(leaves_count(t[0], t[1], t[3]) for t in tasks)
        if maxleaves <= MAX_TASK_LEAVES or depth >= sum(c for c, _ in groups):
            break
        depth += 1
    per_chunk = max(1, CHUNK_LEAVES // maxleaves)
    return depth, len(tasks), maxleaves, per_chunk


# ---------------------------------------------------------------- Lean text


def lean_list(xs) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def header(import_name: str, description: str, extra_imports: tuple[str, ...] = ()) -> str:
    return "".join(f"import Mathproofs.Combinatorics.{i}\n" for i in extra_imports) + f"""import Mathproofs.Combinatorics.{import_name}

/-!
{description}

Generated by research/ternary-hamming-burning-12/tokushige7-lean/generate_tokushige7_joint.py.
-/

namespace Tokushige7

open TokushigeJoint TokushigeJointCheck TokushigeJointBlocks

"""


def write(path: Path, text: str) -> None:
    path.write_text(text)
    print(f"wrote {path} ({path.stat().st_size} bytes)")


def generate_kernels(root: Path) -> None:
    out = [header("TernaryTokushigeJointCheck",
                  "# The packed reversed window weights for the k = 7 certificates")]
    out.append("/-- The eleven packed reversed weight vectors `RstarOf JB (winW r)`. -/\n")
    out.append("def winKernels : List Nat :=\n")
    for r in range(11):
        k = rstar(win_w(r))
        out.append(f"  {'[' if r == 0 else ' '}{k},\n" if r < 10 else f"   {k}]\n")
    out.append("\nset_option maxHeartbeats 0 in\n")
    out.append("/-- The constants are the packed reversed weights of the eleven windows. -/\n")
    out.append("theorem winKernels_eq : ∀ r < 11, winKernels.getD r 0 = RstarOf JB (winW r)\n")
    for r in range(11):
        out.append(f"  | {r}, _ => by decide +kernel\n")
    out.append("\nend Tokushige7\n")
    write(root / "TernaryTokushige7JointKernels.lean", "".join(out))


def generate_banks(root: Path) -> None:
    out = [header("TernaryTokushigeJointCheck",
                  "# Joint-colour banks for the k = 7 residual certificates")]
    out.append("/-- Size 0: the empty block. -/\ndef jointBank0 : List Nat := [1]\n\n")
    for s in range(1, 11):
        out.append(f"/-- Size {s}: {len(bank(s))} packed joint distributions in base 2 ^ 24. -/\n")
        out.append(f"def jointBank{s} : List Nat := {lean_list(bank(s))}\n\n")
    out.append("def jointBankOf : Nat → List Nat\n")
    for s in range(11):
        out.append(f"  | {s} => jointBank{s}\n")
    out.append("  | _ => []\n\nend Tokushige7\n")
    write(root / "TernaryTokushige7JointBanks.lean", "".join(out))

    out = [header("TernaryTokushige7JointBanks",
                  "# Kernel checks of the k = 7 joint-colour banks")]
    for s in range(1, 11):
        for i in range(3):
            out.append(f"theorem jointBankPart_{s}_{i} : "
                       f"jointBankPartOK JB jointBankOf {s} {i} = true := by decide +kernel\n")
        out.append(f"theorem jointBankFor_{s} : JointBankFor JB jointBankOf {s} :=\n")
        out.append(f"  jointBankFor_of_checks JB jointBankOf {s} jointBankPart_{s}_0 "
                   f"jointBankPart_{s}_1 jointBankPart_{s}_2\n\n")
    out.append("theorem jointBankFacts : ∀ s, 1 ≤ s → s ≤ 10 → JointBankFor JB jointBankOf s := by\n")
    out.append("  intro s hs hs10\n")
    out.append("  have h : s = 1" + "".join(f" ∨ s = {t}" for t in range(2, 11)) + " := by omega\n")
    out.append("  rcases h with " + " | ".join(["rfl"] * 10) + "\n")
    for s_ in range(1, 11):
        out.append(f"  · exact jointBankFor_{s_}\n")
    out.append("\ntheorem jointBank0_eq : jointBankOf 0 = [1] := rfl\n\nend Tokushige7\n")
    write(root / "TernaryTokushige7JointBankFacts.lean", "".join(out))


def generate_cert(sh: Shape, root: Path) -> None:
    k, name = sh.k, f"jointCert_{sh.name}"
    out = [header("TernaryTokushige7JointBankFacts",
                  f"# The hybrid certificate for the block shape {lean_list(sh.shape)}",
                  ("TernaryTokushige7JointKernels",))]
    out.append(f"/-- The one-colour certificate of the shape: {sh.mults} products, {sh.wevals} "
               "witness window comparisons. Its bounds exceed a third of the mass, so it does\n"
               "not prove the statement on its own; the wide windows use its bounds. -/\n")
    out.append(f"def margCert_{sh.name} : Cert where\n")
    out.append(f"  shape := {lean_list(sh.shape)}\n")
    out.append(f"  desc := {'true' if sh.desc else 'false'}\n")
    out.append("  steps := " + lean_list([f"⟨{m}, {w}, {D}⟩" for m, w, D in sh.steps]) + "\n")
    out.append(f"  bounds := {lean_list(sh.marg_bounds)}\n\n")
    out.append(f"/-- Shape {lean_list(sh.shape)}: mass {sh.mass}; the joint bounds of the "
               f"{sh.split} narrow windows; three times the one-colour bounds of the others; "
               f"their sum {sh.total}; the shard depth {sh.depth}. -/\n")
    out.append(f"def {name} : JointCert where\n")
    out.append(f"  shape := {lean_list(sh.shape)}\n")
    out.append("  groups := " + lean_list([f"({s}, {c})" for s, c in sh.groups]) + "\n")
    out.append(f"  split := {sh.split}\n")
    out.append(f"  bounds := {lean_list(sh.joint_bounds[:sh.split])}\n")
    out.append(f"  depth := {sh.depth}\n")
    out.append(f"  marg := margCert_{sh.name}\n\n")
    out.append(f"def tasks{k} : List JTask := JointCert.tasks jointBankOf {name}\n\n")
    out.append("/-- The one-colour certificate passes the pruned window check. -/\n")
    out.append(f"theorem margOK{k} : margCertOK bankOf7 {name}.marg = true := by decide +kernel\n\n")
    out.append("/-- The cheap checks of the certificate. -/\n")
    out.append(f"theorem certOK{k} : jointCertOK jointBankOf {name} = true := by\n")
    out.append("  unfold jointCertOK\n")
    out.append(f"  rw [margOK{k}]\n")
    out.append("  decide +kernel\n\n")
    per, nchunks = sh.per_chunk, sh.nchunks
    out.append(f"/-- The joint window bounds on the leaves of the tasks, in {nchunks} chunks of at "
               f"most {per} tasks. -/\n")
    for j in range(nchunks):
        out.append(f"theorem shards{k}_{j} : (tasks{k}.drop ({per} * {j}) |>.take {per})"
                   f".all (taskOK jointW winKernels {name}.bounds) = true := by decide +kernel\n")
    out.append(f"\ntheorem tasksLength{k} : tasks{k}.length = {sh.ntasks} := by decide\n\n")
    out.append("/-- Every shard task of the certificate has all its leaves within the joint "
               "bounds. -/\n")
    out.append(f"theorem allShards{k} : tasks{k}.all (taskOK jointW winKernels {name}.bounds) = true := by\n")
    out.append(f"  apply all_of_chunks _ {per} {nchunks} (by rw [tasksLength{k}]; omega)\n")
    out.append("  intro j hj\n")
    if nchunks == 1:
        out.append(f"  simpa only [Nat.mul_zero, List.drop_zero] using shards{k}_0\n")
    else:
        out.append("  rcases (show j = 0" + "".join(f" ∨ j = {j}" for j in range(1, nchunks))
                   + " by omega) with " + " | ".join(["rfl"] * nchunks) + "\n")
        for jj in range(nchunks):
            out.append(f"  · simpa only [Nat.mul_zero, List.drop_zero, Nat.reduceMul] using shards{k}_{jj}\n")
    out.append("\n/-- **The certificate is checked.** -/\n")
    out.append(f"theorem checked{k} : JointCertChecked jointBankOf winKernels {name} :=\n")
    out.append(f"  ⟨certOK{k}, fun r hr => winKernels_eq r (Nat.lt_of_lt_of_le hr (jointCertOK_facts certOK{k}).le),\n"
               f"    allShards{k}⟩\n\nend Tokushige7\n")
    write(root / f"TernaryTokushige7JointCert{k}.lean", "".join(out))


def generate_shapes(shapes: list[Shape], root: Path) -> None:
    out = ["import Mathproofs.Combinatorics.TernaryTokushige7JointKernels\n"]
    for sh in shapes:
        out.append(f"import Mathproofs.Combinatorics.TernaryTokushige7JointCert{sh.k}\n")
    out.append(f"""
/-!
# The 32 hybrid shape certificates and their kernel checks

Generated by research/ternary-hamming-burning-12/tokushige7-lean/generate_tokushige7_joint.py.
-/

namespace Tokushige7

open TokushigeJoint TokushigeJointCheck TokushigeJointBlocks

/-- The 32 block shapes that the {NRESIDUAL:,} residual profiles need. -/
def jointCerts : List JointCert :=
  [""")
    for sh in shapes:
        out.append(("  " if sh.k == 0 else "   ") + f"jointCert_{sh.name}"
                   + (",\n" if sh.k < len(shapes) - 1 else "]\n"))
    out.append(f"""
/-- **Every certificate is checked by the kernel.** -/
theorem jointCerts_checked : ∀ c ∈ jointCerts, JointCertChecked jointBankOf winKernels c := by
  intro c hc
  simp only [jointCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with """ + " | ".join(["rfl"] * len(shapes)) + "\n")
    for sh in shapes:
        out.append(f"  · exact checked{sh.k}\n")
    out.append("""
/-- The 32 numerical joint-certificate checks used by the residual reduction. -/
def JointShapeCertificates7 : Prop :=
  ∀ c ∈ jointCerts, JointCertChecked jointBankOf winKernels c

/-- All 32 checks are proved by the generated certificate modules. -/
theorem jointShapeCertificates7 : JointShapeCertificates7 := by
  intro c hc
  exact jointCerts_checked c hc

/-- Every block of every certificate has a bank. -/
theorem jointCert_sizes : ∀ c ∈ jointCerts, ∀ s ∈ c.shape, 1 ≤ s ∧ s ≤ 10 := by decide

end Tokushige7\n""")
    write(root / "TernaryTokushige7JointShapes.lean", "".join(out))


# ---------------------------------------------------------------- residual profiles


def pack9(p: list[int]) -> int:
    return sum(x << (5 * i) for i, x in enumerate(p))


def stree(rows: list[tuple[int, list[int]]]) -> str:
    """A balanced search tree (`Tokushige7Walk.ST`), as Lean text."""
    if not rows:
        return ".leaf"
    mid = len(rows) // 2
    key, value = rows[mid]
    return f"(.node {stree(rows[:mid])} {key} {lean_list(value)} {stree(rows[mid + 1:])})"


def residual_codes(shapes: list[Shape]) -> list[tuple[int, list[int]]]:
    """`(key, code)` of every residual profile: the code is `[NP, LB, G, PH, tag, idx]` with
    the packed profile `NP`, the coalescing `(LB, G, PH)` and the index of the shape."""
    accepted = [[int(x) for x in line.split(",")]
                for line in (DATA / "accepted551.txt").read_text().splitlines()]
    joint_index = {tuple(sh.shape): sh.k for sh in shapes}
    out = []
    for line in (DATA / "residual-certificates551.tsv").read_text().splitlines():
        profile_text, index_text, blocks_text = line.split("\t")
        p = [int(x) for x in profile_text.split(",")]
        index = int(index_text)
        assert index >= 281, "a residual profile of an accepted shape"
        lb, g, ph = 0, 0, 0
        covered = 0
        sizes = []
        for label, item in enumerate(blocks_text.split("|")):
            mask_text, phase_text = item.split(":")
            mask, phase = int(mask_text), int(phase_text)
            assert covered & mask == 0
            covered |= mask
            sizes.append(sum(p[t] for t in range(9) if mask & (1 << t)))
            g |= 1 << label
            ph += phase * 3 ** label
            for t in range(9):
                if mask & (1 << t):
                    lb += label * 9 ** t
        assert covered == sum(1 << t for t in range(9) if p[t])
        assert sorted(sizes) == accepted[index]
        out.append((pack9(p[::-1]), [pack9(p), lb, g, ph, 1, joint_index[tuple(accepted[index])]]))
    assert len(out) == NRESIDUAL and len({key for key, _ in out}) == NRESIDUAL
    return sorted(out)


def generate_residual_data(shapes: list[Shape], root: Path) -> None:
    out = [header("TernaryTokushige7JointShapes",
                  f"# Lookup trees for the {NRESIDUAL:,} residual profiles",
                  ("TernaryTokushige7Walk",))]
    out = [out[0].replace("open TokushigeJoint TokushigeJointCheck TokushigeJointBlocks\n\n",
                          "open TokushigeJoint TokushigeJointCheck TokushigeJointBlocks\n"
                          "open Tokushige7Walk\n\n")]
    out.append("/-- The 32 block shapes, by their index in `jointCerts`. -/\n")
    out.append("def jointShapeT : ST :=\n  ")
    out.append(stree([(sh.k, sh.shape) for sh in shapes]))
    out.append("\n\n/-- Under the key of every residual profile: the packed profile, the coalescing\n"
               "`[LB, G, PH]`, the tag `1` of a joint certificate and the index of its shape. -/\n")
    out.append("def residualJT : ST :=\n  ")
    out.append(stree(residual_codes(shapes)))
    out.append("\n\nend Tokushige7\n")
    write(root / "TernaryTokushige7JointResidualData.lean", "".join(out))


# ---------------------------------------------------------------- main


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("lean", nargs="?", help="the repository's lean directory")
    parser.add_argument("--shapes", type=int, nargs="*", help="certificate indices to write")
    parser.add_argument("--plan", action="store_true", help="print the splits and shard plans")
    parser.add_argument("--data-only", action="store_true", help="the lookup trees only")
    args = parser.parse_args()
    one_colour = load_one_colour()
    shapes = []
    for k, (shape, bounds) in enumerate(shape_rows()):
        sh = Shape(k, shape, bounds, one_colour)
        shapes.append(sh)
        print(f"{k:2d} {shape} mass {sh.mass} split {sh.split} total {sh.total} "
              f"depth {sh.depth} tasks {sh.ntasks} max leaves/task {sh.max_leaves} "
              f"tasks/chunk {sh.per_chunk} chunks {sh.nchunks}", flush=True)
    if args.plan or args.lean is None:
        return
    root = Path(args.lean) / "Mathproofs" / "Combinatorics"
    if not args.data_only:
        generate_kernels(root)
        generate_banks(root)
        for sh in shapes:
            if not args.shapes or sh.k in args.shapes:
                generate_cert(sh, root)
        if not args.shapes:
            generate_shapes(shapes, root)
    if not args.shapes:
        generate_residual_data(shapes, root)


if __name__ == "__main__":
    main()
