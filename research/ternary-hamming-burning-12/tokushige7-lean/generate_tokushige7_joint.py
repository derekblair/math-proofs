#!/usr/bin/env python3
"""Generate the Lean joint-colour data for Tokushige's problem at k = 7 (PR #296).

The joint distribution of a block counts the differences of colours 0 and 1 together
(`TokushigeJoint.distJ`); a packed block is `enc (2 ^ 24) (distJ m h)`. For each of the 32 block
shapes that the residual profiles need, the generator writes a certificate with the eleven
per-window bounds of `joint/joint-bounds32.tsv` and cuts the enumeration of all products of
bank elements into shard tasks (`TokushigeJoint.JTask`): every task's leaves are checked by the
kernel in one `decide`.

    python3 generate_tokushige7_joint.py <repo>/lean            # all modules
    python3 generate_tokushige7_joint.py <repo>/lean --shapes 31 0
    python3 generate_tokushige7_joint.py --plan                 # tasks and leaves per shape

The script only produces data and chooses how the enumeration is cut. Lean checks every bound;
a wrong bound makes the build fail, it cannot make it prove anything false.
"""
from __future__ import annotations

import argparse
import sys
from functools import lru_cache
from math import comb
from pathlib import Path

sys.set_int_max_str_digits(100000)

W = 24                      # bit width of the packing base
B = 1 << 24                 # every coefficient of a product is below 2 ^ 20
N = 22                      # the length of the words
DATA = Path(__file__).resolve().parent / "joint"
CHUNK_LEAVES = 4000         # leaves per kernel evaluation
MAX_TASK_LEAVES = 6000      # choose the shard depth so that no task has more leaves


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


def shape_rows() -> list[tuple[list[int], list[int]]]:
    rows = []
    for line in (DATA / "joint-bounds32.tsv").read_text().splitlines():
        shape, _leaves, mass, _bound, bounds = line.split("\t")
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


def plan(shape: list[int]) -> tuple[int, int, int, int]:
    """Shard depth, tasks at that depth, the most leaves of a task, the tasks per chunk."""
    groups = tuple((c, bank(s)) for s, c in groups_of(shape))
    depth = 0
    while True:
        tasks = task_shards(depth, start(groups))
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


def cert_name(shape: list[int]) -> str:
    return "jointCert_" + "_".join(map(str, shape))


def write(path: Path, text: str) -> None:
    path.write_text(text)
    print(f"wrote {path} ({path.stat().st_size} bytes)")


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


def generate_kernels(root: Path) -> None:
    out = [header("TernaryTokushigeJointCheck",
                  "# The packed reversed window weights for the k = 7 certificates")]
    out.append("/-- The eleven packed reversed weight vectors `RstarOf JB (winW r)`. -/\n")
    out.append("def winKernels : List Nat :=\n")
    for r in range(11):
        k = rstar(win_w(r))
        out.append(f"  {'[' if r == 0 else ' '}{k},\n" if r < 10 else f"   {k}]\n")
    out.append("\n/-- The constants are the packed reversed weights of the eleven windows. -/\n")
    out.append("/-- The constants are the packed reversed weights of the eleven windows. -/\n")
    out.append("theorem winKernels_eq : ∀ r < 11, winKernels.getD r 0 = RstarOf JB (winW r)\n")
    for r in range(11):
        out.append(f"  | {r}, _ => by decide +kernel\n")
    out.append("\nend Tokushige7\n")
    write(root / "TernaryTokushige7JointKernels.lean", "".join(out))


def generate_cert(k: int, shape: list[int], bounds: list[int], root: Path, info: dict) -> None:
    name = cert_name(shape)
    depth, ntasks, maxleaves, per_chunk = info["plan"]
    groups = groups_of(shape)
    out = [header("TernaryTokushige7JointBankFacts",
                  f"# The joint-colour certificate for the block shape {lean_list(shape)}",
                  ("TernaryTokushige7JointKernels",))]
    mass = 1
    for s in shape:
        mass *= tau(s)
    out.append(f"/-- Shape {lean_list(shape)}: mass {mass}; the sum of the bounds "
               f"{sum(bounds)}; the shard depth {depth}. -/\n")
    out.append(f"def {name} : JointCert where\n")
    out.append(f"  shape := {lean_list(shape)}\n")
    out.append("  groups := " + lean_list([f"({s}, {c})" for s, c in groups]) + "\n")
    out.append(f"  bounds := {lean_list(bounds)}\n")
    out.append(f"  depth := {depth}\n\n")
    out.append(f"def tasks{k} : List JTask := JointCert.tasks jointBankOf {name}\n\n")
    out.append(f"/-- The cheap checks of the certificate. -/\n")
    out.append(f"theorem certOK{k} : jointCertOK jointBankOf {name} = true := by decide +kernel\n\n")
    nchunks = (ntasks + per_chunk - 1) // per_chunk
    out.append(f"/-- The window bounds on the leaves of the tasks, in {nchunks} chunks of at most "
               f"{per_chunk} tasks. -/\n")
    for j in range(nchunks):
        out.append(f"theorem shards{k}_{j} : (tasks{k}.drop ({per_chunk} * {j}) |>.take {per_chunk})"
                   f".all (taskOK jointW winKernels {name}.bounds) = true := by decide +kernel\n")
    out.append(f"\ntheorem tasksLength{k} : tasks{k}.length = {ntasks} := by decide\n\n")
    out.append(f"/-- Every shard task of the certificate has all its leaves within the bounds. -/\n")
    out.append(f"theorem allShards{k} : tasks{k}.all (taskOK jointW winKernels {name}.bounds) = true := by\n")
    out.append(f"  apply all_of_chunks _ {per_chunk} {nchunks} (by rw [tasksLength{k}]; omega)\n")
    out.append("  intro j hj\n")
    if nchunks == 1:
        out.append(f"  simpa only [Nat.mul_zero, List.drop_zero] using shards{k}_0\n")
    else:
        out.append("  rcases (show j = 0" + "".join(f" ∨ j = {j}" for j in range(1, nchunks))
                   + " by omega) with " + " | ".join(["rfl"] * nchunks) + "\n")
        for jj in range(nchunks):
            out.append(f"  · simpa only [Nat.mul_zero, List.drop_zero, Nat.reduceMul] using shards{k}_{jj}\n")
    out.append(f"\n/-- **The certificate is checked.** -/\n")
    out.append(f"theorem checked{k} : JointCertChecked jointBankOf winKernels {name} :=\n")
    out.append(f"  ⟨certOK{k}, winKernels_eq, allShards{k}⟩\n\nend Tokushige7\n")
    write(root / f"TernaryTokushige7JointCert{k}.lean", "".join(out))


def generate_shapes(rows, root: Path) -> None:
    out = ["import Mathproofs.Combinatorics.TernaryTokushige7JointKernels\n"]
    for k in range(len(rows)):
        out.append(f"import Mathproofs.Combinatorics.TernaryTokushige7JointCert{k}\n")
    out.append("""
/-!
# The 32 joint-colour shape certificates and their kernel checks

Generated by research/ternary-hamming-burning-12/tokushige7-lean/generate_tokushige7_joint.py.
-/

namespace Tokushige7

open TokushigeJoint TokushigeJointCheck TokushigeJointBlocks

/-- The 32 block shapes that the 2,444 residual profiles need, with their window bounds. -/
def jointCerts : List JointCert :=
  [""")
    for k, (shape, _) in enumerate(rows):
        out.append(("  " if k == 0 else "   ") + cert_name(shape) + (",\n" if k < len(rows) - 1 else "]\n"))
    out.append("""
/-- **Every certificate is checked by the kernel.** -/
theorem jointCerts_checked : ∀ c ∈ jointCerts, JointCertChecked jointBankOf winKernels c := by
  intro c hc
  simp only [jointCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with """ + " | ".join(["rfl"] * len(rows)) + "\n")
    for k in range(len(rows)):
        out.append(f"  · exact checked{k}\n")
    out.append("""
theorem jointCert_sizes : ∀ c ∈ jointCerts, ∀ s ∈ c.shape, 1 ≤ s ∧ s ≤ 10 := by decide

end Tokushige7
""")
    write(root / "TernaryTokushige7JointShapes.lean", "".join(out))


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("lean", nargs="?", help="the repository's lean directory")
    parser.add_argument("--shapes", type=int, nargs="*", help="certificate indices to write")
    parser.add_argument("--plan", action="store_true", help="print the shard plan only")
    parser.add_argument("--kernels-only", action="store_true")
    args = parser.parse_args()
    rows = shape_rows()
    infos = []
    for k, (shape, bounds) in enumerate(rows):
        depth, ntasks, maxleaves, per_chunk = plan(shape)
        infos.append({"plan": (depth, ntasks, maxleaves, per_chunk)})
        nchunks = (ntasks + per_chunk - 1) // per_chunk
        print(f"{k:2d} {shape} depth {depth} tasks {ntasks} max leaves/task {maxleaves} "
              f"tasks/chunk {per_chunk} chunks {nchunks} leaves {sum(1 for _ in []) or ntasks * maxleaves}",
              flush=True)
    if args.plan or args.lean is None:
        return
    root = Path(args.lean) / "Mathproofs" / "Combinatorics"
    generate_kernels(root)
    if args.kernels_only:
        return
    generate_banks(root)
    for k, (shape, bounds) in enumerate(rows):
        if args.shapes and k not in args.shapes:
            continue
        generate_cert(k, shape, bounds, root, infos[k])
    if not args.shapes:
        generate_shapes(rows, root)


if __name__ == "__main__":
    main()
