#!/usr/bin/env python3
"""Deterministic generator for all k = 8 (N = 25) shape-certification Lean modules.

Reuses the 180 already-verified 1D shapes from `TernaryTokushige8Shapes.lean` and generates:
  - TernaryTokushige8Banks.lean        (1D banks s=23..25 at w=36; 2D + S3 banks s=1..21 at stride=26, w=30; kernels)
  - TernaryTokushige8BankFacts.lean    (kernel bank checks + kernel equalities + listPermOK helper)
  - TernaryTokushige8Env1DA.lean       (shared 1D suffix DAG for windows r = 0..5)
  - TernaryTokushige8Env1DB.lean       (shared 1D suffix DAG for windows r = 6..12)
  - TernaryTokushige8Env2D00..12.lean  (shared 2D suffix DAG, one independent module per window r = 0..12)
  - TernaryTokushige8Shapes1D.lean     (4 remaining pure-1D shapes with max part > 22)
  - TernaryTokushige8JointCert01..12.lean (12 LPT-balanced modules certifying all 733 2D shapes)
  - TernaryTokushige8AllShapes.lean    (combines all 180 + 4 + 733 = 917 shapes into `goodShapes8_certified`)
"""
import argparse
import json
import math
import os
import re
import subprocess
import sys
import tempfile
from collections import defaultdict
from pathlib import Path

N = 25
K = 8
STRIDE = 26
W1D = 36
W2D = 30
NUM_R = 13
L2D = STRIDE * N
NUM_BUCKETS = 12

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[2]
LEAN_DIR = REPO_ROOT / "lean" / "Mathproofs" / "Combinatorics"
K8_DIR = REPO_ROOT / "research" / "ternary-hamming-burning-12" / "method-limits" / "problem12-k8"
GOOD_SHAPES_TSV = K8_DIR / "K8-GOOD-SHAPES.tsv"
SHAPES180_LEAN = LEAN_DIR / "TernaryTokushige8Shapes.lean"


def multinom(a: int, b: int, c: int) -> int:
    return math.factorial(a + b + c) // (math.factorial(a) * math.factorial(b) * math.factorial(c))


def balanced0(s: int) -> tuple[int, int, int]:
    q, r = divmod(s, 3)
    return (q + (1 if r > 0 else 0), q + (1 if r > 1 else 0), q)


def tau_of(s: int) -> int:
    return multinom(*balanced0(s))


def simplex(s: int):
    for a in range(s + 1):
        for b in range(s - a + 1):
            yield (a, b, s - a - b)


def enc_1d(w: int, m: tuple[int, int, int], h: tuple[int, int, int]) -> int:
    s = h[0] + h[1] + h[2]
    f = [0] * (s + 1)
    for x0 in range(min(h[0], m[0]) + 1):
        for x1 in range(min(h[0] - x0, m[1]) + 1):
            x2 = h[0] - x0 - x1
            if x2 > m[2]:
                continue
            mx = multinom(x0, x1, x2)
            for y0 in range(min(h[1], m[0] - x0) + 1):
                for y1 in range(min(h[1] - y0, m[1] - x1) + 1):
                    y2 = h[1] - y0 - y1
                    if y2 > m[2] - x2:
                        continue
                    z0 = m[0] - x0 - y0
                    z1 = m[1] - x1 - y1
                    z2 = m[2] - x2 - y2
                    f[x0 + y1 + z2] += mx * multinom(y0, y1, y2) * multinom(z0, z1, z2)
    val = 0
    for i, c in enumerate(f):
        if c:
            val += c << (w * i)
    return val


def enc_2d(stride: int, w: int, m: tuple[int, int, int], h: tuple[int, int, int]) -> int:
    f: dict[int, int] = {}
    for x0 in range(min(h[0], m[0]) + 1):
        for x1 in range(min(h[0] - x0, m[1]) + 1):
            x2 = h[0] - x0 - x1
            if x2 > m[2]:
                continue
            mx = multinom(x0, x1, x2)
            for y0 in range(min(h[1], m[0] - x0) + 1):
                for y1 in range(min(h[1] - y0, m[1] - x1) + 1):
                    y2 = h[1] - y0 - y1
                    if y2 > m[2] - x2:
                        continue
                    z0 = m[0] - x0 - y0
                    z1 = m[1] - x1 - y1
                    z2 = m[2] - x2 - y2
                    code = stride * (x0 + y1 + z2) + (x1 + y2 + z0)
                    f[code] = f.get(code, 0) + mx * multinom(y0, y1, y2) * multinom(z0, z1, z2)
    val = 0
    for code, c in f.items():
        val += c << (w * code)
    return val


def pack_R(w: int, E: list[int]) -> int:
    """Pack reversed weight vector `E` into base `2^w` (entry a at lane len - 1 - a)."""
    L = len(E)
    val = 0
    for a, e in enumerate(E):
        if e:
            val += e << (w * (L - 1 - a))
    return val


def win1d_vec(r: int) -> list[int]:
    i = r + 4
    lo = max(0, K + 1 - i)
    hi = K + i
    return [0 if lo <= x <= hi else 1 for x in range(N + 1)]


def win2d_vec(r: int) -> list[int]:
    i = r + 4
    lo = max(0, K + 1 - i)
    hi = K + i
    out = []
    for code in range(L2D + 1):
        x = code // STRIDE
        y = code % STRIDE
        z = max(0, N - x - y)
        out.append(0 if (lo <= x <= hi and lo <= y <= hi and lo <= z <= hi) else 1)
    return out


def write_if_changed(path: Path, text: str):
    if path.exists() and path.read_text() == text:
        return
    path.write_text(text)


def hex_lit(x: int) -> str:
    return hex(x)


def suf_name(suf: list[int]) -> str:
    if not suf:
        return "nil"
    return "_".join(str(x) for x in suf)


def sh_name(sh: list[int]) -> str:
    return "_".join(str(x) for x in sh)


def tail_groups(tail: list[int]) -> list[tuple[int, int]]:
    out: list[tuple[int, int]] = []
    for s in tail:
        if out and out[-1][0] == s:
            out[-1] = (s, out[-1][1] + 1)
        else:
            out.append((s, 1))
    return out


def extract_accepted180() -> list[list[int]]:
    txt = SHAPES180_LEAN.read_text()
    m = re.search(r"def acceptedShapes8 : List \(List Nat\) := \[(.*?)\n\]", txt, re.S)
    assert m, "Could not find acceptedShapes8"
    shapes = [[int(x.strip()) for x in s.split(",")] for s in re.findall(r"\[([0-9,\s]+)\]", m.group(1))]
    assert len(shapes) == 180, f"Expected 180 shapes, got {len(shapes)}"
    return shapes


def build_plan(plan_path: Path | None, scratch_dir: Path) -> dict:
    if plan_path and plan_path.exists():
        return json.loads(plan_path.read_text())
    acc180 = extract_accepted180()
    acc_txt = scratch_dir / "accepted180.txt"
    acc_txt.write_text("\n".join(",".join(map(str, s)) for s in acc180) + "\n")
    bin_path = scratch_dir / "plan_k8_shapes_bin"
    cpp_path = SCRIPT_DIR / "plan_k8_shapes.cpp"
    if not bin_path.exists() or bin_path.stat().st_mtime < cpp_path.stat().st_mtime:
        subprocess.run(["g++", "-O3", "-std=c++20", str(cpp_path), "-o", str(bin_path)], check=True)
    out_json = plan_path if plan_path else (scratch_dir / "plan_k8.json")
    subprocess.run([str(bin_path), str(GOOD_SHAPES_TSV), str(out_json), str(acc_txt)], check=True)
    return json.loads(out_json.read_text())


def gen_banks(out_dir: Path):
    lines = [
        "import Mathproofs.Combinatorics.TernaryTokushigeJointK",
        "import Mathproofs.Combinatorics.TernaryTokushige7Banks",
        "",
        "/-!",
        "# One-colour (s = 23..25) and joint-colour (s = 1..21) banks and kernels for k = 8",
        "",
        "Generated by `research/ternary-hamming-burning-12/tokushige8-lean/generate_tokushige8_shapes.py`.",
        "-/",
        "",
        "namespace Tokushige8",
        "",
        "open Tokushige7 TokushigeJointK",
        "",
        "/-- Base-`2^36` 1D distribution banks for block sizes `s = 23, 24, 25`. -/",
    ]
    for s in (23, 24, 25):
        m = balanced0(s)
        vals = sorted({enc_1d(W1D, m, h) for h in simplex(s)})
        lines.append(f"def bank1D8_{s} : List Nat := [")
        lines.append("  " + ",\n  ".join(hex_lit(v) for v in vals))
        lines.append("]")
        lines.append("")
    lines += [
        "/-- Combined base-`2^36` 1D bank for `1 ≤ s ≤ 25` (reusing `Tokushige7.bankOf7` for `s ≤ 22`). -/",
        "def bank1D8 (s : Nat) : List Nat :=",
        "  match s with",
        "  | 23 => bank1D8_23",
        "  | 24 => bank1D8_24",
        "  | 25 => bank1D8_25",
        "  | n => bankOf7 n",
        "",
        "/-- Base-`2^30`, stride-26 2D joint banks (`bank2D8`) and `S₃` orbit-rep banks (`bankS3_8`) for `s = 1..21`. -/",
    ]
    for s in range(1, 22):
        m = balanced0(s)
        m_neg = (m[0], m[2], m[1])
        b_full = set()
        b_s3 = set()
        for h in simplex(s):
            d0 = enc_2d(STRIDE, W2D, m, h)
            b_full.add(d0)
            orb = [
                d0,
                enc_2d(STRIDE, W2D, m, (h[2], h[0], h[1])),
                enc_2d(STRIDE, W2D, m, (h[1], h[2], h[0])),
                enc_2d(STRIDE, W2D, m_neg, (h[0], h[2], h[1])),
                enc_2d(STRIDE, W2D, m_neg, (h[1], h[0], h[2])),
                enc_2d(STRIDE, W2D, m_neg, (h[2], h[1], h[0])),
            ]
            b_s3.add(min(orb))
        vals_full = sorted(b_full)
        vals_s3 = sorted(b_s3)
        lines.append(f"def bank2D8_{s} : List Nat := [")
        lines.append("  " + ",\n  ".join(hex_lit(v) for v in vals_full))
        lines.append("]")
        lines.append(f"def bankS3_8_{s} : List Nat := [")
        lines.append("  " + ",\n  ".join(hex_lit(v) for v in vals_s3))
        lines.append("]")
        lines.append("")
    lines += [
        "def bank2D8 : Nat → List Nat",
        *[f"  | {s} => bank2D8_{s}" for s in range(1, 22)],
        "  | _ => []",
        "",
        "def bankS3_8 : Nat → List Nat",
        *[f"  | {s} => bankS3_8_{s}" for s in range(1, 22)],
        "  | _ => []",
        "",
        "/-- Precomputed reversed 1D window kernels (`w = 36`, `L = 25`) for `r = 0..12`. -/",
    ]
    for r in range(NUM_R):
        lines.append(f"def win1DKer8_{r} : Nat := {hex_lit(pack_R(W1D, win1d_vec(r)))}")
    lines += [
        "",
        "/-- Precomputed reversed 2D window kernels (`stride = 26`, `w = 30`, `L = 650`) for `r = 0..12`. -/",
    ]
    for r in range(NUM_R):
        lines.append(f"def win2DKer8_{r} : Nat := {hex_lit(pack_R(W2D, win2d_vec(r)))}")
    lines += ["", "end Tokushige8", ""]
    write_if_changed(out_dir / "TernaryTokushige8Banks.lean", "\n".join(lines))


def gen_bank_facts(out_dir: Path):
    # Shard bank kernel checks across 4 independent parallel modules so CI compiles them in ~6s wall-clock.
    shards = [
        ("A", "2D banks s = 1..17", [
            f"theorem jointBank8_ok_{s} : jointBankAllOK 26 30 {s} (bank2D8 {s}) (bankS3_8 {s}) = true := by decide +kernel"
            for s in range(1, 18)
        ]),
        ("B", "2D banks s = 18..19", [
            f"theorem jointBank8_ok_{s} : jointBankAllOK 26 30 {s} (bank2D8 {s}) (bankS3_8 {s}) = true := by decide +kernel"
            for s in (18, 19)
        ]),
        ("C", "2D banks s = 20..21", [
            f"theorem jointBank8_ok_{s} : jointBankAllOK 26 30 {s} (bank2D8 {s}) (bankS3_8 {s}) = true := by decide +kernel"
            for s in (20, 21)
        ]),
        ("D", "1D banks s = 23..25", [
            f"theorem bank1D8_ok_{s} : bank1DAllOK 36 {s} (bank1D8 {s}) = true := by decide +kernel"
            for s in (23, 24, 25)
        ]),
    ]
    for tag, desc, body in shards:
        slines = [
            "import Mathproofs.Combinatorics.TernaryTokushige8Banks",
            "",
            "/-!",
            f"# Bank kernel checks for k = 8, shard {tag} ({desc})",
            "",
            "Generated by `research/ternary-hamming-burning-12/tokushige8-lean/generate_tokushige8_shapes.py`.",
            "-/",
            "",
            "namespace Tokushige8",
            "",
            "open TokushigeJointK",
            "",
            *body,
            "",
            "end Tokushige8",
            "",
        ]
        write_if_changed(out_dir / f"TernaryTokushige8BankChecks{tag}.lean", "\n".join(slines))

    lines = [
        "import Mathproofs.Combinatorics.TernaryTokushige8BankChecksA",
        "import Mathproofs.Combinatorics.TernaryTokushige8BankChecksB",
        "import Mathproofs.Combinatorics.TernaryTokushige8BankChecksC",
        "import Mathproofs.Combinatorics.TernaryTokushige8BankChecksD",
        "import Mathproofs.Combinatorics.TernaryTokushige7BankFacts",
        "",
        "/-!",
        "# Verified bank facts, window kernels, and permutation helper for k = 8",
        "",
        "Generated by `research/ternary-hamming-burning-12/tokushige8-lean/generate_tokushige8_shapes.py`.",
        "-/",
        "",
        "namespace Tokushige8",
        "",
        "open TernaryCover TernaryContingency TokushigeProduct TokushigeJointBlocks",
        "open Tokushige7 Tokushige1DEnv TokushigeJoint TokushigeJointEnv TokushigeJointK",
        "",
        "/-- Decidable permutation check for small concrete `List Nat` shape orderings. -/",
        "def listPermOK : List Nat → List Nat → Bool",
        "  | [], [] => true",
        "  | x :: xs, ys => ys.contains x && listPermOK xs (ys.erase x)",
        "  | _, _ => false",
        "",
        "theorem perm_of_listPermOK : ∀ {xs ys : List Nat}, listPermOK xs ys = true → xs.Perm ys",
        "  | [], [], _ => List.Perm.nil",
        "  | [], _ :: _, h => by cases h",
        "  | _ :: _, [], h => by simp [listPermOK] at h",
        "  | x :: xs, y :: ys, h => by",
        "    simp only [listPermOK, Bool.and_eq_true, List.elem_iff] at h",
        "    have h1 : (y :: ys).Perm (x :: (y :: ys).erase x) := List.perm_cons_erase h.1",
        "    exact (List.Perm.cons x (perm_of_listPermOK h.2)).trans h1.symm",
        "",
        "/-- All 1D bank facts `1 ≤ s ≤ 25` at `w = 36`. -/",
        "theorem bank1DFacts8_all (s : Nat) (h1 : 1 ≤ s) (h2 : s ≤ 25) : Bank1DFactsK 36 bank1D8 s := by",
        "  by_cases h22 : s ≤ 22",
        "  · have hbank : bank1D8 s = bankOf7 s := by",
        "      rcases (show s ≠ 23 ∧ s ≠ 24 ∧ s ≠ 25 by omega) with ⟨h23, h24, h25⟩",
        "      unfold bank1D8; split <;> first | omega | rfl",
        "    have hf := bank1DFactsK_of_bankFacts (Tokushige7.bankFacts_all s h1 h22)",
        "    exact ⟨fun m hm h hh => hbank ▸ hf.mem m hm h hh, hbank ▸ hf.valid⟩",
        "  · rcases (show s = 23 ∨ s = 24 ∨ s = 25 by omega) with rfl | rfl | rfl",
        "    · exact bank1DFactsK_of_allOK bank1D8_ok_23",
        "    · exact bank1DFactsK_of_allOK bank1D8_ok_24",
        "    · exact bank1DFactsK_of_allOK bank1D8_ok_25",
        "",
        "/-- All 2D joint + `S₃` bank facts `1 ≤ s ≤ 21` (`stride = 26, w = 30`). -/",
        "theorem jointBankFacts8_all (s : Nat) (h1 : 1 ≤ s) (h2 : s ≤ 21) :",
        "    JointBankFactsK 26 30 bankS3_8 bank2D8 s := by",
        "  rcases (show " + " ∨ ".join(f"s = {s}" for s in range(1, 22)) + " by omega) with",
        "    " + " | ".join(["rfl"] * 21),
    ]
    for s in range(1, 22):
        lines.append(f"  · exact jointBankFactsK_of_allOK (by decide) jointBank8_ok_{s}")
    lines += [
        "",
        "/-- Range membership helper for `hbanks`. -/",
        "theorem mem_range_of_all {lo hi : Nat} {xs : List Nat}",
        "    (hok : xs.all (fun s => decide (lo ≤ s ∧ s ≤ hi)) = true) :",
        "    ∀ s ∈ xs, lo ≤ s ∧ s ≤ hi := fun s hs =>",
        "  decide_eq_true_eq.mp (List.all_eq_true.mp hok s hs)",
        "",
        "theorem bank1DFacts8_of_list {xs : List Nat}",
        "    (hok : xs.all (fun s => decide (1 ≤ s ∧ s ≤ 25)) = true) :",
        "    ∀ s ∈ xs, Bank1DFactsK 36 bank1D8 s := fun s hs =>",
        "  let h := mem_range_of_all hok s hs; bank1DFacts8_all s h.1 h.2",
        "",
        "theorem jointBankFacts8_of_list {xs : List Nat}",
        "    (hok : xs.all (fun s => decide (1 ≤ s ∧ s ≤ 21)) = true) :",
        "    ∀ s ∈ xs, JointBankFactsK 26 30 bankS3_8 bank2D8 s := fun s hs =>",
        "  let h := mem_range_of_all hok s hs; jointBankFacts8_all s h.1 h.2",
        "",
        "/-- Index-explicit `envSuffixOK_cons` avoiding elaborator unfolding of `EnvSuffixOK`. -/",
        "theorem envSuffixOK_cons_at {w L Rfinal s pref prefNext Mnext M R Rnext : Nat}",
        "    {degOf tauOf_ : Nat → Nat} {bankOf : Nat → List Nat} {tail : List Nat}",
        "    (hw : 1 ≤ w)",
        "    (htail : EnvSuffixOK w L Rfinal degOf tauOf_ bankOf tail prefNext Mnext Rnext)",
        "    (tauVal : Nat)",
        "    (hpref : pref + degOf s = prefNext)",
        "    (htau : tauOf_ s = tauVal)",
        "    (hM : tauVal * Mnext = M)",
        "    (hstep : envStepOK w (degOf s) tauVal pref Mnext R Rnext (bankOf s) = true) :",
        "    EnvSuffixOK w L Rfinal degOf tauOf_ bankOf (s :: tail) pref M R := by",
        "  subst hpref; subst htau; subst hM",
        "  exact envSuffixOK_cons hw htail hstep",
        "",
        "/-- Index-explicit `EnvDAGChain.cons` avoiding elaborator unfolding of `EnvSuffixOK`. -/",
        "theorem envDAGChain_cons_at {w L Rfinal s pref prefNext Mnext M Rnext shVal : Nat}",
        "    {degOf tauOf_ : Nat → Nat} {bankOf : Nat → List Nat} {tail : List Nat}",
        "    {isNew : Bool} {bnk : List Nat} {rest : List (Bool × Nat × List Nat × Nat)}",
        "    (hsuf : EnvSuffixOK w L Rfinal degOf tauOf_ bankOf tail prefNext Mnext Rnext)",
        "    (hrest : EnvDAGChain w L Rfinal degOf tauOf_ bankOf tail prefNext Mnext rest)",
        "    (hpref : pref + degOf s = prefNext)",
        "    (hsh : w * prefNext = shVal)",
        "    (hMpos : 1 ≤ Mnext)",
        "    (hM : tauOf_ s * Mnext = M) :",
        "    EnvDAGChain w L Rfinal degOf tauOf_ bankOf (s :: tail) pref M",
        "      ((isNew, shVal, bnk, Rnext) :: rest) := by",
        "  subst hpref; subst hsh; subst hM",
        "  exact EnvDAGChain.cons hsuf hMpos hrest",
        "",
        "/-- Index-explicit `win2D_bound_of_dag0` avoiding elaborator unfolding of `EnvSuffixOK`. -/",
        "theorem win2D_bound_of_dag0_at {k stride w2d r head prefHead Mtail R1 bound : Nat}",
        "    {bankS3 bank2D : Nat → List Nat} {tail : List Nat}",
        "    (hstr : 3 * k + 1 < stride) (hw : 1 ≤ w2d)",
        "    (hbanks : ∀ s ∈ head :: tail, JointBankFactsK stride w2d bankS3 bank2D s)",
        "    (htail : EnvSuffixOK w2d (stride * (3 * k + 1)) (win2DKernel k stride w2d r)",
        "      (fun s => stride * s) tauOf bank2D tail prefHead Mtail R1)",
        "    (hpref : stride * head = prefHead)",
        "    (hMpos : 1 ≤ Mtail) (hMlt : tauOf head * Mtail < 2 ^ w2d)",
        "    (hroot : rootBoundOK w2d prefHead bound R1 (bankS3 head) = true)",
        "    (bs : List (Fin 9)) (m : Fin 9 → ColorCounts) (e : Word)",
        "    (hbs : bs.length = 3 * k + 1) (he : e.length = 3 * k + 1)",
        "    (hperm : (head :: tail).Perm (shapeOf fun b => bs.count b))",
        "    (hm : ∀ b, m b ∈ balancedOf (bs.count b)) :",
        "    count (fun w => inS bs m w && badWord k (r + 4) e w) (words (3 * k + 1)) ≤ bound := by",
        "  subst hpref",
        "  exact win2D_bound_of_dag0 hstr hw hbanks htail hMpos hMlt hroot bs m e hbs he hperm hm",
        "",
        "/-- Base `EnvSuffixOK` nodes for 1D windows `r = 0..12` (`w = 36, L = 25`). -/",
    ]
    for r in range(NUM_R):
        lines.append(
            f"theorem win1DKer8_{r}_eq : win1DKer8_{r} = RstarOf (2 ^ 36) (win1DKernel 8 {r}) := by"
        )
        lines.append(f"  rw [← win1DKernelFast_eq]; decide +kernel")
        lines.append(
            f"theorem env1D_r{r}_nil : EnvSuffixOK 36 25 (RstarOf (2 ^ 36) (win1DKernel 8 {r})) id tauOf bank1D8 [] 25 1 win1DKer8_{r} := by"
        )
        lines.append(f"  rw [← win1DKer8_{r}_eq]; exact envSuffixOK_nil (by decide +kernel)")
    lines += [
        "",
        "/-- Base `EnvSuffixOK` nodes for 2D windows `r = 0..12` (`stride = 26, w = 30, L = 650`). -/",
    ]
    for r in range(NUM_R):
        lines.append(
            f"theorem win2DKer8_{r}_eq : win2DKer8_{r} = win2DKernel 8 26 30 {r} := by"
        )
        lines.append(f"  rw [← win2DKernelFast_eq]; decide +kernel")
        lines.append(
            f"theorem env2D_r{r}_nil : EnvSuffixOK 30 650 (win2DKernel 8 26 30 {r}) (fun s => 26 * s) tauOf bank2D8 [] 650 1 win2DKer8_{r} := by"
        )
        lines.append(f"  rw [← win2DKer8_{r}_eq]; exact envSuffixOK_nil (by decide +kernel)")
    lines += ["", "end Tokushige8", ""]
    write_if_changed(out_dir / "TernaryTokushige8BankFacts.lean", "\n".join(lines))


def gen_env1d(out_dir: Path, dag1d: list[dict]):
    by_r: dict[int, list[dict]] = defaultdict(list)
    for node in dag1d:
        if node["suf"]:
            by_r[node["r"]].append(node)
    for suffix, r_range in [("A", range(0, 6)), ("B", range(6, NUM_R))]:
        lines = [
            "import Mathproofs.Combinatorics.TernaryTokushige8BankFacts",
            "",
            f"/-!",
            f"# Shared 1D suffix DAG envelopes for k = 8, windows r = {r_range.start}..{r_range.stop - 1}",
            "",
            "Generated by `research/ternary-hamming-burning-12/tokushige8-lean/generate_tokushige8_shapes.py`.",
            "-/",
            "",
            "namespace Tokushige8",
            "",
            "open TernaryCover TernaryContingency TokushigeProduct TokushigeJointBlocks",
        "open Tokushige7 Tokushige1DEnv TokushigeJoint TokushigeJointEnv TokushigeJointK",
            "",
        ]
        for r in r_range:
            nodes = sorted(by_r[r], key=lambda x: (len(x["suf"]), x["suf"]))
            for node in nodes:
                suf = node["suf"]
                s = suf[0]
                tail = suf[1:]
                pref = N - sum(suf)
                m_tail = 1
                for x in tail:
                    m_tail *= tau_of(x)
                tau_s = tau_of(s)
                m_cur = tau_s * m_tail
                nm = f"r{r}_{suf_name(suf)}"
                parent_env = f"env1D_r{r}_{suf_name(tail)}"
                R_hex = hex_lit(pack_R(W1D, node["E"]))
                lines.append(f"def r1D_{nm} : Nat := {R_hex}")
                lines.append(
                    f"theorem env1D_{nm} : EnvSuffixOK 36 25 (RstarOf (2 ^ 36) (win1DKernel 8 {r})) id tauOf bank1D8 {suf} {pref} {m_cur} r1D_{nm} :="
                )
                lines.append(
                    f"  envSuffixOK_cons_at (by decide) {parent_env} {tau_s} (by decide) (by decide) (by decide) (by decide +kernel)"
                )
            lines.append("")
        lines += ["end Tokushige8", ""]
        write_if_changed(out_dir / f"TernaryTokushige8Env1D{suffix}.lean", "\n".join(lines))


def gen_env2d(out_dir: Path, dag2d: list[dict]):
    by_r: dict[int, list[dict]] = defaultdict(list)
    for node in dag2d:
        if node["suf"]:
            by_r[node["r"]].append(node)
    for r in range(NUM_R):
        nodes = sorted(by_r[r], key=lambda x: (len(x["suf"]), x["suf"]))
        lines = [
            "import Mathproofs.Combinatorics.TernaryTokushige8BankFacts",
            "",
            f"/-!",
            f"# Shared 2D suffix DAG envelopes for k = 8, window r = {r} ({len(nodes)} nodes)",
            "",
            "Generated by `research/ternary-hamming-burning-12/tokushige8-lean/generate_tokushige8_shapes.py`.",
            "-/",
            "",
            "namespace Tokushige8",
            "",
            "open Tokushige7 TokushigeJoint TokushigeJointEnv TokushigeJointK",
            "",
        ]
        for node in nodes:
            suf = node["suf"]
            s = suf[0]
            tail = suf[1:]
            pref = STRIDE * (N - sum(suf))
            m_tail = 1
            for x in tail:
                m_tail *= tau_of(x)
            tau_s = tau_of(s)
            m_cur = tau_s * m_tail
            nm = f"r{r}_{suf_name(suf)}"
            parent_env = f"env2D_r{r}_{suf_name(tail)}"
            R_hex = hex_lit(pack_R(W2D, node["E"]))
            lines.append(f"def r2D_{nm} : Nat := {R_hex}")
            lines.append(
                f"theorem env2D_{nm} : EnvSuffixOK 30 650 (win2DKernel 8 26 30 {r}) (fun s => 26 * s) tauOf bank2D8 {suf} {pref} {m_cur} r2D_{nm} :="
            )
            lines.append(
                f"  envSuffixOK_cons_at (by decide) {parent_env} {tau_s} (by decide) (by decide) (by decide) (by decide +kernel)"
            )
        lines += ["", "end Tokushige8", ""]
        write_if_changed(out_dir / f"TernaryTokushige8Env2D{r:02d}.lean", "\n".join(lines))


def emit_shape_proof(sp: dict, lines: list[str]):
    sh = sp["sh"]
    ord_sh = sp["ord"]
    head = ord_sh[0]
    tail = ord_sh[1:]
    tgroups = tail_groups(tail)
    sn = sh_name(sh)
    bounds = [w["bound"] for w in sp["wins"]]

    # Pre-emit standalone `bnbFast` theorems for BnB windows
    bnb_thms: dict[int, str] = {}
    for w in sp["wins"]:
        if w["mode"] == "2dbnb":
            r = w["r"]
            b = w["bound"]
            lvls_entries = []
            pref = 0
            for i, s in enumerate(ord_sh):
                is_new = "true" if (i == 0 or i == 1 or ord_sh[i] != ord_sh[i - 1]) else "false"
                bnk = f"bankS3_8 {s}" if i == 0 else f"bank2D8 {s}"
                pref += STRIDE * s
                shift = W2D * pref
                rem = ord_sh[i + 1 :]
                Rnext = f"win2DKer8_{r}" if not rem else f"r2D_r{r}_{suf_name(rem)}"
                lvls_entries.append(f"({is_new}, {shift}, {bnk}, {Rnext})")
            lvl_def = f"lvls_{sn}_r{r}"
            bnb_thm = f"bnbOK_{sn}_r{r}"
            lines.append(f"def {lvl_def} : List (Bool × Nat × List Nat × Nat) := [{', '.join(lvls_entries)}]")
            lines.append(
                f"theorem {bnb_thm} : bnbFast 0x3fffffff {b} {lvl_def} 0 1 = true := by decide +kernel"
            )
            bnb_thms[r] = bnb_thm

    # Emit shape certificate theorem
    lines.append(f"theorem shapeCert8_{sn} : ShapeCertified 8 {sh} := by")
    lines.append(f"  refine shapeCertified_of_bounds (bounds := {bounds}) (by decide) (by decide) ?_")
    lines.append("  intro bs m hbs hsh hm r hr e he")
    lines.append(
        f"  have hperm : ({ord_sh} : List Nat).Perm (shapeOf fun b => bs.count b) := hsh.symm ▸ perm_of_listPermOK (xs := {ord_sh}) (ys := {sh}) (by decide)"
    )
    has_1d = any(w["mode"] == "1d" for w in sp["wins"])
    has_2d = any(w["mode"] != "1d" for w in sp["wins"])
    if has_1d:
        lines.append(
            f"  have hb1 : ∀ s ∈ ({ord_sh} : List Nat), Bank1DFactsK 36 bank1D8 s := bank1DFacts8_of_list (by decide)"
        )
    if has_2d:
        lines.append(
            f"  have hb2 : ∀ s ∈ ({ord_sh} : List Nat), JointBankFactsK 26 30 bankS3_8 bank2D8 s := jointBankFacts8_of_list (by decide)"
        )
    lines.append(
        "  rcases (show "
        + " ∨ ".join(f"r = {r}" for r in range(NUM_R))
        + " by omega) with "
        + " | ".join(["rfl"] * NUM_R)
    )
    for w in sp["wins"]:
        r = w["r"]
        b = w["bound"]
        if w["mode"] == "1d":
            assert b % 3 == 0
            b1 = b // 3
            env_nm = f"env1D_r{r}_{suf_name(tail)}"
            lines.append(
                f"  · exact win1D_bound_of_dag (k := 8) (r := {r}) (bound := {b1}) (by decide) hb1 {env_nm} (by decide) (by decide) (by decide +kernel) bs m e hbs he hperm hm"
            )
        elif w["mode"] == "2d0":
            env_nm = f"env2D_r{r}_{suf_name(tail)}"
            lines.append(
                f"  · exact win2D_bound_of_dag0_at (k := 8) (stride := 26) (w2d := 30) (r := {r}) (bound := {b}) (by decide) (by decide) hb2 {env_nm} (by decide) (by decide) (by decide) (by decide +kernel) bs m e hbs he hperm hm"
            )
        else:
            # 2dbnb: build EnvDAGChain from env2D_r{r}_{suf} nodes using index-explicit `envDAGChain_cons_at`
            chain_expr = "EnvDAGChain.nil"
            for i in range(len(ord_sh) - 1, -1, -1):
                rem = ord_sh[i + 1 :]
                env_nm = f"env2D_r{r}_{suf_name(rem)}"
                chain_expr = (
                    f"envDAGChain_cons_at {env_nm} ({chain_expr}) (by decide) (by decide) (by decide) (by decide)"
                )
            tg_str = "[" + ", ".join(f"({s}, {c})" for s, c in tgroups) + "]"
            lines.append(
                f"  · exact win2D_bound_of_bnb (k := 8) (stride := 26) (w2d := 30) (r := {r}) (head := {head}) (M0 := {sp['mass']}) (tailGroups := {tg_str}) (bound := {b}) (by decide) (by decide) hb2 ({chain_expr}) rfl (by decide) {bnb_thms[r]} bs m e hbs he hperm hm"
            )
    lines.append("")


def gen_shapes1d(out_dir: Path, pure1d_plans: list[dict]):
    lines = [
        "import Mathproofs.Combinatorics.TernaryTokushige8Env1DA",
        "import Mathproofs.Combinatorics.TernaryTokushige8Env1DB",
        "",
        "/-!",
        f"# Certification of the {len(pure1d_plans)} pure-1D shapes for k = 8 with max part > 22",
        "",
        "Generated by `research/ternary-hamming-burning-12/tokushige8-lean/generate_tokushige8_shapes.py`.",
        "-/",
        "",
        "namespace Tokushige8",
        "",
        "open Tokushige7 Tokushige1DEnv TokushigeJoint TokushigeJointK",
        "",
    ]
    for sp in pure1d_plans:
        emit_shape_proof(sp, lines)
    sh_list = [sp["sh"] for sp in pure1d_plans]
    lines.append(f"def new1DShapes8 : List (List Nat) := {sh_list}")
    lines.append("")
    lines.append("theorem new1DShapes8_certified : ∀ sh ∈ new1DShapes8, ShapeCertified 8 sh := by")
    lines.append("  intro sh hsh")
    lines.append("  simp only [new1DShapes8, List.mem_cons, List.not_mem_nil, or_false] at hsh")
    lines.append("  rcases hsh with " + " | ".join(["rfl"] * len(pure1d_plans)))
    for sp in pure1d_plans:
        lines.append(f"  · exact shapeCert8_{sh_name(sp['sh'])}")
    lines += ["", "end Tokushige8", ""]
    write_if_changed(out_dir / "TernaryTokushige8Shapes1D.lean", "\n".join(lines))


def gen_joint_certs(out_dir: Path, plans2d: list[dict]) -> list[list[dict]]:
    # LPT balance by (total_bnb_mults + 200) across NUM_BUCKETS buckets
    weighted = sorted(
        plans2d,
        key=lambda sp: (-(sum(w["mults"] for w in sp["wins"]) + 200), sp["sh"]),
    )
    buckets: list[list[dict]] = [[] for _ in range(NUM_BUCKETS)]
    loads = [0] * NUM_BUCKETS
    for sp in weighted:
        idx = min(range(NUM_BUCKETS), key=lambda i: (loads[i], i))
        buckets[idx].append(sp)
        loads[idx] += sum(w["mults"] for w in sp["wins"]) + 200
    for idx, bkt in enumerate(buckets, start=1):
        bkt.sort(key=lambda sp: sp["sh"])
        tot_m = sum(sum(w["mults"] for w in sp["wins"]) for sp in bkt)
        # Only import the Env1D / Env2D modules actually used by this bucket
        used_1d_a = any(w["mode"] == "1d" and w["r"] < 6 for sp in bkt for w in sp["wins"])
        used_1d_b = any(w["mode"] == "1d" and w["r"] >= 6 for sp in bkt for w in sp["wins"])
        used_2d_rs = sorted({w["r"] for sp in bkt for w in sp["wins"] if w["mode"] != "1d"})
        lines = []
        if used_1d_a:
            lines.append("import Mathproofs.Combinatorics.TernaryTokushige8Env1DA")
        if used_1d_b:
            lines.append("import Mathproofs.Combinatorics.TernaryTokushige8Env1DB")
        for r in used_2d_rs:
            lines.append(f"import Mathproofs.Combinatorics.TernaryTokushige8Env2D{r:02d}")
        if not lines:
            lines.append("import Mathproofs.Combinatorics.TernaryTokushige8BankFacts")
        lines += [
            "",
            "/-!",
            f"# Joint 2D shape certificates for k = 8, bucket {idx:02d} ({len(bkt)} shapes, {tot_m} BnB mults)",
            "",
            "Generated by `research/ternary-hamming-burning-12/tokushige8-lean/generate_tokushige8_shapes.py`.",
            "-/",
            "",
            "namespace Tokushige8",
            "",
            "open TernaryCover TernaryContingency TokushigeProduct TokushigeJointBlocks",
        "open Tokushige7 Tokushige1DEnv TokushigeJoint TokushigeJointEnv TokushigeJointK",
            "",
        ]
        for sp in bkt:
            emit_shape_proof(sp, lines)
        sh_list = [sp["sh"] for sp in bkt]
        lines.append(f"def jointShapes8_{idx:02d} : List (List Nat) := [")
        lines.append("  " + ",\n  ".join(str(s) for s in sh_list))
        lines.append("]")
        lines.append("")
        lines.append(
            f"theorem jointShapes8_{idx:02d}_certified : ∀ sh ∈ jointShapes8_{idx:02d}, ShapeCertified 8 sh := by"
        )
        lines.append("  intro sh hsh")
        lines.append(
            f"  simp only [jointShapes8_{idx:02d}, List.mem_cons, List.not_mem_nil, or_false] at hsh"
        )
        lines.append("  rcases hsh with " + " | ".join(["rfl"] * len(bkt)))
        for sp in bkt:
            lines.append(f"  · exact shapeCert8_{sh_name(sp['sh'])}")
        lines += ["", "end Tokushige8", ""]
        write_if_changed(out_dir / f"TernaryTokushige8JointCert{idx:02d}.lean", "\n".join(lines))
    return buckets


def gen_all_shapes(out_dir: Path, acc180: list[list[int]], pure1d_plans: list[dict], buckets: list[list[dict]]):
    lines = [
        "import Mathproofs.Combinatorics.TernaryTokushige8Shapes",
        "import Mathproofs.Combinatorics.TernaryTokushige8Shapes1D",
        *[f"import Mathproofs.Combinatorics.TernaryTokushige8JointCert{i:02d}" for i in range(1, NUM_BUCKETS + 1)],
        "",
        "/-!",
        "# Complete certification of all 917 good shapes for k = 8",
        "",
        "Combines the 180 Tranche-4 1D shapes (`acceptedShapes8`), the 4 remaining pure-1D shapes",
        "(`new1DShapes8`), and all 733 2D joint shapes (`jointShapes8_01..12`) into",
        "`goodShapes8_certified : ∀ sh ∈ goodShapes8, ShapeCertified 8 sh`.",
        "",
        "Generated by `research/ternary-hamming-burning-12/tokushige8-lean/generate_tokushige8_shapes.py`.",
        "-/",
        "",
        "namespace Tokushige8",
        "",
        "open Tokushige7 Tokushige1DEnv TokushigeJoint TokushigeJointK",
        "",
        "/-- All 917 certified shapes for `k = 8`. -/",
        "def goodShapes8 : List (List Nat) :=",
        "  acceptedShapes8 ++ new1DShapes8 ++",
        "  " + " ++ ".join(f"jointShapes8_{i:02d}" for i in range(1, NUM_BUCKETS + 1)),
        "",
        "/-- Every one of the 180 Tranche-4 1D shapes is `ShapeCertified 8`. -/",
        "theorem acceptedShapes8_shapeCertified : ∀ sh ∈ acceptedShapes8, ShapeCertified 8 sh := by",
        "  intro sh hsh",
        "  rw [acceptedShapes8_eq] at hsh",
        "  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hsh",
        "  have hok := accepted8_ok c hc",
        "  exact shapeCertified_of_env1DCert winKernels8_eq hok Tokushige7.bankFacts_all",
        "",
        "/-- **All 917 good shapes of `k = 8` satisfy `ShapeCertified 8`.** -/",
        "theorem goodShapes8_certified : ∀ sh ∈ goodShapes8, ShapeCertified 8 sh := by",
        "  intro sh hsh",
        "  unfold goodShapes8 at hsh",
        "  simp only [List.mem_append] at hsh",
    ]
    # Unpack the left-associated `Or` chain cleanly
    # Structure: ((((((a ∨ b) ∨ j1) ∨ j2) ... ) ∨ j12)
    def unpack_expr(n: int) -> str:
        # leaves: 0=acc, 1=new1d, 2..13=j01..j12
        if n == 0:
            return "h"
        return f"({unpack_expr(n - 1)} | h)"

    lines.append(f"  rcases hsh with {unpack_expr(NUM_BUCKETS + 1)}")
    lines.append("  · exact acceptedShapes8_shapeCertified sh h")
    lines.append("  · exact new1DShapes8_certified sh h")
    for i in range(1, NUM_BUCKETS + 1):
        lines.append(f"  · exact jointShapes8_{i:02d}_certified sh h")
    lines += ["", "end Tokushige8", ""]
    write_if_changed(out_dir / "TernaryTokushige8AllShapes.lean", "\n".join(lines))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-dir", type=Path, default=LEAN_DIR)
    ap.add_argument("--plan", type=Path, default=None)
    ap.add_argument("--scratch", type=Path, default=None)
    args = ap.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    if args.scratch:
        args.scratch.mkdir(parents=True, exist_ok=True)
        plan = build_plan(args.plan, args.scratch)
    else:
        with tempfile.TemporaryDirectory() as td:
            plan = build_plan(args.plan, Path(td))

    acc180 = extract_accepted180()
    pure1d_plans = [sp for sp in plan["shapes"] if sp["pure1d"]]
    plans2d = [sp for sp in plan["shapes"] if not sp["pure1d"]]
    assert len(acc180) + len(pure1d_plans) + len(plans2d) == 917

    gen_banks(args.out_dir)
    gen_bank_facts(args.out_dir)
    gen_env1d(args.out_dir, plan["dag1d"])
    gen_env2d(args.out_dir, plan["dag2d"])
    gen_shapes1d(args.out_dir, pure1d_plans)
    buckets = gen_joint_certs(args.out_dir, plans2d)
    gen_all_shapes(args.out_dir, acc180, pure1d_plans, buckets)
    print(
        f"Generated all k=8 shape modules in {args.out_dir}: "
        f"180 reused + {len(pure1d_plans)} new1d + {len(plans2d)} 2d across {NUM_BUCKETS} buckets"
    )
    for i, bkt in enumerate(buckets, start=1):
        tm = sum(sum(w["mults"] for w in sp["wins"]) for sp in bkt)
        print(f"  JointCert{i:02d}: {len(bkt):3d} shapes, {tm:7d} BnB mults")


if __name__ == "__main__":
    main()
