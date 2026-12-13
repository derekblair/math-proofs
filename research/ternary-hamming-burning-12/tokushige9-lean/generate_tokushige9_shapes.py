#!/usr/bin/env python3
"""Deterministic generator for all k = 9 (n = 28) shape-certification Lean 4 modules.

Runs `plan_k9_shapes.cpp` (or reads `--plan`) to produce the exact certification plan
for all 1,327 shapes not already in `Tokushige9.acceptedShapes9` (27 new pure-1D + 1,300 2D),
and emits:
  * TernaryTokushige9Banks.lean          (bank1D9Hi w=41 s=1..28, bank2D9/S3 stride=29 w=36 s=1..25, smask9, kernels)
  * TernaryTokushige9BankSyms.lean       (named bank entry constants for O(1) kernel expr-hash/eq in bnbSliceTail)
  * TernaryTokushige9BankChecksA..I.lean (9 parallel kernel check shards)
  * TernaryTokushige9BankFacts.lean      (verified facts, smask9_eq_1..25, window kernels, env*_nil)
  * TernaryTokushige9Env1DA/B/C.lean     (shared w=36 1D suffix DAGs r=0..4, 5..9, 10..14 reusing bank1D8)
  * TernaryTokushige9Env1DHi.lean        (shared w=41 1D suffix DAGs r=0..14 for 23 high-mass pure-1D shapes)
  * TernaryTokushige9Env2D00..14.lean    (15 independent shared 2D suffix DAG modules, r=0..14)
  * TernaryTokushige9Shapes1D.lean       (27 new pure-1D shapes: 4 at w=36 + 23 at w=41)
  * TernaryTokushige9JointCert01..24.lean (24 LPT-balanced 2D shape buckets using `bnbSliceTail`)
  * TernaryTokushige9AllShapes.lean      (combines all 1,463 good shapes into `goodShapes9_certified`)
"""

from __future__ import annotations

import argparse
import json
import math
import re
import subprocess
import tempfile
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
THIS_DIR = Path(__file__).resolve().parent
LEAN_DIR = ROOT / "lean/Mathproofs/Combinatorics"
GOOD_TSV = ROOT / "research/ternary-hamming-burning-12/method-limits/problem12-k9/K9-GOOD-SHAPES.tsv"
SHAPES9_LEAN = LEAN_DIR / "TernaryTokushige9Shapes.lean"

K = 9
N = 28
STRIDE = 29
NUM_R = 15
L2D = STRIDE * N  # 812
W1D_LO = 36
W1D_HI = 41
W2D = 36
MAX_2D_S = 25
NUM_BUCKETS = 24


def write_if_changed(path: Path, text: str) -> None:
    if path.exists() and path.read_text() == text:
        return
    path.write_text(text)


FACT = [math.factorial(i) for i in range(N + 1)]


def mult(a: int, b: int, c: int) -> int:
    return FACT[a + b + c] // (FACT[a] * FACT[b] * FACT[c])


def balanced0(s: int) -> tuple[int, int, int]:
    q, r = divmod(s, 3)
    return (q + (1 if r > 0 else 0), q + (1 if r > 1 else 0), q)


def tau_of(s: int) -> int:
    return mult(*balanced0(s))


def enc_list(w: int, xs: list[int]) -> int:
    val = 0
    for x in reversed(xs):
        val = (val << w) + x
    return val


def pack_R(w: int, vec: list[int]) -> int:
    # RstarOf (2^w) vec = enc (2^w) vec.reverse
    val = 0
    for x in vec:
        val = (val << w) + x
    return val


def hex_lit(v: int) -> str:
    return f"0x{v:x}"


def dist1d_vec(m: tuple[int, int, int], h: tuple[int, int, int]) -> list[int]:
    s = h[0] + h[1] + h[2]
    f = [0] * (s + 1)
    m0, m1, m2 = m
    h0, h1, h2 = h
    for x0 in range(min(h0, m0) + 1):
        for x1 in range(min(h0 - x0, m1) + 1):
            x2 = h0 - x0 - x1
            if x2 > m2:
                continue
            mx = mult(x0, x1, x2)
            for y0 in range(min(h1, m0 - x0) + 1):
                for y1 in range(min(h1 - y0, m1 - x1) + 1):
                    y2 = h1 - y0 - y1
                    z0 = m0 - x0 - y0
                    z1 = m1 - x1 - y1
                    z2 = m2 - x2 - y2
                    if y2 < 0 or z0 < 0 or z1 < 0 or z2 < 0:
                        continue
                    f[x0 + y1 + z2] += mx * mult(y0, y1, y2) * mult(z0, z1, z2)
    return f


def dist2d_enc(s: int, m: tuple[int, int, int], h: tuple[int, int, int]) -> int:
    m0, m1, m2 = m
    h0, h1, h2 = h
    acc: dict[int, int] = defaultdict(int)
    for x0 in range(min(h0, m0) + 1):
        for x1 in range(min(h0 - x0, m1) + 1):
            x2 = h0 - x0 - x1
            if x2 > m2:
                continue
            mx = mult(x0, x1, x2)
            for y0 in range(min(h1, m0 - x0) + 1):
                for y1 in range(min(h1 - y0, m1 - x1) + 1):
                    y2 = h1 - y0 - y1
                    z0 = m0 - x0 - y0
                    z1 = m1 - x1 - y1
                    z2 = m2 - x2 - y2
                    if y2 < 0 or z0 < 0 or z1 < 0 or z2 < 0:
                        continue
                    code = STRIDE * (x0 + y1 + z2) + (x1 + y2 + z0)
                    acc[code] += mx * mult(y0, y1, y2) * mult(z0, z1, z2)
    val = 0
    for code, coeff in acc.items():
        val += coeff << (W2D * code)
    return val


def win1d_vec(r: int) -> list[int]:
    i = r + 4
    lo = max(0, K + 1 - i)
    hi = K + i
    return [0 if (lo <= x <= hi) else 1 for x in range(N + 1)]


def win2d_vec(r: int) -> list[int]:
    i = r + 4
    lo = max(0, K + 1 - i)
    hi = K + i
    out = []
    for c in range(L2D + 1):
        x, y = divmod(c, STRIDE)
        z = max(0, N - x - y)
        out.append(0 if (lo <= x <= hi and lo <= y <= hi and lo <= z <= hi) else 1)
    return out


def suf_name(suf: list[int]) -> str:
    return "nil" if not suf else "_".join(str(x) for x in suf)


def sh_name(sh: list[int]) -> str:
    return "_".join(str(x) for x in sh)


def group_runs(xs: list[int]) -> list[tuple[int, int]]:
    out: list[tuple[int, int]] = []
    for x in xs:
        if out and out[-1][0] == x:
            out[-1] = (x, out[-1][1] + 1)
        else:
            out.append((x, 1))
    return out


def extract_accepted136() -> list[list[int]]:
    txt = SHAPES9_LEAN.read_text()
    shapes = [[int(x) for x in m.split(",")] for m in re.findall(r"⟨\[([0-9,\s]+)\]", txt)]
    assert len(shapes) == 136, f"Expected 136 accepted shapes, found {len(shapes)}"
    return shapes


def build_plan(plan_path: Path | None, scratch_dir: Path) -> dict:
    if plan_path is not None and plan_path.exists():
        return json.loads(plan_path.read_text())
    acc_txt = scratch_dir / "accepted136.txt"
    acc = extract_accepted136()
    acc_txt.write_text("\n".join(",".join(str(x) for x in sh) for sh in acc) + "\n")
    bin_path = scratch_dir / "plan_k9_shapes"
    subprocess.run(
        ["g++", "-O3", "-std=c++20", "-o", str(bin_path), str(THIS_DIR / "plan_k9_shapes.cpp")],
        check=True,
    )
    out_json = plan_path if plan_path is not None else (scratch_dir / "plan_k9.json")
    subprocess.run([str(bin_path), str(GOOD_TSV), str(out_json), str(acc_txt)], check=True)
    return json.loads(out_json.read_text())


# ---------------------------------------------------------------------------
# Emitters
# ---------------------------------------------------------------------------

def gen_banks(out_dir: Path) -> dict[int, tuple[int, int]]:
    sizes_2d: dict[int, tuple[int, int]] = {}
    lines = [
        "import Mathproofs.Combinatorics.TernaryTokushigeJointK",
        "import Mathproofs.Combinatorics.TernaryTokushige8Banks",
        "",
        "/-!",
        "# Packed 1D (`w = 41`, `s = 1..28`), 2D + `S₃` (`stride = 29, w = 36`, `s = 1..25`) banks,",
        "# slice masks, and window kernels for k = 9 (n = 28)",
        "",
        "Low-mass 1D shortcuts (`mass < 2 ^ 35`) reuse `Tokushige8.bank1D8` (`w = 36`, `s = 1..25`).",
        "Generated by `research/ternary-hamming-burning-12/tokushige9-lean/generate_tokushige9_shapes.py`.",
        "-/",
        "",
        "namespace Tokushige9",
        "",
        "/-- High-mass 1D banks (`w = 41`) for `s = 1..28`. -/",
    ]
    for s in range(1, N + 1):
        m = balanced0(s)
        vals = sorted({
            enc_list(W1D_HI, dist1d_vec(m, (a, b, s - a - b)))
            for a in range(s + 1)
            for b in range(s - a + 1)
        })
        lines.append(f"def bank1D9Hi_{s} : List Nat := [")
        lines.append("  " + ",\n  ".join(hex_lit(v) for v in vals))
        lines.append("]")
        lines.append("")
    lines += [
        "def bank1D9Hi : Nat → List Nat",
        *[f"  | {s} => bank1D9Hi_{s}" for s in range(1, N + 1)],
        "  | _ => []",
        "",
        "/-- 2D joint banks (`stride = 29, w = 36`) and `S₃`-reduced root banks for `s = 1..25`. -/",
    ]
    for s in range(1, MAX_2D_S + 1):
        m = balanced0(s)
        m_neg = (m[0], m[2], m[1])
        s2: set[int] = set()
        s2s3: set[int] = set()
        for a in range(s + 1):
            for b in range(s - a + 1):
                c = s - a - b
                d0 = dist2d_enc(s, m, (a, b, c))
                s2.add(d0)
                orb = [
                    d0,
                    dist2d_enc(s, m, (c, a, b)),
                    dist2d_enc(s, m, (b, c, a)),
                    dist2d_enc(s, m_neg, (a, c, b)),
                    dist2d_enc(s, m_neg, (b, a, c)),
                    dist2d_enc(s, m_neg, (c, b, a)),
                ]
                s2s3.add(min(orb))
        vals2 = sorted(s2)
        vals_s3 = sorted(s2s3)
        sizes_2d[s] = (len(vals2), len(vals_s3))
        lines.append(f"def bank2D9_{s} : List Nat := [")
        lines.append("  " + ",\n  ".join(hex_lit(v) for v in vals2))
        lines.append("]")
        lines.append(f"def bankS3_9_{s} : List Nat := [")
        lines.append("  " + ",\n  ".join(hex_lit(v) for v in vals_s3))
        lines.append("]")
        lines.append("")
    lines += [
        "def bank2D9 : Nat → List Nat",
        *[f"  | {s} => bank2D9_{s}" for s in range(1, MAX_2D_S + 1)],
        "  | _ => []",
        "",
        "def bankS3_9 : Nat → List Nat",
        *[f"  | {s} => bankS3_9_{s}" for s in range(1, MAX_2D_S + 1)],
        "  | _ => []",
        "",
        "/-- Precomputed slice masks `2 ^ (36 * (29 * s + 1)) - 1` for `bnbSliceRaw` (`s = 1..25`). -/",
    ]
    for s in range(1, MAX_2D_S + 1):
        sm = (1 << (W2D * (STRIDE * s + 1))) - 1
        lines.append(f"def smask9_{s} : Nat := {hex_lit(sm)}")
    lines += [
        "",
        "def smask9 : Nat → Nat",
        *[f"  | {s} => smask9_{s}" for s in range(1, MAX_2D_S + 1)],
        "  | _ => 0",
        "",
        "/-- Precomputed reversed 1D window kernels (`w = 36`, `L = 28`) for `r = 0..14`. -/",
    ]
    for r in range(NUM_R):
        lines.append(f"def win1DKer9_{r} : Nat := {hex_lit(pack_R(W1D_LO, win1d_vec(r)))}")
    lines += [
        "",
        "/-- Precomputed reversed 1D window kernels (`w = 41`, `L = 28`) for `r = 0..14`. -/",
    ]
    for r in range(NUM_R):
        lines.append(f"def win1DKer9Hi_{r} : Nat := {hex_lit(pack_R(W1D_HI, win1d_vec(r)))}")
    lines += [
        "",
        "/-- Precomputed reversed 2D window kernels (`stride = 29`, `w = 36`, `L = 812`) for `r = 0..14`. -/",
    ]
    for r in range(NUM_R):
        lines.append(f"def win2DKer9_{r} : Nat := {hex_lit(pack_R(W2D, win2d_vec(r)))}")
    lines += ["", "end Tokushige9", ""]
    write_if_changed(out_dir / "TernaryTokushige9Banks.lean", "\n".join(lines))
    return sizes_2d


def gen_bank_syms(out_dir: Path, sizes_2d: dict[int, tuple[int, int]]) -> None:
    CHUNK = 32
    lines = [
        "import Mathproofs.Combinatorics.TernaryTokushige9Banks",
        "",
        "/-!",
        "# Named 2D bank constants for k = 9 (O(1) kernel expr-hash/eq in `bnbSliceTail`)",
        "",
        "Wraps every entry of `bank2D9_1..25` and `bankS3_9_1..25` in a named constant via",
        "chunked `List.drop`/`List.getD` (depth <= 32, zero duplicated hex literals) and proves",
        "`bank2D9Sym s = bank2D9 s` and `bankS3_9Sym s = bankS3_9 s` by `rfl`.",
        "",
        "Generated by `research/ternary-hamming-burning-12/tokushige9-lean/generate_tokushige9_shapes.py`.",
        "-/",
        "",
        "namespace Tokushige9",
        "",
    ]
    for s in range(1, MAX_2D_S + 1):
        n2, ns3 = sizes_2d[s]
        for prefix, base_nm, sym_nm, cnt in [
            ("b9", f"bank2D9_{s}", f"bank2D9Sym_{s}", n2),
            ("s9", f"bankS3_9_{s}", f"bankS3_9Sym_{s}", ns3),
        ]:
            n_chunks = (cnt + CHUNK - 1) // CHUNK
            for c in range(n_chunks):
                if c == 0:
                    lines.append(f"def {base_nm}_c0 : List Nat := {base_nm}")
                else:
                    lines.append(f"def {base_nm}_c{c} : List Nat := {base_nm}_c{c - 1}.drop {CHUNK}")
            for i in range(cnt):
                c, j = divmod(i, CHUNK)
                lines.append(f"def {prefix}_{s}_{i} : Nat := {base_nm}_c{c}.getD {j} 0")
            elems = ", ".join(f"{prefix}_{s}_{i}" for i in range(cnt))
            lines.append(f"def {sym_nm} : List Nat := [{elems}]")
            lines.append(f"theorem {sym_nm}_eq : {sym_nm} = {base_nm} := rfl")
            lines.append("")
    lines += [
        "def bank2D9Sym : Nat → List Nat",
        *[f"  | {s} => bank2D9Sym_{s}" for s in range(1, MAX_2D_S + 1)],
        "  | _ => []",
        "",
        "def bankS3_9Sym : Nat → List Nat",
        *[f"  | {s} => bankS3_9Sym_{s}" for s in range(1, MAX_2D_S + 1)],
        "  | _ => []",
        "",
        "theorem bank2D9Sym_eq : ∀ s, bank2D9Sym s = bank2D9 s",
        *[f"  | {s} => bank2D9Sym_{s}_eq" for s in range(1, MAX_2D_S + 1)],
        "  | 0 | _ + 26 => rfl",
        "",
        "theorem bankS3_9Sym_eq : ∀ s, bankS3_9Sym s = bankS3_9 s",
        *[f"  | {s} => bankS3_9Sym_{s}_eq" for s in range(1, MAX_2D_S + 1)],
        "  | 0 | _ + 26 => rfl",
        "",
        "end Tokushige9",
        "",
    ]
    write_if_changed(out_dir / "TernaryTokushige9BankSyms.lean", "\n".join(lines))


def fund_domain_py(s: int) -> list[tuple[int, int, int]]:
    out = []
    for a in range(s + 1):
        for b in range(min(a, s - a) + 1):
            c = s - a - b
            if c <= b:
                out.append((a, b, c))
    return out


def orb6_py(a: int, b: int, c: int) -> list[tuple[int, int, int]]:
    raw = [(a, b, c), (c, a, b), (b, c, a), (a, c, b), (b, a, c), (c, b, a)]
    out = []
    for x in raw:
        if x not in out:
            out.append(x)
    return out


def make_bank_chunks(s: int, n_chunks: int) -> list[tuple[list[tuple[int, int, int]], list[int]]]:
    m = balanced0(s)
    vals2 = sorted({
        dist2d_enc(s, m, (a, b, s - a - b))
        for a in range(s + 1)
        for b in range(s - a + 1)
    })
    idx_of = {v: i for i, v in enumerate(vals2)}
    fd = fund_domain_py(s)
    # Partition fd into n_chunks contiguous slices so chunks.flatMap Prod.fst == fundDomain s
    q, rem = divmod(len(fd), n_chunks)
    slices: list[list[tuple[int, int, int]]] = []
    pos = 0
    for j in range(n_chunks):
        sz = q + (1 if j < rem else 0)
        slices.append(fd[pos : pos + sz])
        pos += sz
    assert pos == len(fd)
    assigned: set[int] = set()
    chunks: list[tuple[list[tuple[int, int, int]], list[int]]] = []
    for sl in slices:
        idxs: list[int] = []
        for a, b, c in sl:
            pts = [(a, b, c), (a, c, b)] if s % 3 == 0 else orb6_py(a, b, c)
            for pt in pts:
                v = dist2d_enc(s, m, pt)
                idx = idx_of[v]
                if idx not in assigned:
                    assigned.add(idx)
                    idxs.append(idx)
        idxs.sort()
        chunks.append((sl, idxs))
    assert len(assigned) == len(vals2), f"s={s}: assigned {len(assigned)} != {len(vals2)}"
    return chunks


def emit_chunked_bank_check(s: int, n_chunks: int) -> list[str]:
    chunks = make_bank_chunks(s, n_chunks)
    out = [f"def jointBank9_{s}_chunks : List (List ColorCounts × List Nat) := ["]
    for j, (sl, idxs) in enumerate(chunks):
        sl_s = "[" + ", ".join(f"({a}, {b}, {c})" for a, b, c in sl) + "]"
        comma = "," if j + 1 < len(chunks) else ""
        out.append(f"  ({sl_s}, {idxs}){comma}")
    out.append("]")
    for j, (sl, idxs) in enumerate(chunks):
        sl_s = "[" + ", ".join(f"({a}, {b}, {c})" for a, b, c in sl) + "]"
        out.append(
            f"theorem jointBank9_{s}_c{j} : jointBankChunkOK 29 36 {s} (bank2D9 {s}) (bankS3_9 {s}) {sl_s} {idxs} = true := by decide +kernel"
        )
    out += [
        f"theorem jointBank9_{s}_fd : (jointBank9_{s}_chunks.flatMap Prod.fst == fundDomain {s}) = true := by decide +kernel",
        f"theorem jointBank9_{s}_idx : (List.range (bank2D9 {s}).length).all (fun i => jointBank9_{s}_chunks.any fun p => p.2.contains i) = true := by decide +kernel",
        f"theorem jointBank9_{s}_s3 : (bankS3_9 {s}).all (fun x => (bank2D9 {s}).contains x) = true := by decide +kernel",
        f"theorem jointBank9_facts_{s} : JointBankFactsK 29 36 bankS3_9 bank2D9 {s} := by",
        f"  refine jointBankFactsK_of_chunks (by decide) jointBank9_{s}_chunks jointBank9_{s}_fd jointBank9_{s}_idx jointBank9_{s}_s3 ?_",
        "  intro p hp",
        f"  simp only [jointBank9_{s}_chunks, List.mem_cons, List.not_mem_nil, or_false] at hp",
        "  rcases hp with " + " | ".join(["rfl"] * len(chunks)),
    ]
    for j in range(len(chunks)):
        out.append(f"  · exact jointBank9_{s}_c{j}")
    return out


def gen_bank_checks_and_facts(out_dir: Path) -> None:
    shards = [
        ("A", "2D banks s = 1..17", [
            f"theorem jointBank9_ok_{s} : jointBankAllOK 29 36 {s} (bank2D9 {s}) (bankS3_9 {s}) = true := by decide +kernel"
            for s in range(1, 18)
        ]),
        ("B", "2D banks s = 18..19", [
            f"theorem jointBank9_ok_{s} : jointBankAllOK 29 36 {s} (bank2D9 {s}) (bankS3_9 {s}) = true := by decide +kernel"
            for s in (18, 19)
        ]),
        ("C", "2D banks s = 20..21 (s=21 chunked)", [
            "theorem jointBank9_ok_20 : jointBankAllOK 29 36 20 (bank2D9 20) (bankS3_9 20) = true := by decide +kernel",
            "",
            *emit_chunked_bank_check(21, 4),
        ]),
        ("D", "2D bank s = 22 (6 chunks)", emit_chunked_bank_check(22, 6)),
        ("E", "2D bank s = 23 (7 chunks)", emit_chunked_bank_check(23, 7)),
        ("F", "2D bank s = 24 (4 chunks)", emit_chunked_bank_check(24, 4)),
        ("G", "2D bank s = 25 (9 chunks)", emit_chunked_bank_check(25, 9)),
        ("H", "1D w=41 banks s = 1..25", [
            f"theorem bank1D9Hi_ok_{s} : bank1DAllOK 41 {s} (bank1D9Hi {s}) = true := by decide +kernel"
            for s in range(1, 26)
        ]),
        ("I", "1D w=41 banks s = 26..28", [
            f"theorem bank1D9Hi_ok_{s} : bank1DAllOK 41 {s} (bank1D9Hi {s}) = true := by decide +kernel"
            for s in (26, 27, 28)
        ]),
    ]
    for tag, desc, body in shards:
        slines = [
            "import Mathproofs.Combinatorics.TernaryTokushige9Banks",
            "",
            "/-!",
            f"# Bank kernel checks for k = 9, shard {tag} ({desc})",
            "",
            "Generated by `research/ternary-hamming-burning-12/tokushige9-lean/generate_tokushige9_shapes.py`.",
            "-/",
            "",
            "namespace Tokushige9",
            "",
            "open TernaryContingency TokushigeJointK",
            "",
            *body,
            "",
            "end Tokushige9",
            "",
        ]
        write_if_changed(out_dir / f"TernaryTokushige9BankChecks{tag}.lean", "\n".join(slines))

    lines = [
        *[f"import Mathproofs.Combinatorics.TernaryTokushige9BankChecks{t}" for t in "ABCDEFGHI"],
        "import Mathproofs.Combinatorics.TernaryTokushige8BankFacts",
        "",
        "/-!",
        "# Verified bank facts, slice mask identities, and window kernels for k = 9",
        "",
        "Generated by `research/ternary-hamming-burning-12/tokushige9-lean/generate_tokushige9_shapes.py`.",
        "-/",
        "",
        "namespace Tokushige9",
        "",
        "open TernaryCover TernaryContingency TokushigeProduct TokushigeJointBlocks",
        "open Tokushige7 Tokushige1DEnv TokushigeJoint TokushigeJointEnv TokushigeJointK",
        "open Tokushige8",
        "",
        "/-- All 1D high-mass bank facts `1 ≤ s ≤ 28` at `w = 41`. -/",
        "theorem bank1DFacts9Hi_all (s : Nat) (h1 : 1 ≤ s) (h2 : s ≤ 28) : Bank1DFactsK 41 bank1D9Hi s := by",
        "  rcases (show " + " ∨ ".join(f"s = {s}" for s in range(1, N + 1)) + " by omega) with",
        "    " + " | ".join(["rfl"] * N),
    ]
    for s in range(1, N + 1):
        lines.append(f"  · exact bank1DFactsK_of_allOK bank1D9Hi_ok_{s}")
    lines += [
        "",
        "/-- All 2D joint + `S₃` bank facts `1 ≤ s ≤ 25` (`stride = 29, w = 36`). -/",
        "theorem jointBankFacts9_all (s : Nat) (h1 : 1 ≤ s) (h2 : s ≤ 25) :",
        "    JointBankFactsK 29 36 bankS3_9 bank2D9 s := by",
        "  rcases (show " + " ∨ ".join(f"s = {s}" for s in range(1, MAX_2D_S + 1)) + " by omega) with",
        "    " + " | ".join(["rfl"] * MAX_2D_S),
    ]
    for s in range(1, MAX_2D_S + 1):
        if s >= 21:
            lines.append(f"  · exact jointBank9_facts_{s}")
        else:
            lines.append(f"  · exact jointBankFactsK_of_allOK (by decide) jointBank9_ok_{s}")
    lines += [
        "",
        "theorem bank1DFacts9Hi_of_list {xs : List Nat}",
        "    (hok : xs.all (fun s => decide (1 ≤ s ∧ s ≤ 28)) = true) :",
        "    ∀ s ∈ xs, Bank1DFactsK 41 bank1D9Hi s := fun s hs =>",
        "  let h := mem_range_of_all hok s hs; bank1DFacts9Hi_all s h.1 h.2",
        "",
        "theorem jointBankFacts9_of_list {xs : List Nat}",
        "    (hok : xs.all (fun s => decide (1 ≤ s ∧ s ≤ 25)) = true) :",
        "    ∀ s ∈ xs, JointBankFactsK 29 36 bankS3_9 bank2D9 s := fun s hs =>",
        "  let h := mem_range_of_all hok s hs; jointBankFacts9_all s h.1 h.2",
        "",
        "/-- Precomputed slice mask identities `smask9 s = 2 ^ (36 * (29 * s + 1)) - 1` (`s = 1..25`). -/",
    ]
    for s in range(1, MAX_2D_S + 1):
        lines.append(
            f"theorem smask9_eq_{s} : smask9 {s} = 2 ^ (36 * (29 * {s} + 1)) - 1 := by decide +kernel"
        )
    lines += [
        "",
        "/-- Base `EnvSuffixOK` nodes for 1D `w = 36` windows `r = 0..14` (`L = 28`, reusing `bank1D8`). -/",
    ]
    for r in range(NUM_R):
        lines.append(
            f"theorem win1DKer9_{r}_eq : win1DKer9_{r} = RstarOf (2 ^ 36) (win1DKernel 9 {r}) := by"
        )
        lines.append("  rw [← win1DKernelFast_eq]; decide +kernel")
        lines.append(
            f"theorem env1D9_r{r}_nil : EnvSuffixOK 36 28 (RstarOf (2 ^ 36) (win1DKernel 9 {r})) id tauOf bank1D8 [] 28 1 win1DKer9_{r} := by"
        )
        lines.append(f"  rw [← win1DKer9_{r}_eq]; exact envSuffixOK_nil (by decide +kernel)")
    lines += [
        "",
        "/-- Base `EnvSuffixOK` nodes for 1D `w = 41` windows `r = 0..14` (`L = 28`, `bank1D9Hi`). -/",
    ]
    for r in range(NUM_R):
        lines.append(
            f"theorem win1DKer9Hi_{r}_eq : win1DKer9Hi_{r} = RstarOf (2 ^ 41) (win1DKernel 9 {r}) := by"
        )
        lines.append("  rw [← win1DKernelFast_eq]; decide +kernel")
        lines.append(
            f"theorem env1D9Hi_r{r}_nil : EnvSuffixOK 41 28 (RstarOf (2 ^ 41) (win1DKernel 9 {r})) id tauOf bank1D9Hi [] 28 1 win1DKer9Hi_{r} := by"
        )
        lines.append(f"  rw [← win1DKer9Hi_{r}_eq]; exact envSuffixOK_nil (by decide +kernel)")
    lines += [
        "",
        "/-- Base `EnvSuffixOK` nodes for 2D windows `r = 0..14` (`stride = 29, w = 36, L = 812`). -/",
    ]
    for r in range(NUM_R):
        lines.append(
            f"theorem win2DKer9_{r}_eq : win2DKer9_{r} = win2DKernel 9 29 36 {r} := by"
        )
        lines.append("  rw [← win2DKernelFast_eq]; decide +kernel")
        lines.append(
            f"theorem env2D9_r{r}_nil : EnvSuffixOK 36 812 (win2DKernel 9 29 36 {r}) (fun s => 29 * s) tauOf bank2D9 [] 812 1 win2DKer9_{r} := by"
        )
        lines.append(f"  rw [← win2DKer9_{r}_eq]; exact envSuffixOK_nil (by decide +kernel)")
    lines += ["", "end Tokushige9", ""]
    write_if_changed(out_dir / "TernaryTokushige9BankFacts.lean", "\n".join(lines))


def gen_env1d_lo(out_dir: Path, dag1d_lo: list[dict]) -> None:
    by_r: dict[int, list[dict]] = defaultdict(list)
    for node in dag1d_lo:
        if node["suf"]:
            by_r[node["r"]].append(node)
    for mod_tag, rs in [("A", range(0, 5)), ("B", range(5, 10)), ("C", range(10, NUM_R))]:
        lines = [
            "import Mathproofs.Combinatorics.TernaryTokushige9BankFacts",
            "",
            "/-!",
            f"# Shared 1D suffix DAG envelopes (`w = 36`) for k = 9, windows r = {rs.start}..{rs.stop - 1}",
            "",
            "Generated by `research/ternary-hamming-burning-12/tokushige9-lean/generate_tokushige9_shapes.py`.",
            "-/",
            "",
            "namespace Tokushige9",
            "",
            "open TernaryCover TernaryContingency TokushigeProduct TokushigeJointBlocks",
            "open Tokushige7 Tokushige1DEnv TokushigeJoint TokushigeJointEnv TokushigeJointK Tokushige8",
            "",
        ]
        for r in rs:
            for node in by_r[r]:
                suf = node["suf"]
                E = node["E"]
                s = suf[0]
                tail = suf[1:]
                pref = N - sum(suf)
                M = 1
                for x in suf:
                    M *= tau_of(x)
                Rval = pack_R(W1D_LO, E)
                nm = f"r1D9_r{r}_{suf_name(suf)}"
                tnm = f"env1D9_r{r}_{suf_name(suf)}"
                pnm = f"env1D9_r{r}_{suf_name(tail)}"
                lines.append(f"def {nm} : Nat := {hex_lit(Rval)}")
                lines.append(
                    f"theorem {tnm} : EnvSuffixOK 36 28 (RstarOf (2 ^ 36) (win1DKernel 9 {r})) id tauOf bank1D8 {suf} {pref} {M} {nm} :="
                )
                lines.append(
                    f"  envSuffixOK_cons_at (by decide) {pnm} {tau_of(s)} (by decide) (by decide) (by decide) (by decide +kernel)"
                )
        lines += ["", "end Tokushige9", ""]
        write_if_changed(out_dir / f"TernaryTokushige9Env1D{mod_tag}.lean", "\n".join(lines))


def gen_env1d_hi(out_dir: Path, dag1d_hi: list[dict]) -> None:
    lines = [
        "import Mathproofs.Combinatorics.TernaryTokushige9BankFacts",
        "",
        "/-!",
        "# Shared 1D suffix DAG envelopes (`w = 41`) for the 23 high-mass pure-1D shapes of k = 9",
        "",
        "Generated by `research/ternary-hamming-burning-12/tokushige9-lean/generate_tokushige9_shapes.py`.",
        "-/",
        "",
        "namespace Tokushige9",
        "",
        "open TernaryCover TernaryContingency TokushigeProduct TokushigeJointBlocks",
        "open Tokushige7 Tokushige1DEnv TokushigeJoint TokushigeJointEnv TokushigeJointK Tokushige8",
        "",
    ]
    for node in dag1d_hi:
        suf = node["suf"]
        if not suf:
            continue
        r = node["r"]
        E = node["E"]
        s = suf[0]
        tail = suf[1:]
        pref = N - sum(suf)
        M = 1
        for x in suf:
            M *= tau_of(x)
        Rval = pack_R(W1D_HI, E)
        nm = f"r1D9Hi_r{r}_{suf_name(suf)}"
        tnm = f"env1D9Hi_r{r}_{suf_name(suf)}"
        pnm = f"env1D9Hi_r{r}_{suf_name(tail)}"
        lines.append(f"def {nm} : Nat := {hex_lit(Rval)}")
        lines.append(
            f"theorem {tnm} : EnvSuffixOK 41 28 (RstarOf (2 ^ 41) (win1DKernel 9 {r})) id tauOf bank1D9Hi {suf} {pref} {M} {nm} :="
        )
        lines.append(
            f"  envSuffixOK_cons_at (by decide) {pnm} {tau_of(s)} (by decide) (by decide) (by decide) (by decide +kernel)"
        )
    lines += ["", "end Tokushige9", ""]
    write_if_changed(out_dir / "TernaryTokushige9Env1DHi.lean", "\n".join(lines))


def gen_env2d(out_dir: Path, dag2d: list[dict]) -> None:
    by_r: dict[int, list[dict]] = defaultdict(list)
    for node in dag2d:
        if node["suf"]:
            by_r[node["r"]].append(node)
    for r in range(NUM_R):
        nodes = by_r[r]
        lines = [
            "import Mathproofs.Combinatorics.TernaryTokushige9BankFacts",
            "",
            "/-!",
            f"# Shared 2D suffix DAG envelopes (`stride = 29, w = 36`) for k = 9, window r = {r} ({len(nodes)} nodes)",
            "",
            "Generated by `research/ternary-hamming-burning-12/tokushige9-lean/generate_tokushige9_shapes.py`.",
            "-/",
            "",
            "namespace Tokushige9",
            "",
            "open TernaryCover TernaryContingency TokushigeProduct TokushigeJointBlocks",
            "open Tokushige7 Tokushige1DEnv TokushigeJoint TokushigeJointEnv TokushigeJointK Tokushige8",
            "",
        ]
        for node in nodes:
            suf = node["suf"]
            E = node["E"]
            s = suf[0]
            tail = suf[1:]
            pref = STRIDE * (N - sum(suf))
            M = 1
            for x in suf:
                M *= tau_of(x)
            Rval = pack_R(W2D, E)
            nm = f"r2D9_r{r}_{suf_name(suf)}"
            tnm = f"env2D9_r{r}_{suf_name(suf)}"
            pnm = f"env2D9_r{r}_{suf_name(tail)}"
            lines.append(f"def {nm} : Nat := {hex_lit(Rval)}")
            lines.append(
                f"theorem {tnm} : EnvSuffixOK 36 812 (win2DKernel 9 29 36 {r}) (fun s => 29 * s) tauOf bank2D9 {suf} {pref} {M} {nm} :="
            )
            lines.append(
                f"  envSuffixOK_cons_at (by decide) {pnm} {tau_of(s)} (by decide) (by decide) (by decide) (by decide +kernel)"
            )
        lines += ["", "end Tokushige9", ""]
        write_if_changed(out_dir / f"TernaryTokushige9Env2D{r:02d}.lean", "\n".join(lines))


def emit_shape_proof(sp: dict, lines: list[str], is_hi1d: bool = False) -> None:
    sh = sp["sh"]
    ord_sh = sp["ord"]
    sn = sh_name(sh)
    head = ord_sh[0]
    tail = ord_sh[1:]
    tgroups = group_runs(tail)
    bounds = [w["bound"] for w in sp["wins"]]

    bnb_thms: dict[int, tuple[str, str]] = {}
    for w in sp["wins"]:
        if w["mode"] == "2dbnb":
            r = w["r"]
            b = w["bound"]
            slvls_entries = []
            pref = 0
            for i, s in enumerate(ord_sh):
                is_new = "true" if (i == 0 or i == 1 or ord_sh[i] != ord_sh[i - 1]) else "false"
                bnk = f"bankS3_9Sym {s}" if i == 0 else f"bank2D9Sym {s}"
                prev_sh = W2D * pref
                deg_sh = W2D * (STRIDE * s)
                pref += STRIDE * s
                rem = ord_sh[i + 1 :]
                Rnext = f"win2DKer9_{r}" if not rem else f"r2D9_r{r}_{suf_name(rem)}"
                slvls_entries.append(f"({is_new}, {prev_sh}, {deg_sh}, smask9 {s}, {bnk}, {Rnext})")
            lvl_def = f"slvls9_{sn}_r{r}"
            bnb_thm = f"bnbOK9_{sn}_r{r}"
            lines.append(f"def {lvl_def} : List SliceLvl := [{', '.join(slvls_entries)}]")
            lines.append(
                f"theorem {bnb_thm} : bnbSliceTail 0xfffffffff {b} {lvl_def} [] 1 = true := by decide +kernel"
            )
            bnb_thms[r] = (lvl_def, bnb_thm)

    lines.append(f"theorem shapeCert9_{sn} : ShapeCertified 9 {sh} := by")
    lines.append(f"  refine shapeCertified_of_bounds (bounds := {bounds}) (by decide) (by decide) ?_")
    lines.append("  intro bs m hbs hsh hm r hr e he")
    lines.append(
        f"  have hperm : ({ord_sh} : List Nat).Perm (shapeOf fun b => bs.count b) := hsh.symm ▸ perm_of_listPermOK (xs := {ord_sh}) (ys := {sh}) (by decide)"
    )
    has_1d = any(w["mode"] == "1d" for w in sp["wins"])
    has_2d = any(w["mode"] != "1d" for w in sp["wins"])
    if has_1d:
        if is_hi1d:
            lines.append(
                f"  have hb1 : ∀ s ∈ ({ord_sh} : List Nat), Bank1DFactsK 41 bank1D9Hi s := bank1DFacts9Hi_of_list (by decide)"
            )
        else:
            lines.append(
                f"  have hb1 : ∀ s ∈ ({ord_sh} : List Nat), Bank1DFactsK 36 bank1D8 s := bank1DFacts8_of_list (by decide)"
            )
    if has_2d:
        lines.append(
            f"  have hb2 : ∀ s ∈ ({ord_sh} : List Nat), JointBankFactsK 29 36 bankS3_9 bank2D9 s := jointBankFacts9_of_list (by decide)"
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
            env_nm = f"env1D9Hi_r{r}_{suf_name(tail)}" if is_hi1d else f"env1D9_r{r}_{suf_name(tail)}"
            lines.append(
                f"  · exact win1D_bound_of_dag (k := 9) (r := {r}) (bound := {b1}) (by decide) hb1 {env_nm} (by decide) (by decide) (by decide +kernel) bs m e hbs he hperm hm"
            )
        elif w["mode"] == "2d0":
            env_nm = f"env2D9_r{r}_{suf_name(tail)}"
            lines.append(
                f"  · exact win2D_bound_of_dag0_at (k := 9) (stride := 29) (w2d := 36) (r := {r}) (bound := {b}) (by decide) (by decide) hb2 {env_nm} (by decide) (by decide) (by decide) (by decide +kernel) bs m e hbs he hperm hm"
            )
        else:
            chain_expr = "SliceDAGChain.nil"
            for i in range(len(ord_sh) - 1, -1, -1):
                s = ord_sh[i]
                rem = ord_sh[i + 1 :]
                env_nm = f"env2D9_r{r}_{suf_name(rem)}"
                chain_expr = (
                    f"sliceDAGChain_cons_at {env_nm} ({chain_expr}) (by decide) (by decide) (by decide) smask9_eq_{s} (by decide) (by decide)"
                )
            tg_str = "[" + ", ".join(f"({s}, {c})" for s, c in tgroups) + "]"
            _, bnb_thm = bnb_thms[r]
            lines.append(
                f"  · exact win2D_bound_of_bnbSliceTail_sym (k := 9) (stride := 29) (w2d := 36) (r := {r}) (head := {head}) (M0 := {sp['mass']}) (tailGroups := {tg_str}) (bound := {b}) (by decide) (by decide) bankS3_9Sym_eq bank2D9Sym_eq hb2 ({chain_expr}) rfl (by decide) {bnb_thm} bs m e hbs he hperm hm"
            )
    lines.append("")


def gen_shapes1d(out_dir: Path, pure1d_plans: list[dict]) -> None:
    lines = [
        "import Mathproofs.Combinatorics.TernaryTokushige9Env1DA",
        "import Mathproofs.Combinatorics.TernaryTokushige9Env1DB",
        "import Mathproofs.Combinatorics.TernaryTokushige9Env1DC",
        "import Mathproofs.Combinatorics.TernaryTokushige9Env1DHi",
        "",
        "/-!",
        f"# Certification of the {len(pure1d_plans)} remaining pure-1D shapes for k = 9",
        "",
        "Generated by `research/ternary-hamming-burning-12/tokushige9-lean/generate_tokushige9_shapes.py`.",
        "-/",
        "",
        "namespace Tokushige9",
        "",
        "open Tokushige7 Tokushige1DEnv TokushigeJoint TokushigeJointK Tokushige8",
        "",
    ]
    for sp in pure1d_plans:
        is_hi = sp["mass"] >= (1 << 35) or max(sp["sh"]) > MAX_2D_S
        emit_shape_proof(sp, lines, is_hi1d=is_hi)
    sh_list = [sp["sh"] for sp in pure1d_plans]
    lines.append(f"def new1DShapes9 : List (List Nat) := {sh_list}")
    lines.append("")
    lines.append("theorem new1DShapes9_certified : ∀ sh ∈ new1DShapes9, ShapeCertified 9 sh := by")
    lines.append("  intro sh hsh")
    lines.append("  simp only [new1DShapes9, List.mem_cons, List.not_mem_nil, or_false] at hsh")
    lines.append("  rcases hsh with " + " | ".join(["rfl"] * len(pure1d_plans)))
    for sp in pure1d_plans:
        lines.append(f"  · exact shapeCert9_{sh_name(sp['sh'])}")
    lines += ["", "end Tokushige9", ""]
    write_if_changed(out_dir / "TernaryTokushige9Shapes1D.lean", "\n".join(lines))


def gen_joint_certs(out_dir: Path, plans2d: list[dict]) -> list[list[dict]]:
    weighted = sorted(
        plans2d,
        key=lambda sp: (-(sum(w["mults"] for w in sp["wins"]) + 500), sp["sh"]),
    )
    buckets: list[list[dict]] = [[] for _ in range(NUM_BUCKETS)]
    loads = [0] * NUM_BUCKETS
    for sp in weighted:
        idx = min(range(NUM_BUCKETS), key=lambda i: (loads[i], i))
        buckets[idx].append(sp)
        loads[idx] += sum(w["mults"] for w in sp["wins"]) + 500

    for idx, bkt in enumerate(buckets, start=1):
        bkt.sort(key=lambda sp: sp["sh"])
        tot_m = sum(sum(w["mults"] for w in sp["wins"]) for sp in bkt)
        used_1d_a = any(w["mode"] == "1d" and w["r"] < 5 for sp in bkt for w in sp["wins"])
        used_1d_b = any(w["mode"] == "1d" and 5 <= w["r"] < 10 for sp in bkt for w in sp["wins"])
        used_1d_c = any(w["mode"] == "1d" and w["r"] >= 10 for sp in bkt for w in sp["wins"])
        used_2d_rs = sorted({w["r"] for sp in bkt for w in sp["wins"] if w["mode"] != "1d"})
        lines = [
            "import Mathproofs.Combinatorics.TernaryTokushigeSliceBnB",
            "import Mathproofs.Combinatorics.TernaryTokushige9BankSyms",
        ]
        if used_1d_a:
            lines.append("import Mathproofs.Combinatorics.TernaryTokushige9Env1DA")
        if used_1d_b:
            lines.append("import Mathproofs.Combinatorics.TernaryTokushige9Env1DB")
        if used_1d_c:
            lines.append("import Mathproofs.Combinatorics.TernaryTokushige9Env1DC")
        for r in used_2d_rs:
            lines.append(f"import Mathproofs.Combinatorics.TernaryTokushige9Env2D{r:02d}")
        if len(lines) == 2:
            lines.append("import Mathproofs.Combinatorics.TernaryTokushige9BankFacts")
        lines += [
            "",
            "/-!",
            f"# Joint 2D shape certificates for k = 9, bucket {idx:02d} ({len(bkt)} shapes, {tot_m} BnB mults)",
            "",
            "Generated by `research/ternary-hamming-burning-12/tokushige9-lean/generate_tokushige9_shapes.py`.",
            "-/",
            "",
            "namespace Tokushige9",
            "",
            "open TernaryCover TernaryContingency TokushigeProduct TokushigeJointBlocks",
            "open Tokushige7 Tokushige1DEnv TokushigeJoint TokushigeJointEnv TokushigeJointK",
            "open Tokushige8 TokushigeSliceBnB",
            "",
        ]
        for sp in bkt:
            emit_shape_proof(sp, lines, is_hi1d=False)
        sh_list = [sp["sh"] for sp in bkt]
        lines.append(f"def jointShapes9_{idx:02d} : List (List Nat) := [")
        lines.append("  " + ",\n  ".join(str(s) for s in sh_list))
        lines.append("]")
        lines.append("")
        lines.append(
            f"theorem jointShapes9_{idx:02d}_certified : ∀ sh ∈ jointShapes9_{idx:02d}, ShapeCertified 9 sh := by"
        )
        lines.append("  intro sh hsh")
        lines.append(
            f"  simp only [jointShapes9_{idx:02d}, List.mem_cons, List.not_mem_nil, or_false] at hsh"
        )
        lines.append("  rcases hsh with " + " | ".join(["rfl"] * len(bkt)))
        for sp in bkt:
            lines.append(f"  · exact shapeCert9_{sh_name(sp['sh'])}")
        lines += ["", "end Tokushige9", ""]
        write_if_changed(out_dir / f"TernaryTokushige9JointCert{idx:02d}.lean", "\n".join(lines))
    return buckets


def gen_all_shapes(out_dir: Path, acc136: list[list[int]], pure1d_plans: list[dict], buckets: list[list[dict]]) -> None:
    lines = [
        "import Mathproofs.Combinatorics.TernaryTokushige9Shapes",
        "import Mathproofs.Combinatorics.TernaryTokushige9Shapes1D",
        *[f"import Mathproofs.Combinatorics.TernaryTokushige9JointCert{i:02d}" for i in range(1, NUM_BUCKETS + 1)],
        "",
        "/-!",
        "# Complete certification of all 1,463 good shapes for k = 9",
        "",
        "Combines the 136 Tranche-4 1D shapes (`acceptedShapes9`), the 27 remaining pure-1D shapes",
        "(`new1DShapes9`), and all 1,300 2D joint shapes (`jointShapes9_01..24`) into",
        "`goodShapes9_certified : ∀ sh ∈ goodShapes9, ShapeCertified 9 sh`.",
        "",
        "Generated by `research/ternary-hamming-burning-12/tokushige9-lean/generate_tokushige9_shapes.py`.",
        "-/",
        "",
        "namespace Tokushige9",
        "",
        "open Tokushige7 Tokushige1DEnv TokushigeJoint TokushigeJointK",
        "",
        "/-- Bucket-indexed view of all 1,463 certified shapes for `k = 9` (for fast `O(1)`-bucket lookup). -/",
        "def shapeBucket9 : Nat → List (List Nat)",
        "  | 0 => acceptedShapes9",
        "  | 1 => new1DShapes9",
        *[f"  | {i + 1} => jointShapes9_{i:02d}" for i in range(1, NUM_BUCKETS + 1)],
        "  | _ => []",
        "",
        "/-- All 1,463 certified shapes for `k = 9`. -/",
        "def goodShapes9 : List (List Nat) :=",
        "  acceptedShapes9 ++ new1DShapes9 ++",
        "  " + " ++ ".join(f"jointShapes9_{i:02d}" for i in range(1, NUM_BUCKETS + 1)),
        "",
        "/-- Every one of the 136 Tranche-4 1D shapes is `ShapeCertified 9`. -/",
        "theorem acceptedShapes9_shapeCertified : ∀ sh ∈ acceptedShapes9, ShapeCertified 9 sh := by",
        "  intro sh hsh",
        "  rw [acceptedShapes9_eq] at hsh",
        "  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hsh",
        "  have hok := accepted9_ok c hc",
        "  exact shapeCertified_of_env1DCert winKernels9_eq hok Tokushige7.bankFacts_all",
        "",
        "/-- Every shape in `shapeBucket9 b` is `ShapeCertified 9`. -/",
        "theorem shapeBucket9_certified (b : Nat) : ∀ sh ∈ shapeBucket9 b, ShapeCertified 9 sh := by",
        "  match b with",
        "  | 0 => exact acceptedShapes9_shapeCertified",
        "  | 1 => exact new1DShapes9_certified",
        *[f"  | {i + 1} => exact jointShapes9_{i:02d}_certified" for i in range(1, NUM_BUCKETS + 1)],
        "  | _ + 26 => intro sh h; cases h",
        "",
        "/-- **All 1,463 good shapes of `k = 9` satisfy `ShapeCertified 9`.** -/",
        "theorem goodShapes9_certified : ∀ sh ∈ goodShapes9, ShapeCertified 9 sh := by",
        "  intro sh hsh",
        "  unfold goodShapes9 at hsh",
        "  simp only [List.mem_append] at hsh",
    ]

    def unpack_expr(n: int) -> str:
        if n == 0:
            return "h"
        return f"({unpack_expr(n - 1)} | h)"

    lines.append(f"  rcases hsh with {unpack_expr(NUM_BUCKETS + 1)}")
    lines.append("  · exact acceptedShapes9_shapeCertified sh h")
    lines.append("  · exact new1DShapes9_certified sh h")
    for i in range(1, NUM_BUCKETS + 1):
        lines.append(f"  · exact jointShapes9_{i:02d}_certified sh h")
    lines += ["", "end Tokushige9", ""]
    write_if_changed(out_dir / "TernaryTokushige9AllShapes.lean", "\n".join(lines))


def main() -> None:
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

    acc136 = extract_accepted136()
    pure1d_plans = [sp for sp in plan["shapes"] if sp["pure1d"]]
    plans2d = [sp for sp in plan["shapes"] if not sp["pure1d"]]
    assert len(acc136) + len(pure1d_plans) + len(plans2d) == 1463

    # Partition dag1d into lo (w=36, used by 2d shapes & 4 low-mass pure1d) and hi (w=41, used by 23 high-mass pure1d)
    hi_keys: set[tuple[int, tuple[int, ...]]] = set()
    lo_keys: set[tuple[int, tuple[int, ...]]] = set()
    for sp in pure1d_plans:
        is_hi = sp["mass"] >= (1 << 35) or max(sp["sh"]) > MAX_2D_S
        tgt = hi_keys if is_hi else lo_keys
        ord_sh = sp["ord"]
        for w in sp["wins"]:
            r = w["r"]
            for i in range(1, len(ord_sh)):
                tgt.add((r, tuple(ord_sh[i:])))
    for sp in plans2d:
        ord_sh = sp["ord"]
        for w in sp["wins"]:
            if w["mode"] == "1d":
                r = w["r"]
                for i in range(1, len(ord_sh)):
                    lo_keys.add((r, tuple(ord_sh[i:])))

    dag1d_lo = [n for n in plan["dag1d"] if (n["r"], tuple(n["suf"])) in lo_keys]
    dag1d_hi = [n for n in plan["dag1d"] if (n["r"], tuple(n["suf"])) in hi_keys]

    sizes_2d = gen_banks(args.out_dir)
    gen_bank_syms(args.out_dir, sizes_2d)
    gen_bank_checks_and_facts(args.out_dir)
    gen_env1d_lo(args.out_dir, dag1d_lo)
    gen_env1d_hi(args.out_dir, dag1d_hi)
    gen_env2d(args.out_dir, plan["dag2d"])
    gen_shapes1d(args.out_dir, pure1d_plans)
    buckets = gen_joint_certs(args.out_dir, plans2d)
    gen_all_shapes(args.out_dir, acc136, pure1d_plans, buckets)
    print(
        f"Generated all k=9 shape modules in {args.out_dir}: "
        f"136 reused + {len(pure1d_plans)} new1d + {len(plans2d)} 2d across {NUM_BUCKETS} buckets "
        f"(dag1d_lo={len(dag1d_lo)}, dag1d_hi={len(dag1d_hi)}, dag2d={len(plan['dag2d'])})"
    )
    for i, bkt in enumerate(buckets, start=1):
        tm = sum(sum(w["mults"] for w in sp["wins"]) for sp in bkt)
        print(f"  JointCert{i:02d}: {len(bkt):3d} shapes, {tm:7d} BnB mults")


if __name__ == "__main__":
    main()
