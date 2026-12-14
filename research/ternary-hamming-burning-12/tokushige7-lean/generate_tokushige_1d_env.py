#!/usr/bin/env python3
"""Generate 1D adjoint upper-envelope shape certificates for Tokushige's problem at k = 8 and k = 9.

Reuses the already-verified one-colour banks `Tokushige7.bankOf7` (`1 <= s <= 22`, base `B = 2^36`)
and the `k`-parametric soundness module `TernaryTokushige1DEnv` (which builds on
`TernaryTokushigeJointEnv.ip_convNest_le_of_envChain`).

For each `k in {8, 9}` (word length `n = 3k + 1`, `2k - 3` nontrivial later bands), every partition
of `n` into at most 9 parts of size `1 <= s <= 22` with product mass `M < 2^35` is tested by exact
1D Bellman dynamic programming across all `2k - 3` later windows. Whenever `3 * sum_r R0[r] < M`,
the script verifies `envChainOK` bit-for-bit using the exact SWAR arithmetic of
`TernaryTokushigeJointEnv` and emits:

  * `lean/Mathproofs/Combinatorics/TernaryTokushige8Shapes.lean` (180 shapes, 450,288 raw profiles)
  * `lean/Mathproofs/Combinatorics/TernaryTokushige9Shapes.lean` (136 shapes, 253,638 raw profiles)

Usage:
    python3 generate_tokushige_1d_env.py <repo>/lean
"""
from __future__ import annotations

import argparse
import collections
import math
import re
import sys
from pathlib import Path

sys.set_int_max_str_digits(0)

W = 36
B = 1 << W
H = 1 << (W - 1)
MAX_PART = 22
CHUNK_SIZE = 25


def balanced(s: int) -> tuple[int, int, int]:
    q, r = divmod(s, 3)
    return (q, q + int(r == 2), q + int(r > 0))


def multinomial(a: int, b: int, c: int) -> int:
    return math.comb(a + b + c, a) * math.comb(b + c, b)


def tau(s: int) -> int:
    return multinomial(*balanced(s))


def load_banks_from_lean(lean_dir: Path) -> dict[int, list[int]]:
    """Read exact packed `bank1..bank22` from `TernaryTokushige7Banks.lean`."""
    src = (lean_dir / "Mathproofs/Combinatorics/TernaryTokushige7Banks.lean").read_text()
    banks: dict[int, list[int]] = {}
    for s in range(1, MAX_PART + 1):
        m = re.search(rf"^def bank{s}\s*:\s*List Nat\s*:=\s*\[([^\]]*)\]", src, re.M)
        if not m:
            raise RuntimeError(f"Could not find bank{s} in TernaryTokushige7Banks.lean")
        vals = [int(tok.strip()) for tok in m.group(1).split(",") if tok.strip()]
        banks[s] = vals
    return banks


def unpack_1d(x: int, length: int) -> list[int]:
    out = []
    for _ in range(length):
        out.append(x & (B - 1))
        x >>= W
    assert x == 0
    return out


def pack_rev(vec: list[int]) -> int:
    """`RstarOf (2^W) vec`: lane `u` holds `vec[len - 1 - u]`."""
    L = len(vec) - 1
    acc = 0
    for i, v in enumerate(vec):
        acc += v << (W * (L - i))
    return acc


def ones_vec(n: int) -> int:
    return ((1 << (W * n)) - 1) // (B - 1) if n > 0 else 0


def swar_le_mask(n: int, a: int, b: int) -> bool:
    hi = H * ones_vec(n)
    return ((b + hi - a) & hi) == hi


def env_valid(n: int, m: int, r: int) -> bool:
    if m >= H:
        return False
    if (r >> (W * n)) != 0:
        return False
    hi = H * ones_vec(n)
    if (r & hi) != 0:
        return False
    return swar_le_mask(n, r, m * ones_vec(n))


def env_step_ok(deg: int, tau_s: int, pref: int, m_next: int, r: int, r_next: int, bank: list[int]) -> bool:
    m_cur = tau_s * m_next
    if not env_valid(pref + 1, m_cur, r):
        return False
    mask = (1 << (W * (pref + 1))) - 1
    hi = H * ones_vec(pref + 1)
    r_plus_hi = r + hi
    for p in bank:
        a = ((p * r_next) >> (W * deg)) & mask
        if (a & hi) != 0:
            return False
        if ((r_plus_hi - a) & hi) != hi:
            return False
    return True


def win1d_kernel_vec(k: int, r: int) -> list[int]:
    n = 3 * k + 1
    lo = max(0, k + 1 - (r + 4))
    hi = k + (r + 4) + 1
    return [1 if (x < lo or x >= hi) else 0 for x in range(n + 1)]


def parts_le(n: int, max_k: int, min_v: int = 1, max_v: int = MAX_PART) -> list[tuple[int, ...]]:
    if n == 0:
        return [()]
    if max_k == 0:
        return []
    out: list[tuple[int, ...]] = []
    for v in range(min_v, min(n, max_v) + 1):
        for rest in parts_le(n - v, max_k - 1, v, max_v):
            out.append((v,) + rest)
    return out


def count_raw_profiles(pts: tuple[int, ...]) -> int:
    m = len(pts)
    cnt = collections.Counter(pts)
    ways = math.comb(9, m) * math.factorial(m)
    for c in cnt.values():
        ways //= math.factorial(c)
    return ways


def compute_certs_for_k(
    k: int,
    banks_packed: dict[int, list[int]],
    banks_unpacked: dict[int, list[list[int]]],
) -> tuple[list[int], list[tuple[list[int], list[list[int]]]], int]:
    n = 3 * k + 1
    nwin = 2 * k - 3
    win_kernels_vec = [win1d_kernel_vec(k, r) for r in range(nwin)]
    win_kernels_packed = [pack_rev(v) for v in win_kernels_vec]

    certs: list[tuple[list[int], list[list[int]]]] = []
    total_raw = 0
    for pts in parts_le(n, 9, 1, MAX_PART):
        mass = math.prod(tau(s) for s in pts)
        if mass >= H:
            continue
        envs_all: list[list[int]] = []
        bound_sum = 0
        for r in range(nwin):
            dp = list(win_kernels_vec[r])
            cur = n
            rs_rev: list[int] = []
            for s in reversed(pts):
                cur -= s
                B_s = banks_unpacked[s]
                ndp = [0] * (cur + 1)
                for x in range(cur + 1):
                    best = 0
                    for d in B_s:
                        val = 0
                        for t, c in enumerate(d):
                            if c:
                                val += c * dp[x + t]
                        if val > best:
                            best = val
                    ndp[x] = best
                dp = ndp
                rs_rev.append(pack_rev(dp))
            rs = list(reversed(rs_rev))
            assert len(rs) == len(pts)
            assert rs[0] == dp[0]
            bound_sum += dp[0]
            envs_all.append(rs)
        if 3 * bound_sum < mass:
            # Verify bit-for-bit against exact Lean envChainOK arithmetic
            for r in range(nwin):
                rs = envs_all[r]
                r_final = win_kernels_packed[r]
                assert env_valid(n + 1, 1, r_final)
                pref = 0
                m_rem = mass
                for i, s in enumerate(pts):
                    m_next = m_rem // tau(s)
                    assert m_next * tau(s) == m_rem
                    r_cur = rs[i]
                    r_next = rs[i + 1] if i + 1 < len(pts) else r_final
                    assert env_step_ok(s, tau(s), pref, m_next, r_cur, r_next, banks_packed[s]), (
                        f"k={k} pts={pts} r={r} i={i} envStepOK failed!"
                    )
                    pref += s
                    m_rem = m_next
                assert pref == n and m_rem == 1
            certs.append((list(pts), envs_all))
            total_raw += count_raw_profiles(pts)
    return win_kernels_packed, certs, total_raw


def render_shapes_module(
    k: int,
    win_kernels: list[int],
    certs: list[tuple[list[int], list[list[int]]]],
    total_raw: int,
) -> str:
    n = 3 * k + 1
    ns = f"Tokushige{k}"
    lines: list[str] = []
    lines.append("import Mathproofs.Combinatorics.TernaryTokushige1DEnv")
    lines.append("import Mathproofs.Combinatorics.TernaryTokushige7Banks")
    lines.append("")
    lines.append("/-!")
    lines.append(f"# Accepted 1D envelope shapes for Tokushige's problem at k = {k} (n = {n})")
    lines.append("")
    lines.append(
        f"{len(certs)} shapes with all parts at most 22 and product mass below `2 ^ 35`, covering "
        f"{total_raw:,} of the {math.comb(n + 8, 8):,} raw nine-type profiles of size {n}."
    )
    lines.append("Reuses `Tokushige7.bankOf7` (`s = 1..22`, base `2 ^ 36`) with zero new bank checks.")
    lines.append("")
    lines.append(
        "Generated by `research/ternary-hamming-burning-12/tokushige7-lean/"
        "generate_tokushige_1d_env.py`; do not edit."
    )
    lines.append("-/")
    lines.append("")
    lines.append(f"namespace {ns}")
    lines.append("")
    lines.append("open Tokushige7 Tokushige1DEnv")
    lines.append("")
    lines.append(f"/-- Reversed packed base kernels for the {len(win_kernels)} later bands at k = {k}. -/")
    lines.append(f"def winKernels{k} : List Nat := [")
    for i, wk in enumerate(win_kernels):
        comma = "," if i + 1 < len(win_kernels) else ""
        lines.append(f"  {wk}{comma}")
    lines.append("]")
    lines.append("")
    lines.append(f"theorem winKernels{k}_eq : winKernels{k} = win1DKernels {k} := by decide +kernel")
    lines.append("")

    # Split certs into balanced chunks for fast per-theorem kernel checks with zero set_option
    chunks = [certs[i : i + CHUNK_SIZE] for i in range(0, len(certs), CHUNK_SIZE)]
    for ci, ch in enumerate(chunks):
        lines.append(f"def certs{k}_{ci} : List Env1DCert := [")
        for j, (shape, envs) in enumerate(ch):
            comma = "," if j + 1 < len(ch) else ""
            envs_str = ", ".join("[" + ", ".join(str(x) for x in rs) + "]" for rs in envs)
            lines.append(f"  ⟨{shape}, [{envs_str}]⟩{comma}")
        lines.append("]")
        lines.append("")
        lines.append(
            f"theorem certs{k}_{ci}_ok : ∀ c ∈ certs{k}_{ci}, "
            f"env1DCertOK {k} bankOf7 winKernels{k} c = true := by"
        )
        lines.append(
            f"  exact List.all_eq_true.mp (by decide +kernel : "
            f"certs{k}_{ci}.all (env1DCertOK {k} bankOf7 winKernels{k}) = true)"
        )
        lines.append("")

    concat_expr = " ++ ".join(f"certs{k}_{ci}" for ci in range(len(chunks)))
    lines.append(f"/-- All {len(certs)} 1D envelope certificates for k = {k}. -/")
    lines.append(f"def accepted{k} : List Env1DCert := {concat_expr}")
    lines.append("")

    # Assemble accepted{k}_ok by left-nested List.forall_mem_append.2
    proof_expr = f"certs{k}_0_ok"
    for ci in range(1, len(chunks)):
        proof_expr = f"List.forall_mem_append.2 ⟨{proof_expr}, certs{k}_{ci}_ok⟩"
    lines.append(
        f"theorem accepted{k}_ok : ∀ c ∈ accepted{k}, "
        f"env1DCertOK {k} bankOf7 winKernels{k} c = true :="
    )
    lines.append(f"  {proof_expr}")
    lines.append("")

    lines.append(f"/-- The {len(certs)} accepted 1D shapes for k = {k}. -/")
    lines.append(f"def acceptedShapes{k} : List (List Nat) := [")
    for i, (shape, _) in enumerate(certs):
        comma = "," if i + 1 < len(certs) else ""
        lines.append(f"  {shape}{comma}")
    lines.append("]")
    lines.append("")
    lines.append(
        f"theorem acceptedShapes{k}_eq : acceptedShapes{k} = accepted{k}.map Env1DCert.shape := by"
    )
    lines.append("  decide +kernel")
    lines.append("")
    lines.append(
        f"theorem acceptedShapes{k}_length : acceptedShapes{k}.length = {len(certs)} := by decide +kernel"
    )
    lines.append("")
    lines.append(f"end {ns}")
    lines.append("")
    lines.append(f"#print axioms {ns}.winKernels{k}_eq")
    lines.append(f"#print axioms {ns}.accepted{k}_ok")
    lines.append(f"#print axioms {ns}.acceptedShapes{k}_eq")
    lines.append("")
    return "\n".join(lines)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("lean_dir", type=Path, help="Path to repo lean/ directory")
    ap.add_argument(
        "--banks-from",
        type=Path,
        default=None,
        help="Optional path to repo lean/ directory containing TernaryTokushige7Banks.lean",
    )
    args = ap.parse_args()
    banks_root = args.banks_from if args.banks_from is not None else args.lean_dir
    banks_packed = load_banks_from_lean(banks_root)
    banks_unpacked = {
        s: [unpack_1d(x, s + 1) for x in vals] for s, vals in banks_packed.items()
    }
    out_dir = args.lean_dir / "Mathproofs/Combinatorics"
    out_dir.mkdir(parents=True, exist_ok=True)
    for k in (8, 9):
        wk, certs, total_raw = compute_certs_for_k(k, banks_packed, banks_unpacked)
        text = render_shapes_module(k, wk, certs, total_raw)
        out_path = out_dir / f"TernaryTokushige{k}Shapes.lean"
        out_path.write_text(text)
        print(
            f"k={k}: wrote {out_path} ({len(text)} bytes, {len(certs)} shapes, "
            f"{total_raw:,} raw profiles)"
        )


if __name__ == "__main__":
    main()
