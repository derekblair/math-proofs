#!/usr/bin/env python3
"""Generate the Lean hybrid joint-colour certificates for Tokushige's problem at k = 7 (PR #296).

The 2,444 residual profiles of `Tokushige7Walk.residual7` fall into 32 block shapes. For each
shape, the eleven one-colour window bounds of `generate_tokushige7.py` exceed a third of the
mass, so we bound the `split` narrow windows `r < split` by exact two-colour joint distributions
(packed in base `2 ^ 24`, with `23 * x + y` indexing) and the remaining wide windows `r >= split`
by three times the one-colour bounds of `PackedWindows`.

Instead of brute-force leaf enumeration (8.28M leaves across the 32 shapes), each narrow window
is certified by an adjoint upper-envelope chain (`envChainOK`) and a branch-and-bound DFS
(`bnbOK`) in `TernaryTokushigeJointEnv`, combined with `C3` cyclic shift symmetry on the first
block (`JointBankC3For`). Across all 32 shapes the kernel performs ~45k packed multiplications
in total.

A wrong envelope or bound makes the Lean build fail; it cannot make it prove anything false.

    python3 generate_tokushige7_joint.py <repo>/lean            # all modules
    python3 generate_tokushige7_joint.py --plan                 # print per-shape plans
    python3 generate_tokushige7_joint.py <repo>/lean --data-only
"""
from __future__ import annotations

import argparse
import importlib.util
import sys
from functools import lru_cache
from math import comb, prod
from pathlib import Path

sys.set_int_max_str_digits(0)

W = 24                      # bit width of the packing base
B = 1 << W                  # every coefficient of a product is below 2 ^ 20 < 2 ^ 23
H = 1 << (W - 1)            # SWAR half-lane sentinel
L = 528                     # max 1D joint code = 24 * 22
N = 22                      # word length (3 * 7 + 1)
DATA = Path(__file__).resolve().parent / "joint"
NRESIDUAL = 2444
SUB = 255                   # max entries per search-tree literal (8 levels)
NBUCKETS = 8                # number of balanced certificate modules CertA..CertH


def load_one_colour():
    """Load `generate_tokushige7.py` for the one-colour certificates."""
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
    """Joint distribution of the differences of colours 0 and 1: index `23 * x + y`."""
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
    res = 0
    for v in reversed(d):
        res = (res << W) + v
    return res


@lru_cache(maxsize=None)
def bank_entries(s: int) -> tuple[tuple[int, list[int]], ...]:
    """Sorted unique `(packed, sparse_list)` entries of the full joint bank for block size `s`."""
    seen: dict[int, list[int]] = {}
    for m in balanced_of(s):
        for h in comps(s):
            d = dist(m, h)
            p = enc(d)
            if p not in seen:
                seen[p] = d
    return tuple((p, seen[p]) for p in sorted(seen))


@lru_cache(maxsize=None)
def bank(s: int) -> tuple[int, ...]:
    return tuple(p for p, _ in bank_entries(s))


@lru_cache(maxsize=None)
def bank_sparse(s: int) -> tuple[tuple[tuple[int, int], ...], ...]:
    return tuple(tuple((i, v) for i, v in enumerate(d) if v) for _, d in bank_entries(s))


@lru_cache(maxsize=None)
def bank_c3_entries(s: int) -> tuple[tuple[int, list[int]], ...]:
    """`C3` cyclic-shift canonical representatives of the joint bank for block size `s`."""
    full_map = dict(bank_entries(s))
    reps: set[int] = set()
    for m in balanced_of(s):
        for a, b, c in comps(s):
            orbit = [enc(dist(m, (a, b, c))), enc(dist(m, (c, a, b))), enc(dist(m, (b, c, a)))]
            reps.add(min(orbit))
    return tuple((p, full_map[p]) for p in sorted(reps))


@lru_cache(maxsize=None)
def bank_c3(s: int) -> tuple[int, ...]:
    return tuple(p for p, _ in bank_c3_entries(s))


@lru_cache(maxsize=None)
def bank_c3_sparse(s: int) -> tuple[tuple[tuple[int, int], ...], ...]:
    return tuple(tuple((i, v) for i, v in enumerate(d) if v) for _, d in bank_c3_entries(s))


def bad(lo: int, hi: int, x: int, y: int, z: int) -> int:
    """`TernaryBands.bad lo hi x y z`: 1 if one of the three counts misses `[lo, hi]`."""
    return 0 if (lo <= x <= hi and lo <= y <= hi and lo <= z <= hi) else 1


@lru_cache(maxsize=None)
def win_w(r: int) -> tuple[int, ...]:
    """Window weights over the 529 final codes (`TokushigeJoint.winW`)."""
    return tuple(
        bad(max(0, 8 - (r + 4)), 7 + (r + 4), c // 23, c % 23, max(0, 22 - c // 23 - c % 23))
        for c in range(L + 1)
    )


def rstar(g: list[int] | tuple[int, ...]) -> int:
    return enc(list(reversed(g)))


# ---------------------------------------------------------------- adjoint envelopes & BnB


def ones_vec(n: int) -> int:
    return ((1 << (W * n)) - 1) // (B - 1)


def swar_le_mask(mask: int, a: int, b: int) -> bool:
    return (((b + mask) - a) & mask) == mask


def env_valid(length: int, m_cap: int, r_val: int) -> bool:
    ones = ones_vec(length)
    mask = H * ones
    return (
        m_cap < H
        and (r_val >> (W * length)) == 0
        and (r_val & mask) == 0
        and swar_le_mask(mask, r_val, m_cap * ones)
    )


def compute_envelopes(
    head_size: int, tail_groups: list[tuple[int, int]], r: int
) -> tuple[int, list[int], list[list[int]], list[tuple[bool, int, int, tuple[int, ...]]]]:
    """Compute exact 1D-code adjoint upper envelopes `E_0, …, E_m = winW r`.

    Returns `(R0, envs, E_vecs, meta)` where `envs = [R_1, …, R_{m-1}]` and
    `meta[t] = (is_new, size, deg, packed_bank)`.
    """
    meta: list[tuple[bool, int, int, tuple[int, ...]]] = [
        (True, head_size, 24 * head_size, bank_c3(head_size))
    ]
    sparse_banks = [bank_c3_sparse(head_size)]
    for s, count in tail_groups:
        for i in range(count):
            meta.append((i == 0, s, 24 * s, bank(s)))
            sparse_banks.append(bank_sparse(s))

    m = len(meta)
    prefs = [0]
    for _, _, deg, _ in meta:
        prefs.append(prefs[-1] + deg)
    assert prefs[-1] == L

    E_vecs: list[list[int]] = [None] * (m + 1)  # type: ignore[list-item]
    E_vecs[m] = list(win_w(r))
    for t in range(m - 1, -1, -1):
        E_next = E_vecs[t + 1]
        pref_t = prefs[t]
        out = [0] * (pref_t + 1)
        for sp in sparse_banks[t]:
            for a in range(pref_t + 1):
                val = 0
                for b, c in sp:
                    val += c * E_next[a + b]
                if val > out[a]:
                    out[a] = val
        E_vecs[t] = out

    R_all = [rstar(E) for E in E_vecs]
    return R_all[0], R_all[1:m], E_vecs, meta


def verify_env_chain_exact(
    head_size: int, tail_groups: list[tuple[int, int]], r: int, r0: int, envs: list[int], mass: int
) -> bool:
    """Bit-for-bit Python mirror of `TokushigeJointEnv.envChainOK`."""
    meta: list[tuple[bool, int, int, tuple[int, ...]]] = [
        (True, head_size, 24 * head_size, bank_c3(head_size))
    ]
    for s, count in tail_groups:
        for i in range(count):
            meta.append((i == 0, s, 24 * s, bank(s)))
    m = len(meta)
    assert len(envs) == m - 1
    r_final = rstar(win_w(r))
    r_seq = [r0] + envs + [r_final]

    # Suffix masses
    m_seq = [1] * (m + 1)
    for t in range(m - 1, -1, -1):
        m_seq[t] = tau(meta[t][1]) * m_seq[t + 1]
    assert m_seq[0] == mass

    pref = 0
    for t in range(m):
        _, s, deg, bnk = meta[t]
        length = pref + 1
        assert m_seq[t] == tau(s) * m_seq[t + 1]
        if not env_valid(length, m_seq[t], r_seq[t]):
            return False
        ones = ones_vec(length)
        mask = H * ones
        mod_pow = 1 << (W * length)
        shift = W * deg
        for p in bnk:
            a_val = ((p * r_seq[t + 1]) >> shift) % mod_pow
            if not swar_le_mask(mask, a_val, r_seq[t]):
                return False
        pref += deg
    assert pref == L and m_seq[m] == 1
    return env_valid(L + 1, 1, r_final)


def run_bnb_packed(
    meta: list[tuple[bool, int, int, tuple[int, ...]]],
    r_seq: list[int],
    bound: int,
    limit: int = 200_000,
) -> tuple[bool, int, int]:
    """Bit-for-bit Python mirror of `TokushigeJointEnv.bnbOK`, returning `(ok, mults, calls)`."""
    m = len(meta)
    prefs = [0]
    for _, _, deg, _ in meta:
        prefs.append(prefs[-1] + deg)
    mask_w = B - 1
    mults = 0
    calls = 0

    def dfs(t: int, prev: int, q: int) -> bool:
        nonlocal mults, calls
        calls += 1
        val = ((q * r_seq[t]) >> (W * prefs[t])) & mask_w
        if val <= bound:
            return True
        if t == m:
            return False
        if mults > limit:
            return False
        is_new, _, _, bnk = meta[t]
        lo = 0 if is_new else prev
        for x in bnk:
            if x >= lo:
                mults += 1
                if not dfs(t + 1, x, q * x):
                    return False
        return True

    ok = dfs(0, 0, 1)
    return ok, mults, calls


def count_bnb_fast(
    meta: list[tuple[bool, int, int, tuple[int, ...]]],
    r_seq: list[int],
    bound: int,
    limit: int = 20_000,
) -> tuple[bool, int]:
    ok, mults, _ = run_bnb_packed(meta, r_seq, bound, limit=limit)
    return ok, mults


def plan_shape_window_env(head_size: int, tail_groups: list[tuple[int, int]], r: int):
    r0, envs, E_vecs, meta = compute_envelopes(head_size, tail_groups, r)
    r_seq = [r0] + envs + [rstar(win_w(r))]
    return r0, envs, r_seq, E_vecs[0][0], meta


def optimize_slack_bounds(
    base_bounds: list[int],
    slack: int,
    win_data: list[tuple[int, list[int], list[int], int, list]],
) -> tuple[list[int], list[int]]:
    """Distribute `slack` across narrow windows `0..split-1` to minimize total BnB mults."""
    split = len(base_bounds)
    # First: if root envelope already <= base + slack for a subset, or start with gap-proportional
    gaps = [max(0, win_data[r][3] - base_bounds[r]) for r in range(split)]
    bounds = list(base_bounds)
    if sum(gaps) <= slack:
        # Every narrow window prunes at the root!
        for r in range(split):
            bounds[r] += gaps[r]
        rem = slack - sum(gaps)
        bounds[0] += rem
        mults = [0] * split
        return bounds, mults

    # Initial proportional split of slack by root gap
    tot_gap = sum(gaps)
    used = 0
    for r in range(split):
        add = (slack * gaps[r]) // tot_gap if tot_gap > 0 else 0
        bounds[r] += add
        used += add
    rem = slack - used
    for r in range(split):
        if rem > 0 and gaps[r] > 0:
            bounds[r] += 1
            rem -= 1
    bounds[0] += rem

    def eval_r(r: int, b: int, lim: int = 20_000) -> int:
        ok, m_cnt = count_bnb_fast(win_data[r][4], win_data[r][2], b, limit=lim)
        return m_cnt if ok else lim + 1000

    # Coordinate descent: transfer slack between windows to reduce max/total mults
    cur_m = [eval_r(r, bounds[r], 50_000) for r in range(split)]
    for step_frac in (8, 16, 32, 64, 128, 256):
        step = max(1, slack // step_frac)
        improved = True
        iters = 0
        while improved and iters < 24:
            improved = False
            iters += 1
            # Try moving `step` from any window with small mults to the window with largest mults
            worst_r = max(range(split), key=lambda r: cur_m[r])
            if cur_m[worst_r] == 0:
                break
            best_gain = 0
            best_move = None
            new_worst_m = eval_r(worst_r, bounds[worst_r] + step, cur_m[worst_r] + 1)
            gain_worst = cur_m[worst_r] - new_worst_m
            if gain_worst <= 0:
                continue
            for donor in range(split):
                if donor == worst_r or bounds[donor] - step < base_bounds[donor]:
                    continue
                new_donor_m = eval_r(donor, bounds[donor] - step, cur_m[donor] + gain_worst)
                net = gain_worst - (new_donor_m - cur_m[donor])
                if net > best_gain:
                    best_gain = net
                    best_move = (donor, new_donor_m)
            if best_move is not None:
                donor, new_donor_m = best_move
                bounds[worst_r] += step
                bounds[donor] -= step
                cur_m[worst_r] = new_worst_m
                cur_m[donor] = new_donor_m
                improved = True

    return bounds, cur_m


# ---------------------------------------------------------------- shapes


def groups_of(shape: list[int]) -> list[tuple[int, int]]:
    groups: list[list[int]] = []
    for s in shape:
        if groups and groups[-1][0] == s:
            groups[-1][1] += 1
        else:
            groups.append([s, 1])
    return [(s, c) for s, c in groups]


def remove_one(shape: list[int], val: int) -> list[int]:
    out = list(shape)
    out.remove(val)
    return out


class Shape:
    """One block shape with its one-colour certificate, optimal `C3` joint plan, and envelopes."""

    def __init__(self, k: int, shape: list[int], joint_bounds: list[int], one_colour):
        self.k = k
        self.shape = shape
        self.joint_bounds = joint_bounds
        self.mass = prod(tau(s) for s in shape)
        self.desc, self.steps, self.marg_bounds, mass, self.marg_mults, self.marg_wevals = (
            one_colour.certificate(shape)
        )
        assert mass == self.mass
        assert 3 * sum(self.marg_bounds) >= self.mass, "one-colour certificate would suffice"

        min_split = None
        for r0 in range(1, 12):
            if sum(joint_bounds[:r0]) + 3 * sum(self.marg_bounds[r0:]) < self.mass:
                min_split = r0
                break
        if min_split is None:
            raise SystemExit(f"shape {shape}: no split brings the bound below the mass")

        # Try headSize in distinct sizes <= 2 (where |bank_c3| <= 2) and split in min_split..min(11, min_split+3)
        head_candidates = sorted({s for s in shape if s <= 2})
        if not head_candidates:
            head_candidates = [shape[0]]

        best = None
        for hs in head_candidates:
            tg = groups_of(remove_one(shape, hs))
            max_sp = min(11, min_split + 3)
            win_cache = [plan_shape_window_env(hs, tg, r) for r in range(max_sp)]
            for sp in range(min_split, max_sp + 1):
                wide = 3 * sum(self.marg_bounds[sp:])
                base = joint_bounds[:sp]
                slack = self.mass - 1 - (sum(base) + wide)
                if slack < 0:
                    continue
                bounds, cur_m = optimize_slack_bounds(base, slack, win_cache[:sp])
                tot_m = sum(cur_m)
                key = (tot_m, sp, hs)
                if best is None or key < best[0]:
                    best = (key, hs, tg, sp, bounds, win_cache[:sp])

        assert best is not None
        _, self.head_size, self.tail_groups, self.split, self.bounds, win_data = best
        self.total = sum(self.bounds) + 3 * sum(self.marg_bounds[self.split:])
        assert self.total < self.mass

        self.r0s: list[int] = []
        self.envs_list: list[list[int]] = []
        self.per_r: list[tuple[int, int]] = []
        for r in range(self.split):
            r0, envs, r_seq, _, meta = win_data[r]
            assert verify_env_chain_exact(self.head_size, self.tail_groups, r, r0, envs, self.mass), (
                f"envChainOK failed on shape {k} {shape} r={r}"
            )
            ok, m_cnt, c_cnt = run_bnb_packed(meta, r_seq, self.bounds[r], limit=200_000)
            assert ok, f"bnbOK failed on shape {k} {shape} r={r}"
            self.r0s.append(r0)
            self.envs_list.append(envs)
            self.per_r.append((m_cnt, c_cnt))
        self.bnb_mults = sum(m for m, _ in self.per_r)
        self.bnb_calls = sum(c for _, c in self.per_r)

    @property
    def name(self) -> str:
        return "_".join(map(str, self.shape))


def shape_rows() -> list[tuple[list[int], list[int]]]:
    rows = []
    for line in (DATA / "joint-bounds32.tsv").read_text().splitlines():
        shape, _mass, _bound, _leaves, bounds = line.split("\t")
        rows.append(([int(x) for x in shape.split(",")], [int(x) for x in bounds.split(",")]))
    return rows


def partition_shapes(shapes: list[Shape], n_buckets: int = NBUCKETS) -> list[list[Shape]]:
    """Greedy LPT bin-packing into `n_buckets` modules balanced by total BnB multiplications."""
    buckets: list[list[Shape]] = [[] for _ in range(n_buckets)]
    loads = [0] * n_buckets
    for sh in sorted(shapes, key=lambda s: (-s.bnb_mults, s.k)):
        idx = min(range(n_buckets), key=lambda i: (loads[i], i))
        buckets[idx].append(sh)
        loads[idx] += sh.bnb_mults
    for b in buckets:
        b.sort(key=lambda s: s.k)
    return buckets


# ---------------------------------------------------------------- Lean text


def lean_list(xs) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def header(
    import_name: str,
    description: str,
    extra_imports: tuple[str, ...] = (),
    extra_opens: str = "",
) -> str:
    opens = "open TokushigeJoint TokushigeJointEnv TokushigeJointCheck TokushigeJointBlocks\n"
    if extra_opens:
        opens += f"open {extra_opens}\n"
    return (
        "".join(f"import Mathproofs.Combinatorics.{i}\n" for i in extra_imports)
        + f"import Mathproofs.Combinatorics.{import_name}\n\n"
        + f"/-!\n{description}\n\n"
        + "Generated by research/ternary-hamming-burning-12/tokushige7-lean/generate_tokushige7_joint.py.\n"
        + "-/\n\n"
        + "namespace Tokushige7\n\n"
        + opens
        + "\n"
    )


def write(path: Path, text: str) -> None:
    path.write_text(text)
    print(f"wrote {path} ({path.stat().st_size} bytes)")


def generate_kernels(root: Path) -> None:
    out = [
        header(
            "TernaryTokushigeJointCheck",
            "# The packed reversed window weights for the k = 7 certificates",
        )
    ]
    out.append("/-- The eleven packed reversed weight vectors `RstarOf JB (winW r)`. -/\n")
    out.append("def winKernels : List Nat :=\n")
    for r in range(11):
        k_val = rstar(win_w(r))
        out.append(f"  {'[' if r == 0 else ' '}{k_val},\n" if r < 10 else f"   {k_val}]\n")
    out.append("\n/-- Each constant is the packed reversed weight of its window. -/\n")
    for r in range(11):
        out.append(f"theorem winKernel_eq_{r} : winKernels.getD {r} 0 = RstarOf JB (winW {r}) := by decide +kernel\n")
    out.append("\n/-- The constants are the packed reversed weights of the eleven windows. -/\n")
    out.append("theorem winKernels_eq : ∀ r < 11, winKernels.getD r 0 = RstarOf JB (winW r)\n")
    for r in range(11):
        out.append(f"  | {r}, _ => winKernel_eq_{r}\n")
    out.append("\nend Tokushige7\n")
    write(root / "TernaryTokushige7JointKernels.lean", "".join(out))


def generate_banks(root: Path) -> None:
    out = [
        header(
            "TernaryTokushigeJointCheck",
            "# Joint-colour banks and C3 shift-orbit banks for the k = 7 residual certificates",
        )
    ]
    out.append("/-- Size 0: the empty block. -/\ndef jointBank0 : List Nat := [1]\n\n")
    for s in range(1, 11):
        out.append(f"/-- Size {s}: {len(bank(s))} packed joint distributions in base 2 ^ 24. -/\n")
        out.append(f"def jointBank{s} : List Nat := {lean_list(bank(s))}\n\n")
    out.append("def jointBankOf : Nat → List Nat\n")
    for s in range(11):
        out.append(f"  | {s} => jointBank{s}\n")
    out.append("  | _ => []\n\n")
    for s in (1, 2):
        out.append(
            f"/-- Size {s}: {len(bank_c3(s))} C3 shift-orbit representatives in base 2 ^ 24. -/\n"
        )
        out.append(f"def jointBankC3_{s} : List Nat := {lean_list(bank_c3(s))}\n\n")
    out.append("def jointBankC3Of : Nat → List Nat\n")
    out.append("  | 0 => jointBank0\n")
    for s in (1, 2):
        out.append(f"  | {s} => jointBankC3_{s}\n")
    for s in range(3, 11):
        out.append(f"  | {s} => jointBank{s}\n")
    out.append("  | _ => []\n\nend Tokushige7\n")
    write(root / "TernaryTokushige7JointBanks.lean", "".join(out))

    out = [
        header(
            "TernaryTokushige7JointBanks",
            "# Kernel checks of the k = 7 joint-colour banks and C3 orbit banks",
        )
    ]
    for s in range(1, 11):
        for i in range(3):
            out.append(
                f"theorem jointBankPart_{s}_{i} : "
                f"jointBankPartOK JB jointBankOf {s} {i} = true := by decide +kernel\n"
            )
        out.append(f"theorem jointBankFor_{s} : JointBankFor JB jointBankOf {s} :=\n")
        out.append(
            f"  jointBankFor_of_checks JB jointBankOf {s} jointBankPart_{s}_0 "
            f"jointBankPart_{s}_1 jointBankPart_{s}_2\n"
        )
        out.append(
            f"theorem jointBankValidCheck_{s} : "
            f"bankValidFastOK jointW (24 * {s}) (tauOf {s}) (jointBankOf {s}) = true := by decide +kernel\n"
        )
        if s in (1, 2):
            for i in range(3):
                out.append(
                    f"theorem jointBankC3Part_{s}_{i} : "
                    f"jointBankC3PartOK JB jointBankC3Of {s} {i} = true := by decide +kernel\n"
                )
            out.append(f"theorem jointBankC3For_{s} : JointBankC3For JB jointBankC3Of {s} :=\n")
            out.append(
                f"  jointBankC3For_of_checks JB jointBankC3Of {s} jointBankC3Part_{s}_0 "
                f"jointBankC3Part_{s}_1 jointBankC3Part_{s}_2\n"
            )
            out.append(
                f"theorem jointBankC3ValidCheck_{s} : "
                f"bankValidFastOK jointW (24 * {s}) (tauOf {s}) (jointBankC3Of {s}) = true := by decide +kernel\n"
            )
            out.append(
                f"theorem jointBankAllFacts_{s} : JointBankAllFacts JB jointBankC3Of jointBankOf {s} :=\n"
                f"  ⟨jointBankFor_{s}, jointBankC3For_{s}, "
                f"jointBankValid_of_fastCheck jointW_pos jointBankValidCheck_{s}, "
                f"jointBankValid_of_fastCheck jointW_pos jointBankC3ValidCheck_{s}⟩\n\n"
            )
        else:
            out.append(
                f"theorem jointBankC3For_{s} : JointBankC3For JB jointBankC3Of {s} :=\n"
                f"  fun m hm h hh => ⟨.a, jointBankFor_{s} m hm h hh⟩\n"
            )
            out.append(
                f"theorem jointBankAllFacts_{s} : JointBankAllFacts JB jointBankC3Of jointBankOf {s} :=\n"
                f"  ⟨jointBankFor_{s}, jointBankC3For_{s}, "
                f"jointBankValid_of_fastCheck jointW_pos jointBankValidCheck_{s}, "
                f"jointBankValid_of_fastCheck jointW_pos jointBankValidCheck_{s}⟩\n\n"
            )

    out.append(
        "theorem jointBankAllFacts : ∀ s, 1 ≤ s → s ≤ 10 → "
        "JointBankAllFacts JB jointBankC3Of jointBankOf s := by\n"
    )
    out.append("  intro s hs hs10\n")
    out.append("  have h : s = 1" + "".join(f" ∨ s = {t}" for t in range(2, 11)) + " := by omega\n")
    out.append("  rcases h with " + " | ".join(["rfl"] * 10) + "\n")
    for s in range(1, 11):
        out.append(f"  · exact jointBankAllFacts_{s}\n")
    out.append(
        "\ntheorem jointBankFacts : ∀ s, 1 ≤ s → s ≤ 10 → JointBankFor JB jointBankOf s :=\n"
        "  fun s h1 h2 => (jointBankAllFacts s h1 h2).mem\n"
    )
    out.append("\ntheorem jointBank0_eq : jointBankOf 0 = [1] := rfl\n\nend Tokushige7\n")
    write(root / "TernaryTokushige7JointBankFacts.lean", "".join(out))


def render_shape_cert(sh: Shape) -> str:
    k, name = sh.k, f"jointCert_{sh.name}"
    out: list[str] = []
    out.append(
        f"/-- One-colour certificate for shape {lean_list(sh.shape)} "
        f"({sh.marg_mults} products, {sh.marg_wevals} witness comparisons). -/\n"
    )
    out.append(f"def margCert_{sh.name} : Cert where\n")
    out.append(f"  shape := {lean_list(sh.shape)}\n")
    out.append(f"  desc := {'true' if sh.desc else 'false'}\n")
    out.append("  steps := " + lean_list([f"⟨{m}, {w}, {D}⟩" for m, w, D in sh.steps]) + "\n")
    out.append(f"  bounds := {lean_list(sh.marg_bounds)}\n\n")

    out.append(
        f"/-- Hybrid joint certificate #{k} for shape {lean_list(sh.shape)}: mass {sh.mass}, "
        f"headSize {sh.head_size}, split {sh.split}, total bound {sh.total}, "
        f"{sh.bnb_mults} BnB mults ({sh.bnb_calls} DFS calls). -/\n"
    )
    out.append(f"def {name} : JointCert where\n")
    out.append(f"  shape := {lean_list(sh.shape)}\n")
    out.append(f"  headSize := {sh.head_size}\n")
    out.append("  tailGroups := " + lean_list([f"({s}, {c})" for s, c in sh.tail_groups]) + "\n")
    out.append(f"  split := {sh.split}\n")
    out.append(f"  bounds := {lean_list(sh.bounds)}\n")
    out.append(f"  marg := margCert_{sh.name}\n\n")

    out.append(f"theorem margOK{k} : margCertOK bankOf7 {name}.marg = true := by decide +kernel\n\n")
    out.append(f"theorem certOK{k} : jointCertOK {name} = true := by\n")
    out.append("  unfold jointCertOK\n")
    out.append(f"  rw [margOK{k}]\n")
    out.append("  decide +kernel\n\n")

    for r in range(sh.split):
        m_cnt, c_cnt = sh.per_r[r]
        out.append(f"def envR0_{k}_{r} : Nat := {sh.r0s[r]}\n")
        out.append(f"def envs_{k}_{r} : List Nat := {lean_list(sh.envs_list[r])}\n")
        out.append(
            f"def lvls_{k}_{r} : List EnvLevel :=\n"
            f"  mkEnvLevels jointBankC3Of jointBankOf {name}.headSize {name}.tailGroups "
            f"envs_{k}_{r} (winKernels.getD {r} 0)\n"
        )
        out.append(
            f"theorem envOK_{k}_{r} : "
            f"envChainOK jointW 528 (winKernels.getD {r} 0) lvls_{k}_{r} envR0_{k}_{r} 0 {name}.mass = true := "
            "by decide +kernel\n"
        )
        out.append(
            f"/-- Window {r}: {m_cnt} BnB mults, {c_cnt} DFS calls. -/\n"
            f"theorem bnbOK_{k}_{r} : "
            f"bnbOK jointW ({name}.bounds.getD {r} 0) lvls_{k}_{r} envR0_{k}_{r} 0 0 1 = true := "
            "by decide +kernel\n\n"
        )

    out.append(f"theorem checked{k} : JointCertChecked jointBankC3Of jointBankOf winKernels {name} :=\n")
    out.append(
        f"  ⟨certOK{k}, "
        f"fun r hr => winKernels_eq r (Nat.lt_of_lt_of_le hr (jointCertOK_facts certOK{k}).le),\n"
        "   fun r hr => by\n"
    )
    if sh.split == 1:
        out.append("     have hr0 : r = 0 := by have : r < 1 := hr; omega\n")
        out.append("     subst hr0\n")
        out.append(f"     exact ⟨envR0_{k}_0, envs_{k}_0, envOK_{k}_0, bnbOK_{k}_0⟩⟩\n\n")
    else:
        disj = " ∨ ".join(f"r = {r}" for r in range(sh.split))
        rfls = " | ".join(["rfl"] * sh.split)
        out.append(f"     have h : {disj} := by have : r < {sh.split} := hr; omega\n")
        out.append(f"     rcases h with {rfls}\n")
        for r in range(sh.split):
            out.append(f"     · exact ⟨envR0_{k}_{r}, envs_{k}_{r}, envOK_{k}_{r}, bnbOK_{k}_{r}⟩\n")
        out.append("   ⟩\n\n")
    return "".join(out)


def generate_cert_bucket(letter: str, bucket: list[Shape], root: Path) -> None:
    tot_mults = sum(sh.bnb_mults for sh in bucket)
    ks = [sh.k for sh in bucket]
    out = [
        header(
            "TernaryTokushige7JointBankFacts",
            f"# Hybrid joint-colour certificates, bucket {letter} "
            f"(shapes {ks}, {tot_mults} total BnB multiplications)",
            ("TernaryTokushige7JointKernels",),
        )
    ]
    for sh in bucket:
        out.append(render_shape_cert(sh))
    out.append("end Tokushige7\n")
    write(root / f"TernaryTokushige7JointCert{letter}.lean", "".join(out))


def generate_shapes(shapes: list[Shape], n_buckets: int, root: Path) -> None:
    out = ["import Mathproofs.Combinatorics.TernaryTokushige7JointKernels\n"]
    for i in range(n_buckets):
        out.append(f"import Mathproofs.Combinatorics.TernaryTokushige7JointCert{chr(65 + i)}\n")
    out.append(
        f"""
/-!
# The 32 hybrid joint-colour shape certificates and their kernel checks

Generated by research/ternary-hamming-burning-12/tokushige7-lean/generate_tokushige7_joint.py.
-/

namespace Tokushige7

open TokushigeJoint TokushigeJointEnv TokushigeJointCheck TokushigeJointBlocks

/-- The 32 block shapes that the {NRESIDUAL:,} residual profiles need. -/
def jointCerts : List JointCert :=
  ["""
    )
    for sh in shapes:
        out.append(
            ("  " if sh.k == 0 else "   ")
            + f"jointCert_{sh.name}"
            + (",\n" if sh.k < len(shapes) - 1 else "]\n")
        )
    out.append(
        """
/-- **Every certificate is checked by the kernel.** -/
theorem jointCerts_checked : ∀ c ∈ jointCerts, JointCertChecked jointBankC3Of jointBankOf winKernels c := by
  intro c hc
  simp only [jointCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with """
        + " | ".join(["rfl"] * len(shapes))
        + "\n"
    )
    for sh in shapes:
        out.append(f"  · exact checked{sh.k}\n")
    out.append(
        """
/-- Every block of every certificate has a bank. -/
theorem jointCert_sizes : ∀ c ∈ jointCerts, ∀ s ∈ c.shape, 1 ≤ s ∧ s ≤ 10 := by decide

end Tokushige7\n"""
    )
    write(root / "TernaryTokushige7JointShapes.lean", "".join(out))


# ---------------------------------------------------------------- residual profiles


def pack9(p: list[int]) -> int:
    return sum(x << (5 * i) for i, x in enumerate(p))


def tree(items: list[tuple[int, str]], lo: int, hi: int, ind: int, name=None, subs=None) -> str:
    """Balanced `ST` literal split into subtrees of at most `SUB` entries (<= 8 levels)."""
    if lo >= hi:
        return ".leaf"
    if subs is not None and hi - lo <= SUB:
        subs.append(tree(items, lo, hi, 2))
        return f"{name}_{len(subs) - 1}"
    mid = (lo + hi) // 2
    k, v = items[mid]
    if hi - lo == 1:
        return f"(.node .leaf {k} {v} .leaf)"
    pad = " " * (ind + 2)
    return (
        f"(.node\n{pad}{tree(items, lo, mid, ind + 2, name, subs)}\n{pad}{k} {v}\n"
        f"{pad}{tree(items, mid + 1, hi, ind + 2, name, subs)})"
    )


def tree_defs(name: str, doc: str, items: list[tuple[int, list[int]]]) -> str:
    fmt_items = [(k, lean_list(v)) for k, v in items]
    subs: list[str] = []
    top = (
        tree(fmt_items, 0, len(fmt_items), 2, name, subs)
        if len(fmt_items) > SUB
        else tree(fmt_items, 0, len(fmt_items), 2)
    )
    out = "".join(f"def {name}_{i} : ST :=\n  {t}\n\n" for i, t in enumerate(subs))
    return out + f"/-- {doc} -/\ndef {name} : ST :=\n  {top}\n\n"


def residual_codes(shapes: list[Shape]) -> list[tuple[int, list[int]]]:
    """`(key, code)` of every residual profile: `[NP, LB, G, PH, tag, idx]`."""
    accepted = [
        [int(x) for x in line.split(",")]
        for line in (DATA / "accepted551.txt").read_text().splitlines()
    ]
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
    out = [
        header(
            "TernaryTokushige7JointShapes",
            f"# Lookup trees for the {NRESIDUAL:,} residual profiles",
            ("TernaryTokushige7Walk",),
            extra_opens="Tokushige7Walk",
        )
    ]
    out.append(
        tree_defs(
            "jointShapeT",
            "The 32 block shapes, by their index in `jointCerts`.",
            [(sh.k, sh.shape) for sh in shapes],
        )
    )
    out.append(
        tree_defs(
            "residualJT",
            "Under the key of every residual profile: the packed profile, the coalescing "
            "`[LB, G, PH]`, the tag `1` of a joint certificate and the index of its shape.",
            residual_codes(shapes),
        )
    )
    out.append("end Tokushige7\n")
    write(root / "TernaryTokushige7JointResidualData.lean", "".join(out))


# ---------------------------------------------------------------- main


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("lean", nargs="?", help="the repository's lean directory")
    parser.add_argument("--plan", action="store_true", help="print per-shape plans only")
    parser.add_argument("--data-only", action="store_true", help="write lookup trees only")
    parser.add_argument("--banks-only", action="store_true", help="write kernels and banks only")
    parser.add_argument(
        "--buckets", type=int, default=NBUCKETS, help="number of certificate modules (default 8)"
    )
    args = parser.parse_args()

    if args.banks_only:
        assert args.lean is not None
        root = Path(args.lean) / "Mathproofs" / "Combinatorics"
        generate_kernels(root)
        generate_banks(root)
        return

    one_colour = load_one_colour()
    shapes: list[Shape] = []
    tot_mults = 0
    tot_calls = 0
    for k, (shape, bounds) in enumerate(shape_rows()):
        sh = Shape(k, shape, bounds, one_colour)
        shapes.append(sh)
        tot_mults += sh.bnb_mults
        tot_calls += sh.bnb_calls
        print(
            f"{k:2d} {str(shape):28s} mass={sh.mass:7d} hd={sh.head_size} "
            f"sp={sh.split} mults={sh.bnb_mults:5d} calls={sh.bnb_calls:5d} "
            f"per_r={[m for m, _ in sh.per_r]}",
            flush=True,
        )
    print(f"TOTAL_SHAPES={len(shapes)} TOTAL_MULTS={tot_mults} TOTAL_CALLS={tot_calls}", flush=True)

    buckets = partition_shapes(shapes, args.buckets)
    for i, b in enumerate(buckets):
        print(
            f"Bucket {chr(65 + i)}: shapes={[s.k for s in b]} "
            f"mults={sum(s.bnb_mults for s in b)}",
            flush=True,
        )

    if args.plan or args.lean is None:
        return

    root = Path(args.lean) / "Mathproofs" / "Combinatorics"
    if not args.data_only:
        generate_kernels(root)
        generate_banks(root)
        for i, b in enumerate(buckets):
            generate_cert_bucket(chr(65 + i), b, root)
        generate_shapes(shapes, args.buckets, root)
    generate_residual_data(shapes, root)


if __name__ == "__main__":
    main()
