#!/usr/bin/env python3
"""Deterministic generator for the k = 8 bad-shape walk & split-block Lean 4 modules.

Reads:
  * research/ternary-hamming-burning-12/method-limits/problem12-k8/K8-GOOD-SHAPES.tsv
  * research/ternary-hamming-burning-12/method-limits/problem12-k8/CHUNK-00..07.tsv.gz
  * research/ternary-hamming-burning-12/method-limits/problem12-k8/K8-SPLIT-PREFIX.tsv

Conjugates every coalesced profile from lex-min `canon(p)` to `TokushigeWalkK.CanonMax`,
encodes 1-pair merges for `checkMerge2` (`2*c + 1`) and general coalescings for `checkCoalU`
(`2*c + 2`), encodes the unique split-block profile as `0`, self-verifies EVERY single one of
the 154,190 canonical profiles bit-for-bit against the exact Lean checker formulas, and emits:
  * TernaryTokushige8WalkData.lean
  * TernaryTokushige8Walk01..10.lean
  * TernaryTokushige8WalkAll.lean
  * TernaryTokushige8Split.lean
"""

from __future__ import annotations

import argparse
import gzip
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
DATA_DIR = ROOT / "research/ternary-hamming-burning-12/method-limits/problem12-k8"
LEAN_DIR = ROOT / "lean/Mathproofs/Combinatorics"

K = 8
N = 3 * K + 1  # 25
NUM_SHARDS = 10
SPLIT_THRESHOLD = 800


def write_if_changed(path: Path, text: str) -> None:
    if path.exists() and path.read_text() == text:
        return
    path.write_text(text)


# ---------------------------------------------------------------------------
# Exact Python mirror of TokushigeWalkK symmetry, shapeKey, checkMerge2, checkCoalU
# ---------------------------------------------------------------------------

def orb_act(d1: int, d2: int, neg: bool, t: int) -> int:
    r, c = divmod(t, 3)
    if neg:
        r = (-r) % 3
        c = (-c) % 3
    r = (r - d1) % 3
    c = (c - d2) % 3
    return 3 * r + c


ORB18 = [(d1, d2, neg) for d1 in range(3) for d2 in range(3) for neg in (False, True)]
ORB18_PERMS = [[orb_act(d1, d2, neg, t) for t in range(9)] for (d1, d2, neg) in ORB18]


def to_canon_max(p: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, int, bool]]:
    best_q = None
    best_g = None
    for g, perm in zip(ORB18, ORB18_PERMS):
        q = tuple(p[perm[t]] for t in range(9))
        if best_q is None or q > best_q:
            best_q = q
            best_g = g
    assert best_q is not None and best_g is not None
    return best_q, best_g


def is_canon_max(q: tuple[int, ...]) -> bool:
    for perm in ORB18_PERMS[1:]:
        cand = tuple(q[perm[t]] for t in range(9))
        if cand > q:
            return False
    return True


def w16(x: int) -> int:
    return 0 if x == 0 else (16 ** (x - 1))


def shape_key(xs: list[int] | tuple[int, ...]) -> int:
    return sum(w16(x) for x in xs)


def bal(p: int, phi: int, c: int) -> int:
    return (p // 3) + (1 if ((c + 3 - phi) % 3) < (p % 3) else 0)


def lo3(h0: int, h1: int, h2: int, m0: int, m1: int, m2: int, p: int) -> int:
    return max(0, h0 + m0 - p) + max(0, h1 + m1 - p) + max(0, h2 + m2 - p)


def hi3(h0: int, h1: int, h2: int, m0: int, m1: int, m2: int) -> int:
    return min(h0, m0) + min(h1, m1) + min(h2, m2)


def check_merge2_py(good_keys: set[int], k: int, base_key: int, n: tuple[int, ...], c: int) -> bool:
    t1 = c % 9
    c1 = c // 9
    t2 = c1 % 9
    c2 = c1 // 9
    if t1 == t2:
        return False
    ps = []
    tmp = c2
    for _ in range(9):
        ps.append(tmp % 3)
        tmp //= 3
    a = [0 if (i == t1 or i == t2) else n[i] for i in range(9)]
    m = [[bal(a[i], ps[i], d) for d in range(3)] for i in range(9)]
    v1, v2, pm = n[t1], n[t2], ps[t1]
    sz = v1 + v2
    mm = [bal(sz, pm, d) for d in range(3)]
    r1, cl1 = divmod(t1, 3)
    r2, cl2 = divmod(t2, 3)
    hr = [(v1 if r1 == r else 0) + (v2 if r2 == r else 0) for r in range(3)]
    hc = [(v1 if cl1 == cl else 0) + (v2 if cl2 == cl else 0) for cl in range(3)]
    ks = [sum(m[i][d] for i in range(9)) + mm[d] for d in range(3)]
    br0 = m[0][0] + m[1][0] + m[2][0] + m[3][1] + m[4][1] + m[5][1] + m[6][2] + m[7][2] + m[8][2]
    br1 = m[0][1] + m[1][1] + m[2][1] + m[3][2] + m[4][2] + m[5][2] + m[6][0] + m[7][0] + m[8][0]
    br2 = m[0][2] + m[1][2] + m[2][2] + m[3][0] + m[4][0] + m[5][0] + m[6][1] + m[7][1] + m[8][1]
    bc0 = m[0][0] + m[3][0] + m[6][0] + m[1][1] + m[4][1] + m[7][1] + m[2][2] + m[5][2] + m[8][2]
    bc1 = m[0][1] + m[3][1] + m[6][1] + m[1][2] + m[4][2] + m[7][2] + m[2][0] + m[5][0] + m[8][0]
    bc2 = m[0][2] + m[3][2] + m[6][2] + m[1][0] + m[4][0] + m[7][0] + m[2][1] + m[5][1] + m[8][1]
    key = base_key + w16(sz) - w16(v1) - w16(v2)
    return (
        k <= ks[0] <= k + 1
        and k <= ks[1] <= k + 1
        and k <= ks[2] <= k + 1
        and k - 1 <= br0 + lo3(hr[0], hr[1], hr[2], mm[0], mm[1], mm[2], sz)
        and br0 + hi3(hr[0], hr[1], hr[2], mm[0], mm[1], mm[2]) <= k + 2
        and k - 1 <= br1 + lo3(hr[2], hr[0], hr[1], mm[0], mm[1], mm[2], sz)
        and br1 + hi3(hr[2], hr[0], hr[1], mm[0], mm[1], mm[2]) <= k + 2
        and k - 1 <= br2 + lo3(hr[1], hr[2], hr[0], mm[0], mm[1], mm[2], sz)
        and br2 + hi3(hr[1], hr[2], hr[0], mm[0], mm[1], mm[2]) <= k + 2
        and k - 2 <= bc0 + lo3(hc[0], hc[1], hc[2], mm[0], mm[1], mm[2], sz)
        and bc0 + hi3(hc[0], hc[1], hc[2], mm[0], mm[1], mm[2]) <= k + 3
        and k - 2 <= bc1 + lo3(hc[2], hc[0], hc[1], mm[0], mm[1], mm[2], sz)
        and bc1 + hi3(hc[2], hc[0], hc[1], mm[0], mm[1], mm[2]) <= k + 3
        and k - 2 <= bc2 + lo3(hc[1], hc[2], hc[0], mm[0], mm[1], mm[2], sz)
        and bc2 + hi3(hc[1], hc[2], hc[0], mm[0], mm[1], mm[2]) <= k + 3
        and key in good_keys
    )


def check_coal_u_py(good_keys: set[int], k: int, n: tuple[int, ...], c: int) -> bool:
    beta = []
    tmp = c
    for _ in range(9):
        beta.append(tmp % 9)
        tmp //= 9
    phi = []
    for _ in range(9):
        phi.append(tmp % 3)
        tmp //= 3
    k0 = k1 = k2 = 0
    r0l = r1l = r2l = r0h = r1h = r2h = 0
    c0l = c1l = c2l = c0h = c1h = c2h = 0
    key = 0
    for b in range(9):
        vs = [n[i] if beta[i] == b else 0 for i in range(9)]
        r0, r1, r2 = vs[0] + vs[1] + vs[2], vs[3] + vs[4] + vs[5], vs[6] + vs[7] + vs[8]
        sz = r0 + r1 + r2
        if sz == 0:
            continue
        c0, c1, c2 = vs[0] + vs[3] + vs[6], vs[1] + vs[4] + vs[7], vs[2] + vs[5] + vs[8]
        m0, m1, m2 = bal(sz, phi[b], 0), bal(sz, phi[b], 1), bal(sz, phi[b], 2)
        k0 += m0; k1 += m1; k2 += m2
        r0l += lo3(r0, r1, r2, m0, m1, m2, sz)
        r1l += lo3(r2, r0, r1, m0, m1, m2, sz)
        r2l += lo3(r1, r2, r0, m0, m1, m2, sz)
        r0h += hi3(r0, r1, r2, m0, m1, m2)
        r1h += hi3(r2, r0, r1, m0, m1, m2)
        r2h += hi3(r1, r2, r0, m0, m1, m2)
        c0l += lo3(c0, c1, c2, m0, m1, m2, sz)
        c1l += lo3(c2, c0, c1, m0, m1, m2, sz)
        c2l += lo3(c1, c2, c0, m0, m1, m2, sz)
        c0h += hi3(c0, c1, c2, m0, m1, m2)
        c1h += hi3(c2, c0, c1, m0, m1, m2)
        c2h += hi3(c1, c2, c0, m0, m1, m2)
        key += w16(sz)
    return (
        k <= k0 <= k + 1 and k <= k1 <= k + 1 and k <= k2 <= k + 1
        and k - 1 <= r0l and r0h <= k + 2
        and k - 1 <= r1l and r1h <= k + 2
        and k - 1 <= r2l and r2h <= k + 2
        and k - 2 <= c0l and c0h <= k + 3
        and k - 2 <= c1l and c1h <= k + 3
        and k - 2 <= c2l and c2h <= k + 3
        and key in good_keys
    )


def conj_phase(sz: int, phi: int, neg: bool) -> int:
    if not neg:
        return phi % 3
    r = sz % 3
    if r == 0:
        return 0
    if r == 1:
        return (-phi) % 3
    return (2 - phi) % 3


def enum_parts(max_len: int, rem: int, min_v: int) -> list[list[int]]:
    if rem == 0:
        return [[]]
    if max_len == 0 or rem < min_v:
        return []
    out: list[list[int]] = []
    for v in range(min_v, rem + 1):
        for tail in enum_parts(max_len - 1, rem - v, v):
            out.append([v] + tail)
    return out


def picks_py(rem: list[tuple[int, int]]) -> list[tuple[int, list[tuple[int, int]]]]:
    out = []
    for i, (v, c) in enumerate(rem):
        if c == 0:
            continue
        if c == 1:
            rem2 = rem[:i] + rem[i + 1 :]
        else:
            rem2 = rem[:i] + [(v, c - 1)] + rem[i + 1 :]
        out.append((v, rem2))
    return out


def walk7_collect(n0: int, n1: int, rem7: list[tuple[int, int]]) -> list[tuple[int, ...]]:
    leaves: list[tuple[int, ...]] = []
    for n2, r6 in picks_py(rem7):
        if n2 > n1:
            continue
        for n3, r5 in picks_py(r6):
            for n4, r4 in picks_py(r5):
                for n5, r3 in picks_py(r4):
                    for n6, r2 in picks_py(r3):
                        for n7, r1 in picks_py(r2):
                            for n8, _ in picks_py(r1):
                                q = (n0, n1, n2, n3, n4, n5, n6, n7, n8)
                                if is_canon_max(q):
                                    leaves.append(q)
    return leaves


def walk8_collect(n0: int, rem8: list[tuple[int, int]]) -> list[tuple[int, ...]]:
    leaves: list[tuple[int, ...]] = []
    for n1, r7 in picks_py(rem8):
        leaves.extend(walk7_collect(n0, n1, r7))
    return leaves


# ---------------------------------------------------------------------------
# Parse inputs and build conjugated certificates
# ---------------------------------------------------------------------------

def load_good_shapes() -> list[list[int]]:
    shapes = []
    for line in (DATA_DIR / "K8-GOOD-SHAPES.tsv").read_text().splitlines():
        if not line.strip():
            continue
        sh = [int(x) for x in line.split("\t")[0].split(",")]
        shapes.append(sh)
    assert len(shapes) == 917
    return shapes


def load_coalesced_certs(good_keys: set[int]) -> tuple[dict[tuple[int, ...], int], int, int]:
    certs: dict[tuple[int, ...], int] = {}
    n_merge2 = 0
    n_coalu = 0
    for idx in range(8):
        gz_path = DATA_DIR / f"CHUNK-{idx:02d}.tsv.gz"
        with gzip.open(gz_path, "rt") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                lhs, rhs = line.split("\t")
                p = tuple(int(x) for x in lhs.split(","))
                assert sum(p) == N
                q, g = to_canon_max(p)
                d1, d2, neg = g
                perm = [orb_act(d1, d2, neg, t) for t in range(9)]
                inv = [0] * 9
                for t, u in enumerate(perm):
                    inv[u] = t

                blocks: list[tuple[list[int], int]] = []
                for blk in rhs.split("|"):
                    ts_str, ph_str = blk.split(":")
                    ts = sorted(inv[int(ch)] for ch in ts_str)
                    sz = sum(q[t] for t in ts)
                    ph = conj_phase(sz, int(ph_str), neg)
                    blocks.append((ts, ph))

                multi = [b for b in blocks if len(b[0]) > 1]
                base_k = shape_key(q)
                if len(multi) == 1 and len(multi[0][0]) == 2:
                    t1, t2 = multi[0][0]
                    ph_map = [0] * 9
                    ph_map[t1] = multi[0][1]
                    for ts, ph in blocks:
                        if len(ts) == 1:
                            ph_map[ts[0]] = ph
                    c = t1 + 9 * t2
                    mul = 81
                    for i in range(9):
                        c += ph_map[i] * mul
                        mul *= 3
                    assert check_merge2_py(good_keys, K, base_k, q, c), f"checkMerge2 failed for {q}"
                    code = 2 * c + 1
                    n_merge2 += 1
                else:
                    beta = [0] * 9
                    phi = [0] * 9
                    for b_id, (ts, ph) in enumerate(blocks):
                        phi[b_id] = ph
                        for t in ts:
                            beta[t] = b_id
                    c = 0
                    mul = 1
                    for i in range(9):
                        c += beta[i] * mul
                        mul *= 9
                    for i in range(9):
                        c += phi[i] * mul
                        mul *= 3
                    assert check_coal_u_py(good_keys, K, q, c), f"checkCoalU failed for {q}"
                    code = 2 * c + 2
                    n_coalu += 1
                assert q not in certs, f"duplicate CanonMax profile {q}"
                certs[q] = code
    assert len(certs) == 154189
    return certs, n_merge2, n_coalu


def load_split_cert(good_set: set[tuple[int, ...]]) -> dict:
    lines = [l.strip() for l in (DATA_DIR / "K8-SPLIT-PREFIX.tsv").read_text().splitlines() if l.strip()]
    assert len(lines) == 1
    lhs, rhs = lines[0].split("\t")
    p = tuple(int(x) for x in lhs.split(","))
    q, g = to_canon_max(p)
    d1, d2, neg = g
    perm = [orb_act(d1, d2, neg, t) for t in range(9)]
    inv = [0] * 9
    for t, u in enumerate(perm):
        inv[u] = t

    M = [[0] * 9 for _ in range(9)]
    phi = [0] * 9
    for b_id, blk in enumerate(rhs.split("|")):
        items_str, ph_str = blk.split(":")
        sz = 0
        for item in items_str.split(","):
            u_str, cnt_str = item.split(".")
            t = inv[int(u_str)]
            cnt = int(cnt_str)
            M[t][b_id] += cnt
            sz += cnt
        phi[b_id] = conj_phase(sz, int(ph_str), neg)

    for t in range(9):
        assert sum(M[t]) == q[t]
    bsizes = [sum(M[t][b] for t in range(9)) for b in range(9)]
    sh = tuple(sorted(x for x in bsizes if x > 0))
    assert sh in good_set
    # Verify FirstBandsSplit 8 M phi directly
    for j in range(3):
        for d in range(3):
            lo_sum = 0
            hi_sum = 0
            for b in range(9):
                sz = bsizes[b]
                if sz == 0:
                    continue
                h = [0, 0, 0]
                for t in range(9):
                    if M[t][b] == 0:
                        continue
                    r, c = divmod(t, 3)
                    letter = d if j == 0 else ((r + d) % 3 if j == 1 else (c + d) % 3)
                    h[letter] += M[t][b]
                m = [bal(sz, phi[b], col) for col in range(3)]
                lo_sum += lo3(h[0], h[1], h[2], m[0], m[1], m[2], sz)
                hi_sum += hi3(h[0], h[1], h[2], m[0], m[1], m[2])
            assert K + 1 <= lo_sum + (j + 1) and hi_sum <= K + (j + 1)
    return {"q": q, "M": M, "phi": phi, "shape": list(sh)}


# ---------------------------------------------------------------------------
# Lean emitters
# ---------------------------------------------------------------------------

def build_keytree_expr(items: list[tuple[int, list[int]]], indent: int = 2) -> str:
    if not items:
        return ".leaf"
    mid = len(items) // 2
    k, v = items[mid]
    left = build_keytree_expr(items[:mid], indent + 2)
    right = build_keytree_expr(items[mid + 1 :], indent + 2)
    if left == ".leaf" and right == ".leaf":
        return f"(.node .leaf {k} {v} .leaf)"
    pad = " " * indent
    return f"(.node\n{pad}{left}\n{pad}{k} {v}\n{pad}{right})"


def build_keytree_split(
    prefix: str,
    items: list[tuple[int, list[int]]],
    split_depth: int,
    subdefs: list[str],
    indent: int = 2,
) -> str:
    if not items:
        return ".leaf"
    if split_depth == 0:
        nm = f"{prefix}_sub{len(subdefs)}"
        subdefs.append(f"def {nm} : KeyTree :=\n  {build_keytree_expr(items, indent=2)}\n")
        return nm
    mid = len(items) // 2
    k, v = items[mid]
    left = build_keytree_split(prefix, items[:mid], split_depth - 1, subdefs, indent + 2)
    right = build_keytree_split(prefix, items[mid + 1 :], split_depth - 1, subdefs, indent + 2)
    pad = " " * indent
    return f"(.node\n{pad}{left}\n{pad}{k} {v}\n{pad}{right})"


def pack_codes_48(cs: list[int]) -> str:
    packed_chunks = []
    for i in range(0, len(cs), 64):
        sub = cs[i : i + 64]
        val = 0
        for code in sub:
            assert 0 <= code < (1 << 48)
            val = (val << 48) | code
        packed_chunks.append(f"({len(sub)}, 0x{val:x})")
    return "[" + ", ".join(packed_chunks) + "]"


def gen_walk_data(
    out_dir: Path,
    good_shapes: list[list[int]],
    bad_shapes: list[list[int]],
    res_list: list[list[int]],
) -> None:
    g_items = sorted(((shape_key(sh), sh) for sh in good_shapes), key=lambda x: x[0])
    assert len({k for k, _ in g_items}) == len(g_items)
    g_subdefs: list[str] = []
    g_expr = build_keytree_split("goodTree8", g_items, split_depth=4, subdefs=g_subdefs, indent=2)

    b_items = sorted(((shape_key(sh), sh) for sh in bad_shapes), key=lambda x: x[0])
    assert len({k for k, _ in b_items}) == len(b_items)
    b_subdefs: list[str] = []
    b_expr = build_keytree_split("badTree8", b_items, split_depth=3, subdefs=b_subdefs, indent=2)

    lines = [
        "import Mathproofs.Combinatorics.TernaryTokushigeWalkK",
        "",
        "/-!",
        "# Good- and bad-shape lookup trees and residual split-block list for k = 8",
        "",
        "Generated by `research/ternary-hamming-burning-12/tokushige8-lean/generate_tokushige8_walk.py`.",
        "-/",
        "",
        "namespace Tokushige8",
        "",
        "open TokushigeWalkK",
        "",
        "/-- 16 balanced subtrees (depth <= 7 each) composing `goodTree8`. -/",
        *g_subdefs,
        "/-- Balanced base-16 `KeyTree` of all 917 certified good shapes for `k = 8`. -/",
        f"def goodTree8 : KeyTree :=\n  {g_expr}",
        "",
        "theorem goodTree8_valid : goodTree8.valid = true := by decide +kernel",
        "",
        "/-- 8 balanced subtrees (depth <= 6 each) composing `badTree8`. -/",
        *b_subdefs,
        "/-- Balanced base-16 `KeyTree` of all 374 bad shapes for `k = 8`. -/",
        f"def badTree8 : KeyTree :=\n  {b_expr}",
        "",
        "theorem badTree8_valid : badTree8.valid = true := by decide +kernel",
        "",
        "/-- The single `CanonMax` profile of `k = 8` handled by split-block redistribution. -/",
        f"def res8 : List (List Nat) := {res_list}",
        "",
        "/-- Unpack `n` 48-bit certificate codes from `x` (lowest 48 bits = last element) onto `acc`. -/",
        "def unpackChunk : Nat → Nat → List Nat → List Nat",
        "  | 0, _, acc => acc",
        "  | n + 1, x, acc => unpackChunk n (x >>> 48) ((x &&& 0xffffffffffff) :: acc)",
        "",
        "/-- Unpack a list of `(count, packed48)` chunks into a flat certificate stream. -/",
        "def unpackChunks : List (Nat × Nat) → List Nat",
        "  | [] => []",
        "  | (n, x) :: rest => unpackChunk n x (unpackChunks rest)",
        "",
        "end Tokushige8",
        "",
    ]
    write_if_changed(out_dir / "TernaryTokushige8WalkData.lean", "\n".join(lines))


def gen_walk_shards(out_dir: Path, bad_entries: list[dict]) -> list[list[dict]]:
    # LPT balance across NUM_SHARDS by number of CanonMax profiles
    weighted = sorted(bad_entries, key=lambda e: (-len(e["cs"]), e["sh"]))
    shards: list[list[dict]] = [[] for _ in range(NUM_SHARDS)]
    loads = [0] * NUM_SHARDS
    for e in weighted:
        idx = min(range(NUM_SHARDS), key=lambda i: (loads[i], i))
        shards[idx].append(e)
        loads[idx] += len(e["cs"])

    for idx, shd in enumerate(shards, start=1):
        shd.sort(key=lambda e: e["sh"])
        tot_p = sum(len(e["cs"]) for e in shd)
        lines = [
            "import Mathproofs.Combinatorics.TernaryTokushige8WalkData",
            "",
            "/-!",
            f"# Bad-shape coalescing walk for k = 8, shard {idx:02d} ({len(shd)} bad shapes, {tot_p} CanonMax profiles)",
            "",
            f"Shapes with more than {SPLIT_THRESHOLD} profiles are checked separately for each value of `n₁`.",
            "A single group can still exceed this threshold.",
            "",
            "Generated by `research/ternary-hamming-burning-12/tokushige8-lean/generate_tokushige8_walk.py`.",
            "-/",
            "",
            "namespace Tokushige8",
            "",
            "open TokushigeWalkK",
            "",
        ]
        cov_names: list[str] = []
        for j, e in enumerate(shd):
            sh = e["sh"]
            n0 = e["n0"]
            rem8 = e["rem8"]
            rem_s = "[" + ", ".join(f"({v}, {c})" for v, c in rem8) + "]"
            cs = e["cs"]
            cov_nm = f"badShape8_{idx:02d}_{j}_cov"
            cov_names.append(cov_nm)
            if len(cs) <= SPLIT_THRESHOLD:
                thm_nm = f"walk8_{idx:02d}_{j}_ok"
                packed_s = pack_codes_48(cs)
                lines.append(
                    f"theorem {thm_nm} : walkBadShapeOK goodTree8 res8 8 {sh} {n0} {rem_s} (unpackChunks {packed_s}) = true := by decide +kernel"
                )
                lines.append(
                    f"theorem {cov_nm} : BadShapeCovered 8 goodTree8.vals res8 {sh} := badShapeCovered_of_ok goodTree8_valid {thm_nm}"
                )
            else:
                pick_entries = e["picks"]
                bk = shape_key(sh)
                picks_s = (
                    "["
                    + ", ".join(
                        f"({n1}, [" + ", ".join(f"({v}, {c})" for v, c in r7) + "])"
                        for n1, r7, _ in pick_entries
                    )
                    + "]"
                )
                p_thms = []
                for p_idx, (n1, r7, p_cs) in enumerate(pick_entries):
                    r7_s = "[" + ", ".join(f"({v}, {c})" for v, c in r7) + "]"
                    packed_s = pack_codes_48(p_cs)
                    p_nm = f"walk8_{idx:02d}_{j}_p{p_idx}"
                    p_thms.append(p_nm)
                    lines.append(
                        f"theorem {p_nm} : (walk7 goodTree8 res8 8 {bk} {n0} {n1} {r7_s} (unpackChunks {packed_s})).isSome = true := by decide +kernel"
                    )
                lines.append(f"theorem {cov_nm} : BadShapeCovered 8 goodTree8.vals res8 {sh} := by")
                lines.append(
                    f"  refine badShapeCovered_of_picks goodTree8_valid (n0 := {n0}) (rem8 := {rem_s}) (by decide) ?_"
                )
                lines.append("  intro p hp")
                lines.append(f"  have hp' : p ∈ ({picks_s} : List (Nat × List (Nat × Nat))) := (show picks {rem_s} = {picks_s} by decide) ▸ hp")
                lines.append("  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'")
                lines.append("  rcases hp' with " + " | ".join(["rfl"] * len(p_thms)))
                for p_nm in p_thms:
                    lines.append(f"  · exact ⟨_, {p_nm}⟩")
            lines.append("")

        sh_list = [e["sh"] for e in shd]
        lines += [
            f"def badShapes8_{idx:02d} : List (List Nat) := [",
            "  " + ",\n  ".join(str(s) for s in sh_list),
            "]",
            "",
            f"theorem badShapes8_{idx:02d}_covered :",
            f"    ∀ sh ∈ badShapes8_{idx:02d}, BadShapeCovered 8 goodTree8.vals res8 sh := by",
            "  intro sh hsh",
            f"  simp only [badShapes8_{idx:02d}, List.mem_cons, List.not_mem_nil, or_false] at hsh",
            "  rcases hsh with " + " | ".join(["rfl"] * len(cov_names)),
            *[f"  · exact {nm}" for nm in cov_names],
            "",
            "end Tokushige8",
            "",
        ]
        write_if_changed(out_dir / f"TernaryTokushige8Walk{idx:02d}.lean", "\n".join(lines))
    return shards


def gen_walk_all(out_dir: Path) -> None:
    lines = [
        *[f"import Mathproofs.Combinatorics.TernaryTokushige8Walk{i:02d}" for i in range(1, NUM_SHARDS + 1)],
        "import Mathproofs.Combinatorics.TernaryTokushige8AllShapes",
        "",
        "/-!",
        "# Complete k = 8 partition bypass and bad-shape walk coverage",
        "",
        "Combines all 10 bad-shape walk shards (`TernaryTokushige8Walk01..10`), verifies",
        "`allPartsCoveredTree 25 goodTree8 badTree8 = true` in `O(N log N)`, and links",
        "`goodTree8.vals` / `badTree8.vals` to `goodShapes8_certified` / `badShapes8_covered`.",
        "",
        "Generated by `research/ternary-hamming-burning-12/tokushige8-lean/generate_tokushige8_walk.py`.",
        "-/",
        "",
        "namespace Tokushige8",
        "",
        "open TokushigeJointK TokushigeWalkK",
        "",
        "/-- All 374 bad shapes of `k = 8`. -/",
        "def badShapes8 : List (List Nat) :=",
        "  " + " ++ ".join(f"badShapes8_{i:02d}" for i in range(1, NUM_SHARDS + 1)),
        "",
        "/-- Every partition of `25` into `≤ 9` positive parts lies in `goodTree8` or `badTree8`. -/",
        "theorem allPartsCovered8 : allPartsCoveredTree 25 goodTree8 badTree8 = true := by",
        "  decide +kernel",
        "",
        "/-- `goodTree8.vals` equals `sortByKey goodShapes8` (`O(N log N)`). -/",
        "theorem goodTree8_eq_sorted : (goodTree8.vals == sortByKey goodShapes8) = true := by",
        "  decide +kernel",
        "",
        "/-- `badTree8.vals` equals `sortByKey badShapes8` (`O(N log N)`). -/",
        "theorem badTree8_eq_sorted : (badTree8.vals == sortByKey badShapes8) = true := by",
        "  decide +kernel",
        "",
        "/-- Every shape stored in `goodTree8` satisfies `ShapeCertified 8`. -/",
        "theorem goodTree8_certified : ∀ sh ∈ goodTree8.vals, ShapeCertified 8 sh := fun sh hsh =>",
        "  goodShapes8_certified sh (mem_of_mem_sortByKey ((beq_iff_eq.mp goodTree8_eq_sorted) ▸ hsh))",
        "",
        "/-- Every bad shape of `k = 8` in `badShapes8` is covered by `goodTree8.vals` or `res8`. -/",
        "theorem badShapes8_covered : ∀ sh ∈ badShapes8, BadShapeCovered 8 goodTree8.vals res8 sh := by",
        "  intro sh hsh",
        "  unfold badShapes8 at hsh",
        "  simp only [List.mem_append] at hsh",
    ]

    def unpack_expr(n: int) -> str:
        if n == 0:
            return "h"
        return f"({unpack_expr(n - 1)} | h)"

    lines.append(f"  rcases hsh with {unpack_expr(NUM_SHARDS - 1)}")
    for i in range(1, NUM_SHARDS + 1):
        lines.append(f"  · exact badShapes8_{i:02d}_covered sh h")
    lines += [
        "",
        "/-- **Every bad shape in `badTree8.vals` is covered by `goodTree8.vals` or `res8`.** -/",
        "theorem badTree8_covered : ∀ sh ∈ badTree8.vals, BadShapeCovered 8 goodTree8.vals res8 sh :=",
        "  fun sh hsh => badShapes8_covered sh (mem_of_mem_sortByKey ((beq_iff_eq.mp badTree8_eq_sorted) ▸ hsh))",
        "",
        "end Tokushige8",
        "",
    ]
    write_if_changed(out_dir / "TernaryTokushige8WalkAll.lean", "\n".join(lines))


def gen_split(out_dir: Path, sp: dict) -> None:
    q = list(sp["q"])
    M = sp["M"]
    phi = sp["phi"]
    sh = sp["shape"]

    def fin9_fn(vals: list[int]) -> str:
        arms = " ".join(f"| {i} => {vals[i]}" for i in range(8)) + f" | _ => {vals[8]}"
        return f"fun b => match b.val with {arms}"

    m_arms = []
    for t in range(9):
        pat = "_" if t == 8 else str(t)
        m_arms.append(f"  | {pat} => {fin9_fn(M[t])}")

    lines = [
        "import Mathproofs.Combinatorics.TernaryTokushige8WalkData",
        "import Mathproofs.Combinatorics.TernaryTokushige8AllShapes",
        "",
        "/-!",
        "# Split-block residual profile for k = 8",
        "",
        f"Certifies the unique `CanonMax` profile `{q}` (orbit of `(2,2,2,2,2,2,4,4,5)`) by",
        f"splitting column types into block shape `{sh}` (`TokushigeSplitBlocks`).",
        "",
        "Generated by `research/ternary-hamming-burning-12/tokushige8-lean/generate_tokushige8_walk.py`.",
        "-/",
        "",
        "namespace Tokushige8",
        "",
        "open TernaryCover TernaryContingency TokushigeProblem TokushigeProduct TokushigeBlocks",
        "open Tokushige7 TokushigeSymmetry TokushigeJointK TokushigeSplitBlocks TokushigeWalkK",
        "",
        "/-- Split-block multiplicity matrix `M t b` for `q = [5, 4, 4, 2, 2, 2, 2, 2, 2]`. -/",
        "def splitM8 : Fin 9 → Fin 9 → Nat := fun t =>",
        "  match t.val with",
        *m_arms,
        "",
        "/-- Balanced phases for `splitM8`. -/",
        f"def splitPhi8 : Fin 9 → Nat := {fin9_fn(phi)}",
        "",
        f"theorem splitM8_shape : shapeOf (splitBlockSize splitM8) = {sh} := by decide",
        "",
        "theorem splitM8_firstBands :",
        "    FirstBandsSplit 8 splitM8 (fun b => balVec (splitBlockSize splitM8 b) (splitPhi8 b)) :=",
        "  firstBandsSplit_of_ok (by decide)",
        "",
        "/-- **Solvability of every `res8` profile (the single split-block profile of `k = 8`).** -/",
        "theorem res8_solvable (u : Fin 25 → Word) (hu : ∀ j, (u j).length = 25)",
        "    (hres : toList9 (profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)) ∈ res8) :",
        "    Solvable 8 u := by",
        "  simp only [res8, List.mem_cons, List.not_mem_nil, or_false] at hres",
        "  have hrow : ∀ t : Fin 9,",
        "      profile (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩) t = sum9 (splitM8 t) := by",
        "    intro t",
        "    simp only [toList9, List.cons.injEq, and_true] at hres",
        "    rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | i, hi⟩",
        "    · exact hres.1",
        "    · exact hres.2.1",
        "    · exact hres.2.2.1",
        "    · exact hres.2.2.2.1",
        "    · exact hres.2.2.2.2.1",
        "    · exact hres.2.2.2.2.2.1",
        "    · exact hres.2.2.2.2.2.2.1",
        "    · exact hres.2.2.2.2.2.2.2.1",
        "    · exact hres.2.2.2.2.2.2.2.2",
        "    · omega",
        "  have hcert : ShapeCertified 8 (shapeOf (splitBlockSize splitM8)) := by",
        "    rw [splitM8_shape]",
        f"    exact goodShapes8_certified _ (List.elem_iff.mp (by decide +kernel : goodShapes8.contains {sh} = true))",
        "  exact statement_of_shapeCertified_split (by decide) u hu splitM8 splitPhi8 hrow hcert splitM8_firstBands",
        "",
        "end Tokushige8",
        "",
    ]
    write_if_changed(out_dir / "TernaryTokushige8Split.lean", "\n".join(lines))


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-dir", type=Path, default=LEAN_DIR)
    args = ap.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)

    good_shapes = load_good_shapes()
    good_set = {tuple(sh) for sh in good_shapes}
    good_keys = {shape_key(sh) for sh in good_shapes}
    all_parts = enum_parts(9, N, 1)
    assert len(all_parts) == 1291
    bad_shapes = [sh for sh in all_parts if tuple(sh) not in good_set]
    assert len(bad_shapes) == 374

    certs, n_merge2, n_coalu = load_coalesced_certs(good_keys)
    sp = load_split_cert(good_set)
    assert sp["q"] not in certs
    certs[sp["q"]] = 0

    visited: set[tuple[int, ...]] = set()
    bad_entries: list[dict] = []
    for sh in bad_shapes:
        padded = sorted(sh + [0] * (9 - len(sh)), reverse=True)
        n0 = padded[0]
        cnt = Counter(padded[1:])
        rem8 = sorted(cnt.items(), reverse=True)
        pick_entries = []
        cs = []
        for n1, r7 in picks_py(rem8):
            p_leaves = walk7_collect(n0, n1, r7)
            p_cs = []
            for q in p_leaves:
                assert q in certs, f"Missing certificate for CanonMax profile {q} of shape {sh}"
                assert q not in visited, f"Duplicate visit to {q}"
                visited.add(q)
                p_cs.append(certs[q])
                cs.append(certs[q])
            pick_entries.append((n1, r7, p_cs))
        bad_entries.append({"sh": sh, "n0": n0, "rem8": rem8, "cs": cs, "picks": pick_entries})

    assert len(visited) == len(certs) == 154190

    gen_walk_data(args.out_dir, good_shapes, bad_shapes, [list(sp["q"])])
    shards = gen_walk_shards(args.out_dir, bad_entries)
    gen_walk_all(args.out_dir)
    gen_split(args.out_dir, sp)

    print(
        f"Generated k=8 walk & split modules in {args.out_dir}: "
        f"{len(good_shapes)} good shapes, {len(bad_shapes)} bad shapes, "
        f"{len(visited)} CanonMax profiles ({n_merge2} merge2 + {n_coalu} coalU + 1 split)"
    )
    for i, shd in enumerate(shards, start=1):
        print(f"  Walk{i:02d}: {len(shd):2d} bad shapes, {sum(len(e['cs']) for e in shd):5d} profiles")


if __name__ == "__main__":
    main()
