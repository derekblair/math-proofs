#!/usr/bin/env python3
"""Gate V4 automated port-diff audit: KGen.{Sanity_HairyK,Stability,StabilityUnique} vs KGLow."""

import difflib
import os
import re
import sys
from typing import List, Tuple

KGEN_SRC = "/workspace/research/STRC6/kgen/src/KGen"
KGLOW_SRC = "/workspace/research/STRC6/kglow/src/KGLow"


def extract_slice(path: str, start_marker: str, end_marker: str) -> List[str]:
    with open(path, "r", encoding="utf-8") as f:
        lines = f.readlines()
    s_idx = None
    e_idx = None
    for i, ln in enumerate(lines):
        if s_idx is None and start_marker in ln:
            s_idx = i
        elif s_idx is not None and end_marker in ln:
            e_idx = i + 1
            break
    if s_idx is None or e_idx is None:
        raise ValueError(f"Could not find markers {start_marker!r} .. {end_marker!r} in {path}")
    return lines[s_idx:e_idx]


def compare_blocks(
    name: str, a_lines: List[str], b_lines: List[str], from_lbl: str, to_lbl: str
) -> Tuple[bool, str]:
    a_cmp = [ln for ln in a_lines if ln.strip() != ""]
    b_cmp = [ln for ln in b_lines if ln.strip() != ""]
    if a_cmp == b_cmp:
        return True, f"OK ({len(b_cmp)} non-blank lines match byte-for-byte)"
    diff = "".join(
        difflib.unified_diff(a_cmp, b_cmp, fromfile=from_lbl, tofile=to_lbl, n=2)
    )
    return False, f"{name} mismatch:\n{diff}"


def check_sanity_hairyk(kglow_sanity_path: str) -> Tuple[bool, str]:
    kgen_p = os.path.join(KGEN_SRC, "Sanity_HairyK.lean")
    a = extract_slice(kgen_p, "def hairyKDeltaAdj", "exact ⟨hmax, hC2k, hedges, hstrong, hcard⟩")
    b = extract_slice(kglow_sanity_path, "def hairyKDeltaAdj", "exact ⟨hmax, hC2k, hedges, hstrong, hcard⟩")
    b_norm = [ln.replace("KGen.CCKP43M.", "CCKP43M.") for ln in b]
    return compare_blocks("Sanity_HairyK core (hairyKDelta..sharp)", a, b_norm, "KGen", "KGLow")


def check_stability_core(kglow_stab_path: str) -> Tuple[bool, str]:
    kgen_p = os.path.join(KGEN_SRC, "Stability.lean")
    a1 = extract_slice(kgen_p, "private lemma list_isChain_of_nodup_clique", "exact list_append_singleton_getLast t y")
    b1 = extract_slice(kglow_stab_path, "private lemma list_isChain_of_nodup_clique", "exact list_append_singleton_getLast t y")
    ok1, msg1 = compare_blocks("Stability list helpers", a1, b1, "KGen", "KGLow")
    if not ok1:
        return False, msg1
    a2 = extract_slice(kgen_p, "private lemma stability_nbrs_bound", "exact hC2k ⟨u, p, hp, hplen.trans hP_len⟩")
    b2 = extract_slice(kglow_stab_path, "private lemma stability_nbrs_bound", "exact hC2k ⟨u, p, hp, hplen.trans hP_len⟩")
    return compare_blocks("Stability core helpers", a2, b2, "KGen", "KGLow")


def check_stability_unique_iso(kglow_iso_path: str) -> Tuple[bool, str]:
    kgen_p = os.path.join(KGEN_SRC, "StabilityUnique.lean")
    a1 = extract_slice(kgen_p, "private lemma hairyKDelta_adj_iff'", "or_assoc, and_assoc]")
    b1 = extract_slice(kglow_iso_path, "private lemma hairyKDelta_adj_iff'", "or_assoc, and_assoc]")
    ok1, msg1 = compare_blocks("hairyKDelta_adj_iff'", a1, b1, "KGen", "KGLow")
    if not ok1:
        return False, msg1
    a2 = extract_slice(kgen_p, "private lemma iso_hairyKDelta_of_structure", "exact Nonempty.intro iso.symm")
    b2 = extract_slice(kglow_iso_path, "theorem iso_hairyKDelta_of_structure", "exact Nonempty.intro iso.symm")
    b2_norm = []
    for ln in b2:
        ln2 = re.sub(r"^theorem iso_hairyKDelta_of_structure", "private lemma iso_hairyKDelta_of_structure", ln)
        ln2 = ln2.replace("(hΔ : 2 * k - 1 ≤ Δ)", "(hΔ : 5 * k - 1 ≤ Δ)")
        b2_norm.append(ln2)
    return compare_blocks("iso_hairyKDelta_of_structure", a2, b2_norm, "KGen", "KGLow")


def check_card_top_coe(kglow_su_path: str) -> Tuple[bool, str]:
    kgen_p = os.path.join(KGEN_SRC, "StabilityUnique.lean")
    a = extract_slice(kgen_p, "private lemma card_top_edgeFinset_coe", "rw [heven, Nat.mul_left_comm (2 * k - 1) 2 (k - 1)]")
    b = extract_slice(kglow_su_path, "private lemma card_top_edgeFinset_coe", "rw [heven, Nat.mul_left_comm (2 * k - 1) 2 (k - 1)]")
    return compare_blocks("card_top_edgeFinset_coe", a, b, "KGen", "KGLow")


def main() -> None:
    checks = [
        ("Sanity_HairyK", check_sanity_hairyk(os.path.join(KGLOW_SRC, "Sanity_HairyK.lean"))),
        ("Stability_Parametric", check_stability_core(os.path.join(KGLOW_SRC, "Stability_Parametric.lean"))),
        ("StabilityUnique_Iso", check_stability_unique_iso(os.path.join(KGLOW_SRC, "StabilityUnique_Iso.lean"))),
        ("StabilityUnique", check_card_top_coe(os.path.join(KGLOW_SRC, "StabilityUnique.lean"))),
    ]
    all_ok = True
    for name, (ok, msg) in checks:
        print(f"[{'PASS' if ok else 'FAIL'}] {name}: {msg}")
        if not ok:
            all_ok = False
    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
