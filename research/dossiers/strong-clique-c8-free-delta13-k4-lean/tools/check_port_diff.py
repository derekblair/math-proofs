#!/usr/bin/env python3
"""Gate V4 automated port-diff audit: frozen KGLow.Staircase_Realize vs K4D13.Staircase_Realize_Low."""

import difflib
import os
import sys
from typing import List, Tuple

KGLOW_SRC = "/workspace/research/STRC6/kglow/src/KGLow"
K4D13_SRC = "/workspace/research/STRC6/k4d13/src/K4D13"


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


def check_staircase_realize_low(k4d13_path: str) -> Tuple[bool, str]:
    kglow_p = os.path.join(KGLOW_SRC, "Staircase_Realize.lean")
    with open(k4d13_path, "r", encoding="utf-8") as f:
        txt = f.read()

    # Check E4 mechanical header tags (D-MOD, D-NS, D-DEDUP, D-NAME, D-THRESH)
    if "public import KGLow.Staircase_Realize" not in txt:
        return False, "Missing D-MOD: public import KGLow.Staircase_Realize"
    if "namespace K4D13" not in txt or "end K4D13" not in txt:
        return False, "Missing D-NS: namespace K4D13 / end K4D13"
    if "open SimpleGraph KGen KGLow" not in txt:
        return False, "Missing D-NS: open SimpleGraph KGen KGLow"
    if "def IsStaircaseValid" in txt:
        return False, "D-DEDUP violation: IsStaircaseValid redefined"
    if "theorem c2k_of_staircase_simpleCycle_2k_low " not in txt:
        return False, "Missing D-NAME: c2k_of_staircase_simpleCycle_2k_low"
    if "(hΔ : 2 * k ≤ Δ)" not in txt:
        return False, "Missing D-THRESH: (hΔ : 2 * k ≤ Δ)"

    # Block 1: lines 23..42 (succMod_inj .. disjoint_extNbrs_U)
    a1 = extract_slice(kglow_p, "private lemma succMod_inj", "exact (Finset.mem_filter.mp hw).2.1")
    b1 = extract_slice(k4d13_path, "private lemma succMod_inj", "exact (Finset.mem_filter.mp hw).2.1")
    ok1, msg1 = compare_blocks("Staircase_Realize_Low helpers", a1, b1, "KGLow", "K4D13")
    if not ok1:
        return False, msg1

    # Block 2: theorem signature + body (lines 46..188 normalized for D-NAME and D-THRESH)
    a2 = extract_slice(kglow_p, "theorem c2k_of_staircase_simpleCycle_2k ", "exact hC2k ⟨u₀, p, hp, hplen⟩")
    b2 = extract_slice(k4d13_path, "theorem c2k_of_staircase_simpleCycle_2k_low ", "exact hC2k ⟨u₀, p, hp, hplen⟩")
    b2_norm = []
    for ln in b2:
        ln2 = ln.replace("theorem c2k_of_staircase_simpleCycle_2k_low ", "theorem c2k_of_staircase_simpleCycle_2k ")
        ln2 = ln2.replace("(hΔ : 2 * k ≤ Δ)", "(hΔ : 4 * k - 2 ≤ Δ)")
        b2_norm.append(ln2)
    return compare_blocks("c2k_of_staircase_simpleCycle_2k_low", a2, b2_norm, "KGLow", "K4D13")


def main() -> None:
    checks = [
        ("Staircase_Realize_Low", check_staircase_realize_low(os.path.join(K4D13_SRC, "Staircase_Realize_Low.lean"))),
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
