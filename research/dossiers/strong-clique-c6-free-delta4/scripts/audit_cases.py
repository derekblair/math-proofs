#!/usr/bin/env python3
"""Independent case-table audit against L149/Lemmas6 inequalities for Δ=4, T=12 and Δ=5, T=16."""

def max_O_lemma4(D: int, r0: int, T: int):
    """Maximize |O| subject to Lemma 3 & Lemma 4 exact integer inequalities."""
    B = D * (r0 - 2) + 1 - T  # a_S <= B
    if B < 0:
        return None
    best = 0
    for a_S in range(0, B + 1):
        b_all_max = (D - 1) * (r0 - 2) - 2 * a_S
        if b_all_max < 0:
            continue
        x_max = min(D - 2, a_S)
        for x in range(0, x_max + 1):
            for k in range(1, b_all_max + 2):
                o_bound_deg = b_all_max // k
                o_bound_2hop = (D + 1) + (D - 3) * (x + k)
                o = min(o_bound_deg, o_bound_2hop)
                if o > best:
                    best = o
    return best

def audit(D: int, T: int):
    n_min_hs = (2 * T + D - 1) // D
    print(f"=== Audit Δ={D}, T={T} (bound <= {T-1}), 2T/Δ => n >= {n_min_hs} ===")
    cases = []
    for r0 in range(2, 2 * D + 1):
        max_O = max_O_lemma4(D, r0, T)
        if max_O is None:
            continue
        n_lo = max(r0, n_min_hs)
        n_hi = r0 + max_O
        row = []
        for n in range(n_lo, n_hi + 1):
            if D % 2 == 1 and r0 == 2 * D and (n % 2 == 1):
                continue
            row.append((n, r0))
        cases.extend(row)
        par_note = " (Even n via Lemma 6 Δ-regular)" if (D % 2 == 1 and r0 == 2 * D) else ""
        print(f"  r0={r0:2d}, B={D*(r0-2)+1-T:2d}, max|O|={max_O:2d}, n_max={n_hi:2d}{par_note}: "
              f"{len(row):2d} cases -> {[x[0] for x in row]}")
    print(f"Total cases for Δ={D}, T={T}: {len(cases)}")
    return cases

if __name__ == "__main__":
    c4 = audit(4, 12)
    assert len(c4) == 34, f"Expected 34 cases for Δ=4, T=12, got {len(c4)}"
    c5 = audit(5, 16)
    assert len(c5) == 72, f"Expected 72 cases for Δ=5, T=16, got {len(c5)}"
    print("AUDIT PASSED: 34 cases for (Δ=4, T=12), 72 cases for (Δ=5, T=16).")
