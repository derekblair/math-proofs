import sys, math
sys.dont_write_bytecode = True
sys.path.insert(0, '/workspace/research/STRC6')
import cegar_d4 as cg

def exact_lemma4_bounds(D, T, extra_graph_constraints=False):
    """
    Exact enumeration of all (n, r0) consistent with:
    - ReducedWitness fields: 2 <= r0 <= 2*D, T <= D*(r0-2)+1, T <= (D-1)*r0+1,
      r0 <= n <= r0 + (D-1)*(r0-2), 2*T <= n*D
    - reduced_even_of_odd_delta: if r0 == 2*D and D%2 == 1, n % 2 == 0
    - lemma3_master_budget: a_S + s_S + nonCliqueR0 <= D*(r0-2) + 1 - T
    - lemma4_b_all_eq: b_all + 2*a_S + s_S + k11 = (D-1)*(r0-2)
    - lemma4_O_bound (if O > 0): exists x, k >= 1, k * O <= b_all,
      x <= min(D-2, a_S), O <= (D+1) + (D-3)*(x + k)
    If extra_graph_constraints=True, also enforces valid graph/witness constraints
    NOT currently in lemma4_bounds:
      a_S <= (r0-2)*(r0-3)//2, x <= r0-3, k <= min(D, r0-2),
      and at r0 == 2*D: s_S == 0, k11 == 0.
    """
    out = []
    lo_hs = (2 * T + D - 1) // D
    for r0 in range(2, 2 * D + 1):
        if T > D * (r0 - 2) + 1 or T > (D - 1) * r0 + 1:
            continue
        B = D * (r0 - 2) + 1 - T
        max_O = 0  # O = 0 (n = r0) is ALWAYS allowed by lemma4_O_bound (vacuously hO false)!
        best_witness = None
        a_max = B
        if extra_graph_constraints:
            a_max = min(a_max, (r0 - 2) * (r0 - 3) // 2)
        for a in range(a_max + 1):
            b_max = (D - 1) * (r0 - 2) - 2 * a
            if b_max < 0:
                continue
            # s_S = 0, k11 = 0 maximizes b_all, and s_S=0,k11=0 is always feasible in the arithmetic
            x_max = min(D - 2, a)
            if extra_graph_constraints:
                x_max = min(x_max, max(0, r0 - 3))
            # k >= 1, k * O <= b_max, O <= (D+1) + (D-3)*(x+k)
            k_hi = b_max if b_max >= 1 else 1
            if extra_graph_constraints:
                k_hi = min(k_hi, D, r0 - 2)
            for k in range(1, k_hi + 1):
                O_val = min(b_max // k, (D + 1) + (D - 3) * (x_max + k))
                if O_val > max_O:
                    max_O = O_val
                    best_witness = (a, b_max, x_max, k)
        hi = min(r0 + max_O, r0 + (D - 1) * (r0 - 2))
        lo = max(r0, lo_hs)
        ns = [n for n in range(lo, hi + 1) if not (r0 == 2 * D and D % 2 == 1 and n % 2 == 1)]
        out.append((r0, lo, hi, len(ns), max_O, best_witness))
    return out

def est_cells(D, T):
    out = []
    lo_hs = -(-2 * T // D)
    for r0 in range(2, 2 * D + 1):
        if T > D * (r0 - 2) + 1 or T > (D - 1) * r0 + 1:
            continue
        B = D * (r0 - 2) + 1 - T
        if B < 0:
            continue
        best = -1
        for a in range(B + 1):
            b = (D - 1) * (r0 - 2) - 2 * a
            if b < 0:
                continue
            x = min(D - 2, a)
            for k in range(1, b + 2):
                best = max(best, min(b // k, D + 1 + (D - 3) * (x + k)))
        if best < 0:
            continue
        hi = min(r0 + best, r0 + (D - 1) * (r0 - 2))
        lo = max(r0, lo_hs)
        ns = [n for n in range(lo, hi + 1) if not (r0 == 2 * D and D % 2 == 1 and n % 2)]
        out.append((r0, lo, hi, len(ns), best))
    return out

def count_profiles(D, r0):
    ord_p = []
    unord_p = []
    for k11 in range(r0 - 1):
        for k10 in range(r0 - 1 - k11):
            k01 = (r0 - 2) - k11 - k10
            if k11 + k10 <= D - 1 and k11 + k01 <= D - 1:
                ord_p.append((k11, k10, k01))
                if k10 >= k01:
                    unord_p.append((k11, k10, k01))
    return len(ord_p), len(unord_p), unord_p

for D, T in [(4, 12), (5, 16), (6, 46), (6, 21), (7, 26), (8, 31), (9, 36), (10, 41)]:
    e = est_cells(D, T)
    ex0 = exact_lemma4_bounds(D, T, False)
    ex1 = exact_lemma4_bounds(D, T, True)
    print(f"=== D={D} T={T}: est={sum(c[3] for c in e)}, exact={sum(c[3] for c in ex0)}, extra={sum(c[3] for c in ex1)} ===")
    if [(x[0],x[1],x[2],x[3]) for x in e] != [(x[0],x[1],x[2],x[3]) for x in ex0]:
        print("  DIFF est vs exact!")
    if [(x[0],x[1],x[2],x[3]) for x in ex0] != [(x[0],x[1],x[2],x[3]) for x in ex1]:
        print("  DIFF exact vs extra:")
        for a, b in zip(ex0, ex1):
            if a[:4] != b[:4]:
                print("   ", a, "vs", b)
    if (D, T) in [(6, 21), (6, 46), (5, 16)]:
        for row in ex0:
            r0, lo, hi, cnt, mo, bw = row
            op, up, plist = count_profiles(D, r0)
            print(f"  r0={r0:2d}: n={lo}..{hi} ({cnt:2d} cells), maxO={mo:2d}, witness(a,b,x,k)={bw}, profs(ord/unord)={op}/{up}")
