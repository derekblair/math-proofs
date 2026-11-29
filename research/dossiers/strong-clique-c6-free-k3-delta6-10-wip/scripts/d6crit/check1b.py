import sys
sys.dont_write_bytecode = True
sys.path.insert(0, '/workspace/research/STRC6')
import cegar_d4 as cg

# Check 1b: trivial simple-graph edge bound T <= C(n,2) - 2*(n-r0) and also max edges from deg(0),deg(1)<=r0-1
def check_trivial_dead(D, T):
    lo_hs = -(-2 * T // D)
    dead = []
    for r0 in range(2, 2 * D + 1):
        if T > D * (r0 - 2) + 1 or T > (D - 1) * r0 + 1:
            continue
        # compute est.py hi
        B = D * (r0 - 2) + 1 - T
        best = -1
        for a in range(B + 1):
            b = (D - 1) * (r0 - 2) - 2 * a
            if b < 0: continue
            x = min(D - 2, a)
            for k in range(1, b + 2):
                best = max(best, min(b // k, D + 1 + (D - 3) * (x + k)))
        hi = min(r0 + best, r0 + (D - 1) * (r0 - 2))
        lo = max(r0, lo_hs)
        for n in range(lo, hi + 1):
            if r0 == 2 * D and D % 2 == 1 and n % 2 == 1:
                continue
            max_e_no01O = n * (n - 1) // 2 - 2 * (n - r0)
            # Also handshaking with deg(0)+deg(1) = r0 + k11 <= min(2*(r0-1), 2*D) and deg(o) <= min(D, n-3)
            max_deg_sum = min(2 * (r0 - 1), 2 * D) + (r0 - 2) * min(D, n - 1) + (n - r0) * min(D, n - 3)
            max_e = min(max_e_no01O, max_deg_sum // 2)
            if max_e < T:
                dead.append((n, r0, max_e_no01O, max_deg_sum // 2))
    return dead

for D, T in [(4,12),(5,16),(6,21),(7,26),(8,31),(9,36),(10,41)]:
    d = check_trivial_dead(D, T)
    print(f"D={D} T={T}: trivially dead small-n cells ({len(d)}): {d}")

# Verify D=5 base CNF max and D=7..10 max base CNF in FEASIBILITY.md
for D, T in [(5, 16), (6, 21), (7, 26), (8, 31), (9, 36), (10, 41)]:
    lo_hs = -(-2 * T // D)
    max_n = 0
    max_r0 = 0
    for r0 in range(2, 2 * D + 1):
        if T > D * (r0 - 2) + 1 or T > (D - 1) * r0 + 1:
            continue
        B = D * (r0 - 2) + 1 - T
        best = -1
        for a in range(B + 1):
            b = (D - 1) * (r0 - 2) - 2 * a
            if b < 0: continue
            x = min(D - 2, a)
            for k in range(1, b + 2):
                best = max(best, min(b // k, D + 1 + (D - 3) * (x + k)))
        hi = min(r0 + best, r0 + (D - 1) * (r0 - 2))
        if hi > max_n:
            max_n, max_r0 = hi, r0
    cl, nv = cg.cnf_gen(max_n, max_r0, D, T)
    print(f"D={D} T={T}: max (n,r0)=({max_n},{max_r0}) base_cnf vars={nv} clauses={len(cl)}")
