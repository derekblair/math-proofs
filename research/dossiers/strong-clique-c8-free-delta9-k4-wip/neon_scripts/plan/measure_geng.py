# Neon brainstorm/plan, not a proof; native review pending
"""Measure exact connected C8-free, dense-free (no 7-set >= 18 edges), Delta <= 9 component counts via genc8d7,
and test strong-clique circumference / QH on key exterior families for cells (1,6), (2,5), (3,4), (3,3), (4,3)."""

import subprocess
import time
import itertools
import networkx as nx

GENC8D7 = "/workspace/research/STRC6/k4d10/tools/nauty2_8_9/genc8d7"

def run_geng(n, emin, emax, connected=True, dmax=9, timeout_s=45):
    cmd = [GENC8D7, "-q"]
    if connected: cmd.append("-c")
    cmd.append(f"-D{dmax}")
    cmd.extend([str(n), f"{emin}:{emax}"])
    t0 = time.time()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s)
        lines = [l.strip() for l in p.stdout.splitlines() if l.strip()]
        return len(lines), lines, time.time() - t0, False
    except subprocess.TimeoutExpired:
        return -1, [], time.time() - t0, True

print("=== 1. Connected C8-free, dense-free (no 7-set >= 18), Delta <= 9 component counts ===")
specs = [
    # (cell, n, e_list)
    ("(4,3)/(3,3)", 6, list(range(9, 16))),
    ("(4,3)/(3,3)", 7, list(range(9, 18))),
    ("(3,4)",       8, list(range(16, 21))),
    ("(3,4)",       9, list(range(16, 24))),
    ("(2,5)",      10, list(range(24, 27))),
    ("(2,5)",      11, list(range(25, 31))),
    ("(1,6)",      12, list(range(32, 35))),
    ("(1,6)",      13, list(range(34, 37))),
]

saved_lists = {}
for tag, n, es in specs:
    print(f"\n--- {tag}: n = {n} (connected, C8-free, dense-free, D<=9) ---")
    tot = 0
    for e in reversed(es):
        cnt, lines, dt, to = run_geng(n, e, e, connected=True, dmax=9, timeout_s=45)
        if to:
            print(f"  n={n:2d} e={e:2d}: TIMEOUT (>45s)", flush=True)
        else:
            tot += cnt
            print(f"  n={n:2d} e={e:2d}: {cnt:7d} graphs ({dt:.2f}s)", flush=True)
            if (n in (8, 9, 10, 11, 13)) and cnt <= 5000 and cnt > 0:
                saved_lists[(n, e)] = lines
    print(f"  Subtotal (non-timeout) n={n}: {tot}")

# Also save the exact 9-vertex >=16..23 and 8-vertex >=16..20 and 11-vertex >=25..30 and 13-vertex >=34..36 to /tmp/k4d9/
for (n, e), lines in saved_lists.items():
    with open(f"/tmp/k4d9/d7_n{n}_e{e}.g6", "w") as f:
        f.write("# Neon brainstorm/plan, not a proof; native review pending\n")
        for l in lines:
            f.write(l + "\n")

print("\n=== 2. Inspecting the (1,6) n=13, e>=34 and (2,5) n=11, e>=25 graphs! ===")
def max_cycle_ge8(G):
    # Quick check: does G have a cycle of length >= 9? (already C8-free)
    # Wait: if G is 2-connected with min deg >= 4 on n>=8, Dirac gives cycle >= 8 (hence >=9 since C8-free)
    # Also check strong-clique compatibility: does G have a 2K2? (Just informative, since G_big can add non-C edges!)
    degs = sorted((d for _, d in G.degree()), reverse=True)
    biconn = nx.is_biconnected(G)
    cuts = list(nx.articulation_points(G))
    blocks = [len(b) for b in nx.biconnected_components(G)]
    return degs, biconn, len(cuts), sorted(blocks, reverse=True)

for n, emin, emax in [(13, 34, 36), (11, 27, 30), (10, 25, 26)]:
    for e in range(emax, emin - 1, -1):
        lines = saved_lists.get((n, e), [])
        if not lines: continue
        print(f"  n={n} e={e} ({len(lines)} graphs):")
        for l in lines[:8]:
            G = nx.from_graph6_bytes(l.encode())
            degs, biconn, ncuts, blocks = max_cycle_ge8(G)
            print(f"    degs={degs} biconn={biconn} cuts={ncuts} blocks={blocks}")

print("\n=== 3. Checking Strong-Clique Circumference <= 7 on n=11..15 (Uc with Delta<=9) ===")
# Compute Uc_d9(n): max edges of C8-free, dense-free, circumference <= 7, Delta <= 9 graph
# Note: in circumference <= 7, every 2-connected graph on >=8 vertices has min deg <= 3 (Dirac!).
# Wait: does circumference <= 7 allow a cut-vertex split with sides a, b (a+b = n+1)?
# YES, and at cut vertex s, deg(s) = deg_A(s) + deg_B(s) <= 9!
# Even WITHOUT tracking deg(s), U(n) for circumference <= 7 and dense-free is:
U = {1:0, 2:1, 3:3, 4:6, 5:10, 6:15, 7:17}
for n in range(8, 16):
    # deg <= 3 vertex deletion: U[n-1] + 3
    best_e = U[n - 1] + 3
    src = f"del({n-1})+3"
    # disconnected split a + b = n
    for a in range(1, n // 2 + 1):
        b = n - a
        if U[a] + U[b] > best_e:
            best_e = U[a] + U[b]; src = f"disc({a}+{b})"
    # cut-vertex split a + b = n + 1
    for a in range(2, (n + 1) // 2 + 1):
        b = n + 1 - a
        val = U[a] + U[b]
        # If D <= 9 and a == 6 and b == 6: both sides K6 gives deg(s) = 10 > 9, so at most 29!
        if a == 6 and b == 6:
            val = 29 # since K6.K6 has deg(s)=10 > 9
        if val > best_e:
            best_e = val; src = f"cut({a}+{b})"
    U[n] = best_e
    print(f"  Uc_d9({n:2d}) = {best_e:2d}  (via {src})")
