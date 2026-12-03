# Neon brainstorm/plan, not a proof; native review pending
"""Section (0) extra checks: bipartite (U_A, U_B) candidates and small-n genc8 check at Delta=9."""

import itertools
import subprocess
import time

D = 9

def is_c8_free_bip(adjL, nL, nR):
    # Bipartite C8: l0-r0-l1-r1-l2-r2-l3-r3-l0
    # Enumerate 4-subsets of L? Only if nL small, or DFS from l0 < l1,l2,l3
    for l0 in range(nL):
        nbrs = list(adjL[l0])
        if len(nbrs) < 2: continue
        # Find 4-vertex path l0 - r0 - l1 - r1 - l2 - r2 - l3 - r3 - l0
        # Build adjR
        adjR = [[] for _ in range(nR)]
        for l in range(l0, nL):
            for r in adjL[l]:
                adjR[r].append(l)
        nbr_set = set(nbrs)
        for r0 in nbrs:
            for l1 in adjR[r0]:
                if l1 <= l0: continue
                for r1 in adjL[l1]:
                    if r1 == r0: continue
                    for l2 in adjR[r1]:
                        if l2 <= l0 or l2 == l1: continue
                        for r2 in adjL[l2]:
                            if r2 == r0 or r2 == r1: continue
                            for l3 in adjR[r2]:
                                if l3 <= l0 or l3 == l1 or l3 == l2: continue
                                for r3 in adjL[l3]:
                                    if r3 > r0 and r3 != r1 and r3 != r2 and r3 in nbr_set:
                                        return False
    return True

# Test bipartite graphs G=(A,B) formed by U_A (size a), U_B (size b), a+b <= 7,
# complete K_{a,b} between U_A and U_B (or minus a subset), plus chain graphs from U_A to B' and U_B to A'.
# Actually: if every edge of C meets U_A or U_B, max edges with complete K_{a,b} + K_{a, D-b} + K_{b, D-a}
# is a*b + a*(D-b) + b*(D-a) = D*(a+b) - a*b. Let's test chain-degree profiles on U_A -> B' and U_B -> A'
# with complete K_{a,b} (the strongest joining between the two sides).
best_bip = (0, None)
for a in range(1, 8):
    for b in range(0, 8 - a):
        # degrees from U_A into B' are dA[0] >= dA[1] >= ... >= dA[a-1] <= D - b
        # degrees from U_B into A' are dB[0] >= ... >= dB[b-1] <= D - a
        # Enumerate non-increasing tuples
        def noninc(k, hi):
            if k == 0: yield (); return
            for x in range(hi, -1, -1):
                for rest in noninc(k - 1, x):
                    yield (x,) + rest
        for dA in noninc(a, D - b):
            # quick C8 filter on U_A -> B' alone: avoid (4,4,3,2)
            if a >= 4 and dA[1] >= 4 and dA[2] >= 3 and dA[3] >= 2: continue
            sA = sum(dA)
            for dB in noninc(b, D - a):
                if b >= 4 and dB[1] >= 4 and dB[2] >= 3 and dB[3] >= 2: continue
                m = a * b + sA + sum(dB)
                if m <= best_bip[0]: continue
                # build bipartite graph: L = U_A (0..a-1) + A' (a..a+max(dB)-1)
                # R = U_B (0..b-1) + B' (b..b+max(dA)-1)
                nAext = dB[0] if b > 0 else 0
                nBext = dA[0] if a > 0 else 0
                nL = a + nAext
                nR = b + nBext
                adjL = [set() for _ in range(nL)]
                for i in range(a):
                    for j in range(b): adjL[i].add(j)
                    for j in range(dA[i]): adjL[i].add(b + j)
                for j in range(b):
                    for i in range(dB[j]): adjL[a + i].add(j)
                if is_c8_free_bip(adjL, nL, nR):
                    best_bip = (m, (a, b, dA, dB))
print("Best bipartite K_{a,b} + dual-chain construction at D=9:", best_bip)

# Also check with arbitrary bipartite graph between U_A and U_B? No, missing an edge between U_A and U_B
# prevents a C-edge at that U_A vertex and a C-edge at that U_B vertex from being joined (since no edges in A'xB' unless added).
# Wait: what if we DO add edges between A' and B'? That's just a general chain graph (max 33)!

# Check genc8 counts for n=8..13 with -D9 (maximum edges in C8-free graph with max degree <= 9)
genc8 = "/workspace/research/STRC6/k4d10/tools/nauty2_8_9/genc8"
print("\n=== ex(n, C8; Delta <= 9) via genc8 -D9 ===")
for n, lo in [(8, 20), (9, 22), (10, 25), (11, 28), (12, 31), (13, 34)]:
    t0 = time.time()
    best_e = -1
    for e in range(min(n*(n-1)//2, n*9//2), lo - 1, -1):
        p = subprocess.run([genc8, "-q", "-D9", str(n), f"{e}:{e}"], capture_output=True, text=True)
        cnt = len([l for l in p.stdout.splitlines() if l.strip()])
        if cnt > 0:
            best_e = e
            print(f"  n={n:2d}: ex(n, C8; D<=9) = {e} ({cnt} graphs) [{time.time()-t0:.2f}s]")
            break
    if best_e == -1:
        print(f"  n={n:2d}: < {lo} [{time.time()-t0:.2f}s]")
