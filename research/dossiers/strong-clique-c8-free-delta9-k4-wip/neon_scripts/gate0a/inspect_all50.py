# Neon gate-0A work, not a proof; native review pending
"""Detailed structural inspection of all 114 g=0 orbits for Gate 0A."""

import json
import itertools
import collections
import networkx as nx

with open("/workspace/research/STRC6/k4d9/exp05/orbits141.json") as f:
    orbits = json.load(f)

g0 = [o for o in orbits if o["g"] == 0]

# Let's check for each orbit:
# - U-paths of length k (k vertices, using G[U]-edges and/or W-connectors with bounds r(x,y))
# Wait: recall ext7 ONLY checked cycles of length 8 made of U-vertices and W-connectors between consecutive U-vertices!
# What DIDN'T ext7 check?
# 1. Generalized Class 1 (alpha/beta):
#    Suppose U has two vertices x, y (or sets) with a U-path P of length L (L vertices, maybe using connectors!) from x to y,
#    AND two vertices s, t in U with a U-path Q of length M from s to t (disjoint from P!),
#    such that L + M = 6 (so s - w1 - x - P - y - w2 - t - Q - s has L + M + 2 = 8 vertices!).
#    Wait: if s !~ x and t !~ y and N_W(s) cap N_W(x) != empty and N_W(t) cap N_W(y) != empty:
#    Either there exist DISTINCT w1 in CN(s,x), w2 in CN(t,y) -> C8!
#    OR CN(s,x) = CN(t,y) = {z} (a SINGLETON)!
#    AND once CN(s,x) = {z} is a singleton, for any w in X_s - {z} and any a in X_x - {z},
#    strong cliqueness of sw and xa (since s !~ x, s !~ a, w !~ x) FORCES THE W-W EDGE w ~ a!!
#    HOLD ON! Even WITHOUT needing a second pair (t, y), ANY pair (s, x) with s !~ x where |CN(s, x)| <= 1
#    means either ALL of X_s - CN(s,x) is complete to ALL of X_x - CN(s,x)!!
#    Wait: what if |CN(s, x)| = 0? Then X_s is COMPLETE to X_x (so if |X_s|>=3 and |X_x|>=3, SL already gives C8;
#    what if |X_s| = 2 and |X_x| >= 3? Still K_{2,3} between X_s and X_x!).
#    What if |CN(s, x)| = 1 = {z}? Then X_s - {z} (size >= m_s - 1) is COMPLETE to X_x - {z} (size >= m_x - 1)!
#    Wait: by SL, if |X_s - N(x)| >= 3 and |X_x - N(s)| >= 3, we ALREADY get C8!
#    Wait: |X_s - N(x)| >= m_s - |CN(s, x)|!
#    SO IF |CN(s, x)| <= k, then by SL we ALREADY know min(m_s, m_x) - 2 <= |CN(s, x)|!
#    So |CN(s, x)| = 1 is ONLY possible when min(m_s, m_x) <= 3!!
#    (If m_s = 3, then X_s - {z} has size >= 2, and X_x - N(s) has size >= m_x - 1! Wait: a in X_x - N(s), NOT just X_x - {z}!)
#    Wait: carefully! If CN(s, x) = {z}, then N_W(s) cap N_W(x) = {z}, so for ANY a in X_x - {z}, a is NOT in N(s)!
#    And for ANY w in X_s - {z}, w is NOT in N(x)!
#    So EVERY w in X_s - {z} IS ADJACENT TO EVERY a in X_x - {z}!!

# Let's inspect all 114 g=0 orbits to see their m distributions!
for idx, o in enumerate(g0):
    m = o["m"]
    cap = o["cap"]
    GU = o["GU_edges"]
    high = [i for i in range(7) if m[i] >= 5]
    low = [i for i in range(7) if m[i] <= 3]
    at_cap = [i for i in range(7) if m[i] == cap[i]]
    if idx < 40 or o["F_id"] in (314, 790, 1140, 1184, 1206, 1208, 1229, 1235, 1237, 1238, 1240, 1242):
        print(f"#{idx:3d} F={o['F_id']:4d} eGU={o['eGU']:2d} m={m} cap={cap} slack={[cap[i]-m[i] for i in range(7)]}")
