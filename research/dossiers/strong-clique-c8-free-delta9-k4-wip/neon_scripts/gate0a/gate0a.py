# Neon gate-0A work, not a proof; native review pending
"""Gate 0A solver & zero-search Lean-mirror certificate verifier for cell (7,0) at Delta=9 (and Delta=10 calibration).

Every closing rule is strictly C_in-free (uses only G-adjacency in U, |N_W(u)| <= cap[u] = D - deg_{G[U]}(u),
strong-cliqueness of C, and lower bounds |X_u| >= m[u]) and monotone in n.
Each certificate is a single-leaf explicit witness verifiable without search.
"""

import json
import itertools
import collections
import os

ORBITS141_PATH = "/workspace/research/STRC6/k4d9/exp05/orbits141.json"
BAD13_PATH = "/workspace/research/STRC6/k4d10/search/bad13.json"
RESULTS_PATH = "/tmp/k4d9_0a/results.json"


def build_adj(gu_edges):
    adj = [[False] * 7 for _ in range(7)]
    for a, b in gu_edges:
        adj[a][b] = adj[b][a] = True
    return adj


def sl_and_tp_bounds(m, cap, adj):
    """Compute SL lower bounds c[x][y] and triple-pigeonhole lower bounds r[x][y] with explicit source."""
    c = [[0] * 7 for _ in range(7)]
    for x in range(7):
        for y in range(7):
            if x != y and not adj[x][y]:
                c[x][y] = max(0, min(m[x], m[y]) - 2)
    r = [[0] * 7 for _ in range(7)]
    src = [[None] * 7 for _ in range(7)]
    for x in range(7):
        for y in range(7):
            if x == y:
                continue
            best = 0
            best_src = None
            if not adj[x][y] and c[x][y] > 0:
                best = c[x][y]
                best_src = {"kind": "SL"}
            for p in range(7):
                if p in (x, y):
                    continue
                if not adj[p][x] and not adj[p][y]:
                    val = c[p][x] + c[p][y] - cap[p]
                    if val > best:
                        best = val
                        best_src = {"kind": "TP", "pivot": p}
            r[x][y] = best
            src[x][y] = best_src
    return c, r, src


def find_best_uw_path(x, y, L, forb_u_mask, adj, r, src):
    """Find a simple L-vertex (U union W)-path from x to y avoiding forb_u_mask maximizing Hall slack.
    Prefer fewer connectors when slack suffices (cleaner witnesses for Lean)."""
    best_key = None  # (slack_capped, -n_conn, path)
    best_res = None

    def dfs(cur, u_mask, tot_v, steps, c_bounds):
        nonlocal best_key, best_res
        if cur == y:
            if tot_v == L:
                n_conn = len(c_bounds)
                if n_conn == 0:
                    s = 99
                else:
                    sb = sorted(c_bounds)
                    s = min(sb[i] - (i + 1) for i in range(n_conn))
                if s < 0:
                    return
                # Prefer fewest connectors among paths with slack >= 3; otherwise maximize slack
                key = (1 if s >= 3 else 0, -n_conn if s >= 3 else s, s)
                if best_key is None or key > best_key:
                    best_key = key
                    best_res = (s, list(steps))
            return
        if tot_v >= L:
            return
        for nxt in range(7):
            if (u_mask >> nxt) & 1:
                continue
            if (forb_u_mask >> nxt) & 1:
                continue
            if adj[cur][nxt] and tot_v + 1 <= L:
                dfs(nxt, u_mask | (1 << nxt), tot_v + 1,
                    steps + [{"type": "e", "u": cur, "v": nxt}], c_bounds)
            if r[cur][nxt] > 0 and tot_v + 2 <= L:
                dfs(nxt, u_mask | (1 << nxt), tot_v + 2,
                    steps + [{"type": "c", "u": cur, "v": nxt, "bound": r[cur][nxt], "src": src[cur][nxt]}],
                    c_bounds + [r[cur][nxt]])

    dfs(x, 1 << x, 1, [], [])
    if best_res is None:
        return -1, None
    return best_res


# ---------------------------------------------------------------------------
# Five C_in-free, n-monotone single-leaf closing rules
# ---------------------------------------------------------------------------

def search_K13P(m, cap, adj, c, r, src):
    """Rule K13P: star u0~{x,y,z}, v non-adj {x,y,z}, c(v,t)>=3, sum c(v,t) > cap[v]."""
    for v in range(7):
        for u0 in range(7):
            if u0 == v:
                continue
            nbrs = [t for t in range(7) if t != v and adj[u0][t] and not adj[v][t]]
            for x, y, z in itertools.combinations(nbrs, 3):
                Rx, Ry, Rz = c[v][x], c[v][y], c[v][z]
                if min(Rx, Ry, Rz) >= 3 and Rx + Ry + Rz > cap[v]:
                    return {
                        "rule": "K13P", "leaves": 1,
                        "v": v, "u0": u0, "leaves_u": [x, y, z],
                        "R": [Rx, Ry, Rz], "cap_v": cap[v],
                    }
    return None


def search_P3W(m, cap, adj, c, r, src):
    """Rule P3W: v non-adj {x,y,z}, sorted R = (r0<=r1<=r2) with r0>=3, r1>=4, sum>=cap[v]+3, r0+r2>cap[v]."""
    for v in range(7):
        cand = [t for t in range(7) if t != v and not adj[v][t]]
        for x, y, z in itertools.combinations(cand, 3):
            triple = sorted([x, y, z], key=lambda t: c[v][t])
            Rs = [c[v][t] for t in triple]
            if Rs[0] >= 3 and Rs[1] >= 4 and sum(Rs) >= cap[v] + 3 and Rs[0] + Rs[2] > cap[v]:
                return {
                    "rule": "P3W", "leaves": 1,
                    "v": v, "triple": triple, "R": Rs, "cap_v": cap[v],
                }
    return None


def search_P5_Pair(m, cap, adj, c, r, src):
    """Rule P5_Pair: v non-adj x,y; m[v],m[x],m[y]>=3; P5(x,y) avoiding v with slack>=3."""
    best = None
    for v in range(7):
        if m[v] < 3:
            continue
        cand = [t for t in range(7) if t != v and not adj[v][t] and m[t] >= 3]
        for x, y in itertools.combinations(cand, 2):
            s5, path5 = find_best_uw_path(x, y, 5, 1 << v, adj, r, src)
            if s5 >= 3:
                n_conn = sum(1 for st in path5 if st["type"] == "c")
                cert = {
                    "rule": "P5_Pair", "leaves": 1,
                    "v": v, "x": x, "y": y, "slack5": s5, "P5": path5,
                }
                if best is None or n_conn < best[0]:
                    best = (n_conn, cert)
                    if n_conn == 0:
                        return cert
    return best[1] if best else None


def search_P5P4_Pair(m, cap, adj, c, r, src):
    """Rule P5P4_Pair: v non-adj x,y; m[v]>=2, m[x]>=2, m[y]>=3; P5(x,y) and P4(x,y) avoiding v with slack>=3."""
    best = None
    for v in range(7):
        if m[v] < 2:
            continue
        cand = [t for t in range(7) if t != v and not adj[v][t] and m[t] >= 2]
        for x, y in itertools.combinations(cand, 2):
            if max(m[x], m[y]) < 3:
                continue
            # Order so m[y] >= 3 (and m[x] >= 2)
            xx, yy = (x, y) if m[y] >= 3 else (y, x)
            s5, path5 = find_best_uw_path(xx, yy, 5, 1 << v, adj, r, src)
            if s5 < 3:
                continue
            s4, path4 = find_best_uw_path(xx, yy, 4, 1 << v, adj, r, src)
            if s4 >= 3:
                n_conn = sum(1 for st in path5 if st["type"] == "c") + sum(1 for st in path4 if st["type"] == "c")
                cert = {
                    "rule": "P5P4_Pair", "leaves": 1,
                    "v": v, "x": xx, "y": yy,
                    "slack5": s5, "P5": path5,
                    "slack4": s4, "P4": path4,
                }
                if best is None or n_conn < best[0]:
                    best = (n_conn, cert)
                    if n_conn == 0:
                        return cert
    return best[1] if best else None


def search_P4_Edge(m, cap, adj, c, r, src):
    """Rule P4_Edge: disjoint edges v1~v2, a1~a2; v1!~a1, v2!~a2; min(m)>=3, max(m)>=4; P4(a1,a2) avoiding {v1,v2} slack>=2."""
    gu_edges = [(i, j) for i in range(7) for j in range(i + 1, 7) if adj[i][j]]
    best = None
    for v1, v2 in gu_edges:
        if m[v1] < 3 or m[v2] < 3:
            continue
        for x, y in gu_edges:
            if x in (v1, v2) or y in (v1, v2):
                continue
            if m[x] < 3 or m[y] < 3:
                continue
            if max(m[v1], m[v2], m[x], m[y]) < 4:
                continue
            for a1, a2 in ((x, y), (y, x)):
                if not adj[v1][a1] and not adj[v2][a2]:
                    s4, path4 = find_best_uw_path(a1, a2, 4, (1 << v1) | (1 << v2), adj, r, src)
                    if s4 >= 2:
                        n_conn = sum(1 for st in path4 if st["type"] == "c")
                        cert = {
                            "rule": "P4_Edge", "leaves": 1,
                            "v1": v1, "v2": v2, "a1": a1, "a2": a2,
                            "slack4": s4, "P4": path4,
                        }
                        if best is None or n_conn < best[0]:
                            best = (n_conn, cert)
                            if n_conn == 0:
                                return cert
    return best[1] if best else None


RULE_SEARCHERS = [
    ("K13P", search_K13P),
    ("P3W", search_P3W),
    ("P5_Pair", search_P5_Pair),
    ("P5P4_Pair", search_P5P4_Pair),
    ("P4_Edge", search_P4_Edge),
]


def solve_orbit(gu_edges, m, cap):
    adj = build_adj(gu_edges)
    c, r, src = sl_and_tp_bounds(m, cap, adj)
    for _, fn in RULE_SEARCHERS:
        cert = fn(m, cap, adj, c, r, src)
        if cert is not None:
            return cert
    return None


# ---------------------------------------------------------------------------
# Zero-search Lean-mirror certificate verifier (pure checking, no search)
# ---------------------------------------------------------------------------

def _verify_uw_path(x, y, L, forb_u, steps, need_slack, m, cap, adj):
    if not isinstance(steps, list) or len(steps) == 0:
        return False
    cur = x
    visited = {x}
    if x in forb_u or y in forb_u or x == y:
        return False
    tot_v = 1
    c_bounds = []
    for st in steps:
        if st["u"] != cur:
            return False
        nxt = st["v"]
        if not (0 <= nxt < 7) or nxt in visited or nxt in forb_u:
            return False
        if st["type"] == "e":
            if not adj[cur][nxt]:
                return False
            tot_v += 1
        elif st["type"] == "c":
            sinfo = st["src"]
            if sinfo["kind"] == "SL":
                if adj[cur][nxt]:
                    return False
                bnd = max(0, min(m[cur], m[nxt]) - 2)
            elif sinfo["kind"] == "TP":
                p = sinfo["pivot"]
                if not (0 <= p < 7) or p in (cur, nxt):
                    return False
                if adj[p][cur] or adj[p][nxt]:
                    return False
                c1 = max(0, min(m[p], m[cur]) - 2)
                c2 = max(0, min(m[p], m[nxt]) - 2)
                bnd = c1 + c2 - cap[p]
            else:
                return False
            if bnd <= 0 or st["bound"] > bnd:
                return False
            c_bounds.append(bnd)
            tot_v += 2
        else:
            return False
        visited.add(nxt)
        cur = nxt
    if cur != y or tot_v != L:
        return False
    c_bounds.sort()
    for i, b in enumerate(c_bounds):
        if b < need_slack + (i + 1):
            return False
    return True


def verify_cert(gu_edges, m, cap, cert, D=None):
    """Pure zero-search kernel-mirror verifier of a Gate 0A witness certificate."""
    if cert is None or "rule" not in cert:
        return False
    adj = build_adj(gu_edges)
    # Check cap consistency if D is supplied
    if D is not None:
        for i in range(7):
            deg_i = sum(1 for j in range(7) if adj[i][j])
            if cap[i] != D - deg_i:
                return False
    rule = cert["rule"]

    def sl_c(u, v):
        if u == v or adj[u][v]:
            return 0
        return max(0, min(m[u], m[v]) - 2)

    if rule == "K13P":
        v, u0 = cert["v"], cert["u0"]
        x, y, z = cert["leaves_u"]
        verts = [v, u0, x, y, z]
        if len(set(verts)) != 5 or any(not (0 <= t < 7) for t in verts):
            return False
        if not (adj[u0][x] and adj[u0][y] and adj[u0][z]):
            return False
        if adj[v][x] or adj[v][y] or adj[v][z]:
            return False
        Rx, Ry, Rz = sl_c(v, x), sl_c(v, y), sl_c(v, z)
        return min(Rx, Ry, Rz) >= 3 and Rx + Ry + Rz > cap[v]

    elif rule == "P3W":
        v = cert["v"]
        x, y, z = cert["triple"]
        verts = [v, x, y, z]
        if len(set(verts)) != 4 or any(not (0 <= t < 7) for t in verts):
            return False
        if adj[v][x] or adj[v][y] or adj[v][z]:
            return False
        Rs = sorted([sl_c(v, x), sl_c(v, y), sl_c(v, z)])
        return Rs[0] >= 3 and Rs[1] >= 4 and sum(Rs) >= cap[v] + 3 and Rs[0] + Rs[2] > cap[v]

    elif rule == "P5_Pair":
        v, x, y = cert["v"], cert["x"], cert["y"]
        if len({v, x, y}) != 3 or any(not (0 <= t < 7) for t in (v, x, y)):
            return False
        if adj[v][x] or adj[v][y]:
            return False
        if m[v] < 3 or m[x] < 3 or m[y] < 3:
            return False
        return _verify_uw_path(x, y, 5, {v}, cert["P5"], 3, m, cap, adj)

    elif rule == "P5P4_Pair":
        v, x, y = cert["v"], cert["x"], cert["y"]
        if len({v, x, y}) != 3 or any(not (0 <= t < 7) for t in (v, x, y)):
            return False
        if adj[v][x] or adj[v][y]:
            return False
        if m[v] < 2 or min(m[x], m[y]) < 2 or max(m[x], m[y]) < 3:
            return False
        return (
            _verify_uw_path(x, y, 5, {v}, cert["P5"], 3, m, cap, adj)
            and _verify_uw_path(x, y, 4, {v}, cert["P4"], 3, m, cap, adj)
        )

    elif rule == "P4_Edge":
        v1, v2, a1, a2 = cert["v1"], cert["v2"], cert["a1"], cert["a2"]
        if len({v1, v2, a1, a2}) != 4 or any(not (0 <= t < 7) for t in (v1, v2, a1, a2)):
            return False
        if not (adj[v1][v2] and adj[a1][a2]):
            return False
        if adj[v1][a1] or adj[v2][a2]:
            return False
        if min(m[v1], m[v2], m[a1], m[a2]) < 3 or max(m[v1], m[v2], m[a1], m[a2]) < 4:
            return False
        return _verify_uw_path(a1, a2, 4, {v1, v2}, cert["P4"], 2, m, cap, adj)

    return False


def main():
    with open(ORBITS141_PATH) as f:
        orbits = json.load(f)

    orbit_results = []
    rule_counts = collections.Counter()
    by_g = collections.defaultdict(lambda: {"total": 0, "closed": 0, "open": 0, "leaves": 0, "rules": collections.Counter()})
    total_leaves = 0
    closed_cnt = 0
    verified_cnt = 0

    for idx, o in enumerate(orbits):
        cert = solve_orbit(o["GU_edges"], o["m"], o["cap"])
        g = o["g"]
        by_g[g]["total"] += 1
        if cert is not None:
            ok = verify_cert(o["GU_edges"], o["m"], o["cap"], cert, D=9)
            assert ok, f"Certificate failed self-verification on orbit #{idx}!"
            verified_cnt += 1
            closed_cnt += 1
            leaves = cert["leaves"]
            total_leaves += leaves
            rule_counts[cert["rule"]] += 1
            by_g[g]["closed"] += 1
            by_g[g]["leaves"] += leaves
            by_g[g]["rules"][cert["rule"]] += 1
            status = "CLOSED"
        else:
            leaves = 0
            by_g[g]["open"] += 1
            status = "OPEN"
        orbit_results.append({
            "idx": idx,
            "g": g,
            "F_id": o["F_id"],
            "eGU": o["eGU"],
            "cap": o["cap"],
            "m": o["m"],
            "status": status,
            "leaves": leaves,
            "cert": cert,
        })

    # Delta = 10 calibration
    with open(BAD13_PATH) as f:
        bad13 = json.load(f)
    K7 = set(itertools.combinations(range(7), 2))
    d10_results = []
    d10_closed = 0
    d10_leaves = 0
    for i, (F, m) in enumerate(bad13):
        Fs = {tuple(sorted(e)) for e in F}
        gu = sorted([list(e) for e in (K7 - Fs)])
        deg = [sum(1 for e in gu if x in e) for x in range(7)]
        cap = [10 - d for d in deg]
        cert = solve_orbit(gu, m, cap)
        if cert is not None:
            ok = verify_cert(gu, m, cap, cert, D=10)
            assert ok, f"Delta=10 cert failed verification on vec #{i}!"
            d10_closed += 1
            d10_leaves += cert["leaves"]
            status = "CLOSED"
        else:
            status = "OPEN"
        d10_results.append({
            "vec_idx": i,
            "GU_edges": gu,
            "cap": cap,
            "m": m,
            "status": status,
            "leaves": cert["leaves"] if cert else 0,
            "cert": cert,
        })

    # Quick tamper test: verify that corrupting certificates is rejected
    tamper_tests = 0
    tamper_rejected = 0
    for r in orbit_results:
        cert = r["cert"]
        if cert is None:
            continue
        # Tamper 1: drop m by 1 on a key vertex (or raise cap[v] by 10)
        m_bad = [max(0, x - 3) for x in r["m"]]
        tamper_tests += 1
        if not verify_cert(r["GU_edges"] if "GU_edges" in r else orbits[r["idx"]]["GU_edges"], m_bad, r["cap"], cert):
            tamper_rejected += 1
        # Tamper 2: corrupt cap to 99
        cap_bad = [99] * 7
        if cert["rule"] in ("K13P", "P3W"):
            tamper_tests += 1
            if not verify_cert(orbits[r["idx"]]["GU_edges"], r["m"], cap_bad, cert):
                tamper_rejected += 1

    # Write results.json with required label on line 1 while staying 100% valid JSON
    payload = {
        "_label": "Neon gate-0A work, not a proof; native review pending",
        "delta9": {
            "total": len(orbits),
            "closed": closed_cnt,
            "open": len(orbits) - closed_cnt,
            "verified": verified_cnt,
            "total_leaves": total_leaves,
            "g0_leaves": by_g[0]["leaves"],
            "rule_counts": dict(rule_counts),
            "by_g": {
                str(g): {
                    "total": d["total"],
                    "closed": d["closed"],
                    "open": d["open"],
                    "leaves": d["leaves"],
                    "rules": dict(d["rules"]),
                }
                for g, d in sorted(by_g.items())
            },
            "orbits": orbit_results,
        },
        "delta10_calibration": {
            "total": len(bad13),
            "closed": d10_closed,
            "open": len(bad13) - d10_closed,
            "total_leaves": d10_leaves,
            "vectors": d10_results,
        },
        "tamper_check": {
            "tested": tamper_tests,
            "rejected": tamper_rejected,
        },
    }
    # Format so line 1 explicitly contains the label
    raw_json = json.dumps(payload, indent=2)
    lines = raw_json.splitlines()
    # Combine opening brace + _label onto line 1
    assert lines[0] == "{" and '"_label"' in lines[1]
    out_text = "{" + lines[1].strip() + "\n" + "\n".join(lines[2:]) + "\n"
    with open(RESULTS_PATH, "w") as f:
        f.write(out_text)
    # Verify results.json parses back cleanly
    with open(RESULTS_PATH) as f:
        _ = json.load(f)

    print(f"Delta=9: CLOSED {closed_cnt}/{len(orbits)} (verified {verified_cnt}/{closed_cnt}), total leaves = {total_leaves} (g=0 leaves = {by_g[0]['leaves']})")
    print("  Rule breakdown (all 141):", dict(rule_counts))
    for g in sorted(by_g):
        d = by_g[g]
        print(f"  g={g}: {d['closed']}/{d['total']} closed, {d['leaves']} leaves, rules={dict(d['rules'])}")
    print(f"Delta=10 calibration: CLOSED {d10_closed}/{len(bad13)}, total leaves = {d10_leaves}")
    print(f"Tamper check: {tamper_rejected}/{tamper_tests} corrupted certificates rejected")
    print(f"Wrote {RESULTS_PATH}")


if __name__ == "__main__":
    main()
