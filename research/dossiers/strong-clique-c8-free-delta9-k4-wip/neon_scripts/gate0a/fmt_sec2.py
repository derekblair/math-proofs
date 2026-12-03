# Neon gate-0A work, not a proof; native review pending
"""Format per-orbit table from results.json for GATE0A.md Section (2)."""
import json

with open("/tmp/k4d9_0a/results.json") as f:
    d = json.load(f)


def fmt_path(steps):
    s = str(steps[0]["u"])
    for st in steps:
        v = st["v"]
        if st["type"] == "e":
            s += f"-{v}"
        else:
            b = st["bound"]
            s += f"-[c:{b}]-{v}"
    return s


def fmt_cert(c):
    r = c["rule"]
    if r == "K13P":
        return f"v={c['v']}, u0={c['u0']}, L={c['leaves_u']}, R={c['R']} (sum>{c['cap_v']})"
    if r == "P3W":
        return f"v={c['v']}, T={c['triple']}, R={c['R']} (cap={c['cap_v']})"
    if r == "P5_Pair":
        return f"v={c['v']}, ({c['x']},{c['y']}), P5={fmt_path(c['P5'])}"
    if r == "P5P4_Pair":
        return f"v={c['v']}, ({c['x']},{c['y']}), P5={fmt_path(c['P5'])}, P4={fmt_path(c['P4'])}"
    if r == "P4_Edge":
        return f"e1=({c['v1']},{c['v2']}), e2=({c['a1']},{c['a2']}), P4={fmt_path(c['P4'])}"
    return str(c)


rows = []
for r in d["delta9"]["orbits"]:
    c = r["cert"]
    rows.append(
        f"| {r['idx']} | {r['g']} | {r['F_id']} | {r['eGU']} | `{r['m']}` | **{r['status']}** | `{c['rule']}` | {r['leaves']} | `{fmt_cert(c)}` |"
    )

with open("/tmp/k4d9_0a/sec2_table.md", "w") as f:
    f.write("Neon gate-0A work, not a proof; native review pending\n")
    f.write("\n".join(rows) + "\n")

print("Wrote", len(rows), "rows")
