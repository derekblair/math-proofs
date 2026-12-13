#!/usr/bin/env python3
"""Generate Lean decision-tree proofs for Lemma 7A (P6 at pair (0,1); AH at S={0,1,2,3}) on Fin 7.
Each leaf is (i) >=6 known non-edges -> contradiction with 16 <= |E(J)| (miss6), (ii) an explicit
path whose edges are all known adjacencies, or (iii) an endpoint-degree exception -> contradiction
with the degree hypothesis.  No `decide` over graphs: `decide` is only used on concrete Fin 7 lists.
Native, Neon review pending."""
import itertools, sys, os
V = range(7)
P = list(itertools.combinations(V, 2)); PI = {p: i for i, p in enumerate(P)}
def key(a, b): return PI[(min(a, b), max(a, b))]
def hn(i): a, b = P[i]; return f"h{a}{b}"
def adj(x, y):  # proof term of J.Adj x y from hypotheses
    return f"h{x}{y}" if x < y else f"h{y}{x}.symm"
def p6_cands():
    R = [2, 3, 4, 5, 6]
    return [[0, *q, 1] for q in itertools.permutations(R, 4)]
def ah_cands():
    return [list(s) for s in itertools.permutations(V) if s[0] in (0,1,2,3) and s[6] in (0,1,2,3) and s[0] < s[6]]
def edges_of(s): return [key(s[i], s[i+1]) for i in range(len(s)-1)]
def build(cands, exc):
    C = [(s, edges_of(s)) for s in cands]
    def rec(known):
        f = [i for i, v in known.items() if v is False]
        if len(f) >= 6: return ("miss", sorted(f)[:6])
        e = exc(known)
        if e is not None: return ("exc", e)
        live = []
        for s, c in C:
            if any(known.get(i) is False for i in c): continue
            unk = [i for i in c if i not in known]
            if not unk: return ("path", s)
            live.append(unk)
        assert live, known
        mn = min(len(u) for u in live)
        cnt = {}
        for u in live:
            w = 100 if len(u) == mn else 1
            for b in u: cnt[b] = cnt.get(b, 0) + w
        i = max(cnt, key=lambda b: (cnt[b], -b))
        k1 = dict(known); k1[i] = True
        k2 = dict(known); k2[i] = False
        return ("split", i, rec(k1), rec(k2))
    return rec
def p6_exc(k):
    for v, o in ((0, 1), (1, 0)):
        if all(k.get(key(v, u)) is False for u in V if u not in (v, o)): return (v, o)
    return None
def ah_exc(k):
    for v in (4, 5, 6):
        fl = [u for u in V if u != v and k.get(key(v, u)) is False]
        if len(fl) >= 5:
            u0 = [u for u in V if u != v and u not in fl[:5]][0]
            return (v, u0)
    return None
def leaves(t):
    return 1 if t[0] != "split" else leaves(t[2]) + leaves(t[3])
def emit(t, ind, kind):
    sp = "  " * ind
    if t[0] == "split":
        i = t[1]; a, b = P[i]
        return (f"{sp}by_cases h{a}{b} : J.Adj {a} {b}\n{sp}· {emit(t[2], ind+1, kind).lstrip()}"
                f"{sp}· {emit(t[3], ind+1, kind).lstrip()}")
    if t[0] == "miss":
        ps = [P[i] for i in t[1]]
        args = " ".join(f"{a} {b}" for a, b in ps)
        hs = " ".join(f"h{a}{b}" for a, b in ps)
        return f"{sp}exact absurd hE (miss6 J {args} (by decide) {hs})\n"
    if t[0] == "path":
        s = t[1]
        n = len(s)
        hs = " ".join(adj(s[i], s[i+1]) for i in range(n-1))
        lst = ", ".join(str(x) for x in s)
        if kind == "p6":
            return f"{sp}exact ⟨[{lst}], rfl, by decide, ch6 {hs}, rfl, rfl⟩\n"
        return f"{sp}exact ⟨{s[0]}, {s[-1]}, by decide, by decide, by decide, [{lst}], rfl, by decide, ch7 {hs}, rfl, rfl⟩\n"
    if t[0] == "exc":
        v, o = t[1]
        if kind == "p6":
            # hyp hv : ∃ x, x ≠ o ∧ J.Adj v x ; all J.Adj v u (u ∉ {v,o}) known false
            hyp = "ha" if v == 0 else "hb"
            lines = [f"{sp}exfalso", f"{sp}obtain ⟨x, hxo, hx⟩ := {hyp}", f"{sp}fin_cases x"]
            for u in V:
                if u == v: lines.append(f"{sp}· exact J.irrefl hx")
                elif u == o: lines.append(f"{sp}· exact hxo rfl")
                else:
                    h = f"h{v}{u}" if v < u else f"h{u}{v}"
                    lines.append(f"{sp}· exact {h} " + ("hx" if v < u else "hx.symm"))
            return "\n".join(lines) + "\n"
        else:
            # hδ v : ∃ x y, x ≠ y ∧ J.Adj v x ∧ J.Adj v y ; all J.Adj v u false except u = o
            lines = [f"{sp}exfalso", f"{sp}obtain ⟨x, y, hxy, hx, hy⟩ := hδ {v}",
                     f"{sp}have hxo : x = {o} := by", f"{sp}  fin_cases x"]
            def body(var, hv, ind2):
                out = []
                for u in V:
                    if u == v: out.append(f"{ind2}· exact absurd {hv} J.irrefl")
                    elif u == o: out.append(f"{ind2}· rfl")
                    else:
                        h = f"h{v}{u}" if v < u else f"h{u}{v}"
                        out.append(f"{ind2}· exact absurd " + (hv if v < u else f"{hv}.symm") + f" {h}")
                return out
            lines += body("x", "hx", sp + "  ")
            lines += [f"{sp}have hyo : y = {o} := by", f"{sp}  fin_cases y"]
            lines += body("y", "hy", sp + "  ")
            lines.append(f"{sp}exact hxy (hxo.trans hyo.symm)")
            return "\n".join(lines) + "\n"
    raise ValueError(t)
def collect_path(t, acc):
    if t[0] == "split": collect_path(t[2], acc); collect_path(t[3], acc)
    else: acc.append(t)
HDR = """module

public import K4D12.L7Base

/-!
  GENERATED by `k4d12/tools/gen_l7.py` (native, Neon review pending). Do not edit by hand.
  {doc}
  Case split on the adjacency bits of `J` (by_cases), every leaf closed by an explicit path,
  by `miss6` (six known non-edges contradict `16 ≤ |E(J)|`), or by the degree hypothesis.
-/

namespace K4D12

open SimpleGraph

-- generated parts need not use every hypothesis; silencing this linter keeps lint logs (which
-- embed the absolute source path) out of the .olean, so cold replay is byte-identical.
set_option linter.unusedVariables false

@[expose] public section

"""
HYPS_P6 = "(hE : 16 ≤ J.edgeFinset.card) (ha : ∃ x, x ≠ 1 ∧ J.Adj 0 x) (hb : ∃ x, x ≠ 0 ∧ J.Adj 1 x)"
CONCL_P6 = "∃ P : List (Fin 7), P.length = 6 ∧ P.Nodup ∧ P.IsChain J.Adj ∧ P.head? = some 0 ∧ P.getLast? = some 1"
HYPS_AH = "(hE : 16 ≤ J.edgeFinset.card) (hδ : ∀ v : Fin 7, ∃ x y, x ≠ y ∧ J.Adj v x ∧ J.Adj v y)"
CONCL_AH = "∃ s t : Fin 7, s.val < 4 ∧ t.val < 4 ∧ s ≠ t ∧ ∃ P : List (Fin 7), P.length = 7 ∧ P.Nodup ∧ P.IsChain J.Adj ∧ P.head? = some s ∧ P.getLast? = some t"
HEAD_P6 = HDR.replace("{doc}", "Lemma 7A (P6) on `Fin 7` at the pair `(0, 1)`.") + """/-- **Lemma 7A (P6), normal form.** A graph on `Fin 7` with `≥ 16` edges in which `0` has a
neighbour other than `1` and `1` has a neighbour other than `0` has a `0`–`1` path on exactly
six vertices. -/
theorem p6_fin7 (J : SimpleGraph (Fin 7)) [DecidableRel J.Adj]
    (hE : 16 ≤ J.edgeFinset.card)
    (ha : ∃ x, x ≠ 1 ∧ J.Adj 0 x) (hb : ∃ x, x ≠ 0 ∧ J.Adj 1 x) :
    ∃ P : List (Fin 7), P.length = 6 ∧ P.Nodup ∧ P.IsChain J.Adj ∧
      P.head? = some 0 ∧ P.getLast? = some 1 := by
"""
HEAD_AH = HDR.replace("{doc}", "Lemma 7A (AH) on `Fin 7` at the 4-set `{0, 1, 2, 3}`.") + """/-- **Lemma 7A (AH), normal form.** A graph on `Fin 7` with `≥ 16` edges and minimum degree
`≥ 2` has two distinct vertices of `{0, 1, 2, 3}` joined by a Hamilton path. -/
theorem ah_fin7 (J : SimpleGraph (Fin 7)) [DecidableRel J.Adj]
    (hE : 16 ≤ J.edgeFinset.card)
    (hδ : ∀ v : Fin 7, ∃ x y, x ≠ y ∧ J.Adj v x ∧ J.Adj v y) :
    ∃ s t : Fin 7, s.val < 4 ∧ t.val < 4 ∧ s ≠ t ∧
      ∃ P : List (Fin 7), P.length = 7 ∧ P.Nodup ∧ P.IsChain J.Adj ∧
        P.head? = some s ∧ P.getLast? = some t := by
"""
if __name__ == "__main__":
    which = sys.argv[1]
    if which == "p6":
        t = build(p6_cands(), p6_exc)({})
    else:
        t = build(ah_cands(), ah_exc)({})
    print(which, "leaves", leaves(t), file=sys.stderr)
    maxleaves = int(sys.argv[3]) if len(sys.argv) > 3 else 150  # 150 = value used for the committed parts
    outdir, base = os.path.split(sys.argv[2]); base = base[:-5]
    parts = []
    def carve(t, path):
        # path: list of (pairindex, bool)
        if t[0] == "split" and leaves(t) > maxleaves:
            return ("split", t[1], carve(t[2], path + [(t[1], True)]), carve(t[3], path + [(t[1], False)]))
        parts.append((path, t))
        return ("call", len(parts) - 1, path)
    top = carve(t, [])
    hyps = HYPS_P6 if which == "p6" else HYPS_AH
    concl = CONCL_P6 if which == "p6" else CONCL_AH
    nm = "p6" if which == "p6" else "ah"
    def hdecl(path):
        out = []
        for i, b in path:
            a, c = P[i]
            out.append(f"(h{a}{c} : {'' if b else '¬ '}J.Adj {a} {c})")
        return " ".join(out)
    def harg(path):
        return " ".join(f"h{P[i][0]}{P[i][1]}" for i, b in path)
    # group parts into modules of <= maxleaves*? leaves: one part per module
    mods = []
    for k, (path, sub) in enumerate(parts):
        mname = f"{base}_{k:02d}"
        body = emit(sub, 1, which)
        txt = (HDR.replace("{doc}", f"Part {k} of `{base}` ({leaves(sub)} leaves).").replace(
            "public import K4D12.L7Base", "public import K4D12.L7Base")
            + f"theorem {nm}_part{k:02d} (J : SimpleGraph (Fin 7)) [DecidableRel J.Adj]\n    {hyps}\n"
            + (f"    {hdecl(path)} :\n" if path else "    :\n") + f"    {concl} := by\n" + body
            + "\nend\nend K4D12\n")
        open(os.path.join(outdir, mname + ".lean"), "w").write(txt)
        mods.append(mname)
    def emit_top(t, ind):
        sp = "  " * ind
        if t[0] == "split":
            a, b = P[t[1]]
            return (f"{sp}by_cases h{a}{b} : J.Adj {a} {b}\n{sp}· {emit_top(t[2], ind+1).lstrip()}"
                    f"{sp}· {emit_top(t[3], ind+1).lstrip()}")
        k, path = t[1], t[2]
        return f"{sp}exact {nm}_part{k:02d} J {HARGS} {harg(path)}\n"
    head = (HEAD_P6 if which == "p6" else HEAD_AH)
    imports = "".join(f"public import K4D12.{m}\n" for m in mods)
    head = head.replace("public import K4D12.L7Base\n", imports)
    HARGS = "hE ha hb" if which == "p6" else "hE hδ"
    with open(sys.argv[2], "w") as f:
        f.write(head + emit_top(top, 1) + "\nend\nend K4D12\n")
    print("parts", len(parts), [leaves(p[1]) for p in parts], file=sys.stderr)
