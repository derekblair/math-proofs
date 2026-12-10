#!/usr/bin/env python3
"""Generate the Lean case tree for Lemma 4.1 (Star5) of PROOF_K4D12.md on index set Fin 5.
Bits: G.Adj (u a) (u b) for a < b (true = G-edge, weight 1; false = F-edge, weight 2).
Leaves: (few) >= 7 known G-edges => <= 3 F-edges, contradicting 4 <= |E(F)|;
(cyc4) a 4-cycle of known F-edges (weight 8); (cyc5) a 5-cycle with 3 known F-edges and
2 known G-edges (weight 8); (star) all bits known and F = K_{1,4}.  Native, Neon review pending."""
import itertools, sys
V = range(5)
P = list(itertools.combinations(V, 2)); PI = {p: i for i, p in enumerate(P)}
def key(a, b): return PI[(min(a, b), max(a, b))]
def hn(a, b): a, b = min(a, b), max(a, b); return f"h{a}{b}"
cands = []
for s in itertools.permutations(V, 4):
    if s[0] == min(s) and s[1] < s[3]:
        cands.append(("c4", s, [(key(s[i], s[(i+1) % 4]), False) for i in range(4)]))
for s in itertools.permutations(V, 5):
    if s[0] == 0 and s[1] < s[4]:
        es = [key(s[i], s[(i+1) % 5]) for i in range(5)]
        for fs in itertools.combinations(range(5), 3):
            cands.append(("c5", s, [(es[i], i not in fs) for i in range(5)]))
def rec(known):
    t = [i for i, v in known.items() if v is True]
    if len(t) >= 7: return ("few", sorted(t)[:7])
    live = []
    for kind, s, req in cands:
        if any(i in known and known[i] != v for i, v in req): continue
        unk = [i for i, v in req if i not in known]
        if not unk: return (kind, s)
        live.append(unk)
    if len(known) == 10:
        f = [P[i] for i in range(10) if not known[i]]
        zs = [z for z in V if all(z in e for e in f)]
        assert len(f) == 4 and len(zs) == 1, f
        return ("star", zs[0])
    cnt = {}
    if live:
        mn = min(len(u) for u in live)
        for u in live:
            for b in u: cnt[b] = cnt.get(b, 0) + (100 if len(u) == mn else 1)
    else:
        for i in range(10):
            if i not in known: cnt[i] = 1
    i = max(cnt, key=lambda b: (cnt[b], -b))
    k1 = dict(known); k1[i] = True
    k2 = dict(known); k2[i] = False
    return ("split", i, rec(k1), rec(k2))
def leaves(t): return 1 if t[0] != "split" else leaves(t[2]) + leaves(t[3])
def adjT(a, b): return hn(a, b) if a < b else f"{hn(a, b)}.symm"
def nadjT(a, b): return hn(a, b) if a < b else f"(fun h => {hn(a, b)} h.symm)"
def emit(t, ind, known):
    sp = "  " * ind
    if t[0] == "split":
        i = t[1]; a, b = P[i]
        k1 = dict(known); k1[i] = True; k2 = dict(known); k2[i] = False
        return (f"{sp}by_cases h{a}{b} : G.Adj (u {a}) (u {b})\n"
                f"{sp}· " + emit(t[2], ind + 1, k1).lstrip() +
                f"{sp}· " + emit(t[3], ind + 1, k2).lstrip())
    if t[0] == "few":
        args = " ".join(f"{P[i][0]} {P[i][1]}" for i in t[1])
        hs = " ".join(hn(*P[i]) for i in t[1])
        return f"{sp}exact absurd hE (few5 G u {args} (by decide) {hs})\n"
    if t[0] in ("c4", "c5"):
        s = t[1]; L = len(s)
        rws = []
        for j in range(L):
            a, b = s[j], s[(j+1) % L]
            if known[key(a, b)]: rws.append(f"ew1 G u {adjT(a, b)}")
            else: rws.append(f"ew2 G u {nadjT(a, b)}")
        lst = ", ".join(str(x) for x in s)
        return (f"{sp}exact Or.inl ⟨{L}, ⟨by decide, ![{lst}], by decide⟩, by\n"
                f"{sp}  rw [cyc{L}, {', '.join(rws)}]⟩\n")
    if t[0] == "star":
        return (f"{sp}exact Or.inr ⟨{t[1]}, star_iff G u {t[1]} (by\n"
                f"{sp}  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)⟩\n")
    raise ValueError(t)
if __name__ == "__main__":
    t = rec({})
    print("leaves", leaves(t), file=sys.stderr)
    body = emit(t, 1, {})
    open(sys.argv[1], "w").write(body)
