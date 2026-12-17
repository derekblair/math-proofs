#!/usr/bin/env python3
"""Split the Lemma 4.1 case tree emitted by tools/gen_star5.py (root split on h01) into
src/K4D12/Star5_A.lean (h01 true) and Star5_B.lean (h01 false), each under 1000 MiB (unsplit: 957.6 MiB).
Usage: gen_star5.py BODY && split_star5.py BODY OUTDIR. Native, Neon review pending."""
import sys
body, outdir = sys.argv[1], sys.argv[2]
L = open(body).read().split("\n")
assert L[0] == "  by_cases h01 : G.Adj (u 0) (u 1)" and L[1].startswith("  · ")
j = next(i for i in range(2, len(L)) if L[i].startswith("  · "))
def sub(lines):
    out = []
    for k, x in enumerate(lines):
        if k == 0: out.append("  " + x[4:]); continue
        assert x == "" or x.startswith("    "), x
        out.append(x[2:])
    while out and out[-1] == "": out.pop()
    return "\n".join(out) + "\n"
HDR = """module

public import K4D12.Star5Base

/-! `K4D12.Star5_{X}`: half of the generated Lemma 4.1 case tree (`tools/gen_star5.py`, branch
`h01 = {B}`). Native, Neon review pending. -/

namespace K4D12

open SimpleGraph KGen KGLow

@[expose] public section

theorem star5_{x} {{V : Type*}} (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 5 → V)
    (h01 : {N}G.Adj (u 0) (u 1))
    (hE : 4 ≤ (FG G u).edgeFinset.card) :
    (∃ (L : ℕ) (c : SimpleCycle 5 L), cycWt (edgeWeight G u) c = 8) ∨
      ∃ z : Fin 5, ∀ i j : Fin 5, i ≠ j → (¬ G.Adj (u i) (u j) ↔ (i = z ∨ j = z)) := by
"""
TAIL = "\nend\nend K4D12\n"
for X, B, N, lines in (("A", "True", "", L[1:j]), ("B", "False", "¬ ", L[j:])):
    open(f"{outdir}/Star5_{X}.lean", "w").write(HDR.format(X=X, x=X.lower(), B=B, N=N) + sub(lines) + TAIL)
