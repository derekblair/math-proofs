#!/usr/bin/env python3
"""Generate the Lean case tree for the W2-a choice lemma `pick4` (PROOF_K4D12.md §4):
three predicates P1 P2 P3 on Fin 4, each a vertex cover of K4 (misses <= 1 index), admit
distinct a b c d with P1 a, P2 c, P2 d, P3 d.  Native, Neon review pending."""
import itertools, sys
atoms = [(k, i) for k in (1, 2, 3) for i in range(4)]
def nm(k, i): return f"p{k}_{i}"
def rec(known):
    for k in (1, 2, 3):
        f = [i for i in range(4) if known.get((k, i)) is False]
        if len(f) >= 2: return ("viol", k, f[0], f[1])
    for a, b, c, d in itertools.permutations(range(4)):
        if known.get((1, a)) and known.get((2, c)) and known.get((2, d)) and known.get((3, d)):
            return ("ok", a, b, c, d)
    unk = [x for x in atoms if x not in known]
    # prefer predicate 2 and 3 atoms first
    x = sorted(unk, key=lambda t: ({2: 0, 3: 1, 1: 2}[t[0]], t[1]))[0]
    k1 = dict(known); k1[x] = True; k2 = dict(known); k2[x] = False
    return ("split", x, rec(k1), rec(k2))
def leaves(t): return 1 if t[0] != "split" else leaves(t[2]) + leaves(t[3])
def emit(t, ind):
    sp = "  " * ind
    if t[0] == "split":
        k, i = t[1]
        return (f"{sp}by_cases {nm(k, i)} : P{k} {i}\n{sp}· " + emit(t[2], ind + 1).lstrip()
                + f"{sp}· " + emit(t[3], ind + 1).lstrip())
    if t[0] == "viol":
        _, k, i, j = t
        return f"{sp}exact ((c{k} {i} {j} (by decide)).elim (fun h => absurd h {nm(k, i)}) (fun h => absurd h {nm(k, j)}))\n"
    _, a, b, c, d = t
    return f"{sp}exact ⟨{a}, {b}, {c}, {d}, by decide, {nm(1, a)}, {nm(2, c)}, {nm(2, d)}, {nm(3, d)}⟩\n"
if __name__ == "__main__":
    t = rec({}); print("leaves", leaves(t), file=sys.stderr)
    open(sys.argv[1], "w").write(emit(t, 1))
