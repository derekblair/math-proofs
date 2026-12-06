# All-orders tournament embeddings for a mixed hub with inward forest

[Strongest theorem](MULTI-OUTWARD.md): let r≥1 be the number of
outgoing singleton leaves at the hub, and b≥2 the total number of
vertices in arbitrary nontrivial inward-attached components. If
n≥2b+1+ceil(3(r−1)/2), every tournament of order 2n−3 contains
the resulting n-vertex oriented tree, with any additional inward
singletons and all designated branch roots preserved. The special
mixed-star cases are stated separately in the proof. This is an
unbounded restricted family, not a general Sumner theorem or a
finite capacity claim. The main proof is analytic and uses only
published general embedding bounds and score/repair arguments;
no finite atlas or programming replay is a premise.

[One outgoing leaf](ONE-OUTWARD.md) records the original two
quadratics and the whole incoming forest merge, from n≥2b+1.
Reproduce the independent arithmetic controls:

    sha256sum -c SOURCE.sha256
    python3 -B one-audit.py | diff - ONE-REPLAY.log
    python3 -B multi-audit.py | diff - MULTI-REPLAY.log

This work is not end-to-end Lean and no literature priority is claimed.
