# CH triangle: local common-successor spread in a minimum counterexample

Let D be triangle-free in the directed sense, oriented and loopless, with n
vertices and minimum outdegree δ. Write a(v), b(v) for out-/indegree, M
for arcs, P for induced three-vertex sets carrying exactly one arc, and T
for transitive triangles. For each v let m(v) be the minimum outdegree
inside its induced outneighborhood (used only when δ>0). Define
`R = sum_v sum_{v→u} (|N⁺(u)∩N⁺(v)| - m(v))`.

**Descent constraint.** If δ≥n/3 and D has minimum possible order as a
counterexample, then
```
3R ≥ (3δ−n+1)M + P
     + 2 sum_v (a(v)−δ)b(v)
     + sum_v (b(v)−δ)² + δ(M−nδ).
```
All terms on the right are nonnegative and the first is positive. In
particular such a graph must have an outneighborhood with nonconstant
internal outdegree. No global outregularity is needed for this conclusion.
For d-outregular D, the displayed bound reduces to
`3R ≥ nd(3d−n+1) + P + sum_v (b(v)−d)²`. Replacing its weaker integer
baseline (d−1)/3 by floor((d−1)/3) sharpens it to
`3R ≥ nd(4d−n−3 floor((d−1)/3)) + P + sum_v (b(v)−d)²`.
If d is a multiple of 3, a minimum counterexample cannot have every
outneighborhood's internal outdegree range at most 1: each local minimum
is at most d/3−1, and if all ranges were at most 1 every internal degree
would be at most d/3. Each outneighborhood has a vertex strictly below
d/3, so their total degrees are < nd²/3, against the exact identity below.

**Proof.** Let T_i count unordered triples of vertices with exactly i
underlying edges. An underlying triangle must be transitive, so T=T_3;
P=T_1. The underlying wedge count is sum_v binom(a(v)+b(v),2)=T_2+3T_3.
Edge-triple incidence gives (n−2)M=T_1+2T_2+3T_3. Eliminate T_2 to
obtain the classical three-vertex counting identity
`3T = sum_v(a(v)+b(v))² − nM + P`.
Every transitive triangle has one source, so
`T=R+sum_v a(v)m(v)`. Minimality gives `3m(v)≤a(v)−1`, because
otherwise its smaller induced outneighborhood is a counterexample.
Subtract `3 sum_v a(v)m(v)≤sum_v a(v)(a(v)−1)` from the identity.
The displayed bound follows by expanding
`sum(2ab+b²)−(n−1)M` about δ and using sum b=M.
The argument also proves the contrapositive descent test exactly:
a graph with δ≥n/3 and smaller R than the displayed threshold cannot
be triangle-free unless some outneighborhood is a smaller counterexample.

This is a restriction on minimum-order counterexamples, not an
unconditional theorem for a non-hereditary family of locally regular
graphs. It does not force a (hypothetical) arbitrary counterexample to be
locally regular, improve an unrestricted numerical threshold, or settle
the conjecture. Absolute novelty of the descent application has not been
established; the underlying three-vertex identity is classical Goodman-style
counting. The exact local statistics are inexpensive to compute from a
candidate, but a redundant SAT encoding has not been benchmarked.

## Sources

- [Hladký, Králʼ, Norine, *Counting flags in triangle-free digraphs*](https://arxiv.org/abs/0908.2791),
  published threshold 0.3465 and closing remarks on 0.3388 as personal
  communication.
- [Rémi de Joannis de Verclos, dissertation, pp. 171–172](https://remi-de-verclos.github.io/manuscript.pdf),
  displays six-flag runs and rationalization procedure, explicitly confirms
  its own ≤0.339 bound, reports 0.3388 separately from independent code.
- [Grzesik–Volec](https://arxiv.org/abs/2102.12830) acknowledges the
  0.3388 result; do not present that as an independently replayed proof.
- [Recent exact public computation diary](https://github.com/wustep/maths/blob/main/problems/caccetta-haggkvist-k3/RESEARCH.md)
  tracks SAT/DRAT campaigns into the 150s. This packet makes no new exact
  small-order or contiguous-order claim and does not attest to its receipts.
- [Jørgensen, *Normally Regular Digraphs*](https://arxiv.org/abs/1410.8424)
  defines one structured class excluded for a minimum-order counterexample
  by the exact descent (each arc has fixed common outneighbor count,
  thus every induced outneighborhood is internally outregular).

`python check.py` exhaustively validates the identities for all labelled
oriented digraphs of order at most five after directed triangle filtering.
`lean Local.lean` addresses the algebraic interfaces, not the finite-set
double count or the unrestricted conjecture.
