# Every finite regular k-median graph is a hypercube

M. Yan, Y.-T. Xie, Z. Huang, S.-J. Xu, *Modularity and hypercube characterizations for k-median graphs*,
[arXiv:2612.06800](https://arxiv.org/abs/2612.06800) (Dec 2026), Section 5:

> **Problem 5.1.** Is every finite r-regular k-median graph isomorphic to Q_r?

The paper proves this under the extra hypothesis that G is K_{2,3}-free (its Theorem 1.3), extending Mulder's theorem
that finite regular median graphs are hypercubes.

**Answer: yes, for every k ≥ 1.** A single medico vertex is enough:

> **Theorem.** Let G be a finite connected r-regular graph with a vertex μ such that
> |I(μ,u) ∩ I(μ,v) ∩ I(u,v)| = 1 for all distinct u, v ≠ μ (a medico vertex, as in Definition 3.1 of
> Hellmuth–Thekkumpadan Puthiyaveedu, arXiv:2304.06453). Then G ≅ Q_r.

A k-median graph is connected and has at least one medico vertex. The Yan et al. definition (|I(μ,u,v)| = 1 for
*all* u, v) implies this one, since the cases u = v and u = μ or v = μ are trivial.

The proof is in [PROOF.md](PROOF.md).

## Lean

[`KMed.lean`](KMed.lean) is a single self-contained file (`import Mathlib`) that proves the full theorem. It has
no `sorry`, `axiom`, `native_decide` or `decide`-on-large-data.

```lean
theorem KMed.main (H : Hyp G μ r) : Nonempty (G ≃g cube (Fin r))
```

Here `Hyp G μ r` bundles `G.Connected`, `Medico G μ` and `G.IsRegularOfDegree r` on a `Fintype` vertex type.
`Medico` is stated with Mathlib's `SimpleGraph.dist`, exactly as above. `cube α` is the graph on `Finset α` in which
`s ~ t` iff `|s ∆ t| = 1` (Mathlib has no hypercube graph).

`#print axioms KMed.main` (see [AXIOMS.txt](AXIOMS.txt)) gives:

```
'KMed.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The file was checked with zero errors and zero warnings under two toolchains:

* Lean v4.35.0 with the Mathlib revision pinned in this repository's `lean/lake-manifest.json` (`56a0058`), using
  `lean KMed.lean` with `LEAN_PATH` set to the built packages;
* Lean v4.33.1 with Mathlib `0df444a` (via `lake env lean`).

It is not yet wired into `lean/lakefile.lean`.

## Checks

* Exhaustive searches found no counterexample: nauty `geng` for cubic bipartite graphs with n ≤ 24 and 4-regular
  graphs with n ≤ 20, all connected regular graphs at small n tested with the medico checker, and a SAT model of the
  layered structure. These were consistency checks only; the Lean proof is the certificate.
* An independent referee read of the informal proof found it sound.

## Prior work (checked 2026-12-07)

None found. Searched: arXiv (title/abstract; no citing papers yet), Semantic Scholar citations of 2612.06800 (none),
web search, GitHub code/issue/repo search (including google-deepmind/formal-conjectures, s66lem/conjectures,
shubhamphal, Matthew-Eucaristo, 0thernes, FlareZ123), isitsolved, ProofAtlas, X (only arXiv-bot announcements of
the paper) and this repository's PRs.

The closest item is s66lem/conjectures `hellmuth-k-median-convex`, which settles a *different* Hellmuth–Thekkumpadan
Puthiyaveedu question (Problem 3, convex subgraphs).
