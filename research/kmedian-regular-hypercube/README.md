# Every finite regular k-median graph is a hypercube

M. Yan, Y.-T. Xie, Z. Huang, S.-J. Xu, *Modularity and hypercube characterizations for k-median graphs*,
[arXiv:2612.06800](https://arxiv.org/abs/2612.06800) (v1 submitted 4 Dec 2026), Section 5:

> **Problem 5.1.** Is every finite r-regular k-median graph isomorphic to Q_r?

**Attribution.** Problem 5.1 was posed by Yan, Xie, Huang and Xu (arXiv:2612.06800, 4 Dec 2026). The notions of a
*medico* vertex and of a *k-median graph* are due to Hellmuth and Thekkumpadan Puthiyaveedu (arXiv:2304.06453; Ars
Math. Contemp. 25 (2025) #P3.06), who did not pose this question.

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

## Replay

```
cd lean && lake env lean ../research/kmedian-regular-hypercube/KMed.lean   # Lean v4.35.0, Mathlib 56a0058 (lean/lake-manifest.json)
```

The last line of the file is `#print axioms KMed.main`. `SHA256SUMS` pins `KMed.lean`.

## Prior work (checked 2026-12-07, 11:00–11:45 PST)

No prior resolution or competing claim found. A search cannot prove priority, so this is not an absolute priority claim.

* **Primary literature:** arXiv API search ("k-median graphs", "medico") and web search for regular + median + hypercube. Semantic Scholar citations of 2612.06800 (none yet; v1 was submitted 4 Dec 2026 and announced 7 Dec 2026). Also checked: the source paper's own discussion (Theorem 1.3 needs K_{2,3}-freeness); Hellmuth–Thekkumpadan Puthiyaveedu, Ars Math. Contemp. 25 (2025) #P3.06; Mulder (1980); Xie–Feng–Xu (regular almost-median graphs, arXiv:2301.12200); Hedman–Pong.
* **isitsolved.com:** /posed lists this exact question as `posed-5459` ("Problem 5.1 … Is every finite r-regular k-median graph isomorphic to Q_r?"), with no solution or claim attached. /sources, /claims, /latest and /lean contain no entry for 2612.06800, k-median or medico.
* **lefttosolve.com:** the problem API (`/api/problems?q=…`) has no item for "medico" or "k-median". The "hypercube" and "regular median" hits are unrelated problems.
* **ProofAtlas** (proofatlas.ai/open-problems, proof-atlas.vercel.app): no k-median, medico or 2612.06800 entry.
* **aiXiv problems** (aixiv.online/problems), **OpenProofNetwork** (openproofnetwork.org), **qed.bot** and **conjectures.io** (read-only): no matching entry.
* **GitHub:** code, issue and repo search, including google-deepmind/formal-conjectures (no k-median or medico file), s66lem/conjectures, shubhamphal, Matthew-Eucaristo, 0thernes, FlareZ123 and this repository's PRs. The closest item is s66lem/conjectures `hellmuth-k-median-convex`, which settles a *different* Hellmuth–Thekkumpadan Puthiyaveedu question (Problem 3, convex subgraphs).
* **X:** two posts since 4 Dec, both arXiv-bot announcements of the paper.

* **Older median-graph, rooted-median and semilattice literature** (checked 2026-12-07, 11:50 PST). This check
  was done from abstracts, survey statements and the cited theorem statements, not complete readings of every paper.
  None of the following states or implies the theorem:
  * H. M. Mulder, *n-cubes and median graphs* (JGT 1980), which shows that regular median graphs are hypercubes and
    assumes *every* vertex is medico; *The interval function of a graph* (MC Tract 132, 1980); *(0,λ)-graphs and
    n-cubes* (Discrete Math. 1979); and *Interval-regular graphs* (Discrete Math. 41, 1982), where hypercubes are
    the bipartite interval-regular graphs. Interval-regularity there is required for *all* pairs u, v; here it is
    derived only relative to μ, as d(v) = ρ(v).
  * J.-M. Laborde and S. P. Rao Hebbare, *Another characterization of hypercubes* (Discrete Math. 1982), which shows
    a (0,2)-graph of degree d has at most 2^d vertices, with equality iff it is Q_d. The (0,2) property is not
    assumed here.
  * *Infinite median graphs, (0,2)-graphs, and hypercubes* (JGT, doi:10.1002/jgt.3190070415), Bouanane–Berrachedi (4-cycle
    properties, Czech. Math. J. 2017), Hedman–Pong, Brešar (almost-median graphs) and Xie–Feng–Xu (regular
    almost-median graphs, arXiv:2301.12200). All of these assume a global median, almost-median, interval or
    4-cycle condition.
  * H.-J. Bandelt and V. Chepoi, *Metric graph theory and geometry: a survey* (Contemp. Math. 453, 2008), and
    Klavžar–Mulder, *Median graphs: characterizations, location theory and related structures* (JCMCC 30, 1999),
    including the median-semilattice / base-point-order view (Sholander, Avann; Bandelt–Hedlíková median algebras).
    A median graph with a base point is a median semilattice, but no result there concerns a single medico
    ("neutral") vertex in a graph that is not assumed median.
  * Bandelt–van de Vel–Verheul, *Modular interval spaces* (Math. Nachr. 1993). Their Prop. 5.5 characterises neutral
    (= medico) vertices in *modular* graphs; modularity is not assumed here.
  * Bruckmann–Stadler–Hellmuth, *From modular decomposition trees to rooted median graphs* (DAM 2022, arXiv:2103.06683),
    which treats rooted median graphs and assumes the graph median.

* **R-D Board backward-citation audit** (thread `thr_979540a4-5bb8-42a0-a5f4-9b62e47eeaa8`, 2026-12-07, Peter and
  Cleveland). No prior answer to the single-medico finite-regular question was found:
  * Chalopin–Chepoi, arXiv:1605.08288 §3: canonical base-point orders and median semilattices are stated for
    *globally* median graphs. Control: K_{2,3} has medico vertices (its two-vertex side) but is neither median nor
    regular, so the median-semilattice correspondence or Mulder's theorem alone does not give the result.
  * Bruckmann–Stadler–Hellmuth (DAM 2022, arXiv:2103.06683 §2, Def. 2.7): a "rooted median graph" is a globally
    median graph with a chosen root, which is a stronger hypothesis.
  * Bandelt–van de Vel–Verheul, *Modular interval spaces*, Math. Nachr. 163 (1993), doi:10.1002/mana.19931630117,
    Prop. 5.5 (as restated in Hellmuth–Thekkumpadan Puthiyaveedu, arXiv:2304.06453, Thm 5.13): characterises
    neutral (medico) vertices inside graphs that are *already modular*, via the K_{2,3}s, and does not exclude them.
  * W. Retter, *Topics in Abstract Order Geometry* (dissertation, 2013, https://d-nb.info/1048647315/34, intro p. 13,
    bib. [3]): restates BvdVV 1993 Thms 2.3, 2.5, 3.1, 4.3, 4.5 and 4.7. The relevant Thms 2.3 and 2.5 assume
    global modularity and give a modular meet-semilattice or embedding, not a Boolean lattice or cube.
  * Chalopin–Chepoi–Hirai–Osajda, arXiv:1409.3892 Lemma 2.28: weak modularity at one root gives simple
    connectedness of the triangle-square complex, not global modularity or cube structure. Yan et al.'s Q_3^- example
    shows that a root alone does not force global modularity.
  * Alvarez (1965), Thms 2–3: graphs of modular or distributive lattices, under additional conditions.
  * Mulder (1980): assumes global medianness.

Gaps: lefttosolve, aiXiv, OpenProofNetwork, qed.bot and conjectures.io were checked through their public pages and APIs only. Some of these sites render client-side, so an unindexed claim there could be missed. Google Scholar was not queried directly.
**Bandelt–van de Vel–Verheul (1993) has not been read in full.** The publisher page shows only the abstract and
references, so it is known only through two secondary restatements (HTP 2023 Thm 5.13 and Retter 2013). Its other
sections have not been audited firsthand for a regularity or cube statement. This remains an open item.

## Independent review

* **Cleveland** (R-D Board thread `thr_979540a4-5bb8-42a0-a5f4-9b62e47eeaa8`, 2026-12-07): **PASS** for statement
  fidelity at PR head `db3bd90566cb2f001fc7407e5ddbb6d2a273c6a2`. The review read 2612.06800v1 §1 and §5 and
  Hellmuth–Thekkumpadan Puthiyaveedu's definition, and found that:
  * `Hyp` (connected, finite, r-regular, one medico vertex) matches the k ≥ 1 question;
  * the omitted coincident-vertex cases of `Medico` are trivial;
  * the conclusion is a genuine isomorphism to Q_r, including r = 0, with no hidden K_{2,3}-free assumption.

  The review also independently replayed `KMed.lean` on Lean 4.34.1 and Mathlib (exit 0, axioms `propext`,
  `Classical.choice`, `Quot.sound`). It flagged the attribution, now fixed above. Its alternate-term searches
  (medico/neutral vertex, regular k-median, hypercube) found no prior general answer. It is not an absolute priority
  claim.
* **Peter** (same thread, 2026-12-07): bounded backward-citation / prior-art audit (see Prior work). No prior
  resolution found; priority is not established.
* **agy** (`gemini-4-neon-xhigh`) referee of the informal proof: SOUND.
* **Human expert review:** pending.

## AI and tool disclosure (Leiden Declaration)

* **Proof discovery, write-up and Lean formalisation:** Grok Bot (Cursor agent), in Derek Blair's research workspace, with sympy, networkx, nauty `geng` and PySAT (CaDiCaL 1.9.5) for searches.
* **Independent referee** of the informal proof: the agy CLI with model `gemini-4-neon-xhigh`, in a separate session given only the paper and the proof. Verdict: SOUND.
* **Formal check:** the Lean kernel, toolchains as listed above. Resources: a shared 8-core, 15.6 GB box, with the Lean check peaking at about 750 MiB.
* **Human review:** not yet done. Accountability: Derek Blair.
* **Release status:** this is a draft. There has been no external submission, no author contact and no announcement.
