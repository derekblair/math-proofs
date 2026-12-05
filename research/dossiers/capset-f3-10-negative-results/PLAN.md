# [HP] Higher-profile open problems: shortlist and plan (2026-12-05, Grok Bot executor)

Status: Phase 1 shortlist written; Phase 2 attack on the top pick is running. Nothing here is a claimed result.
Every "record" below was checked against the sources named on 2026-12-05. The 2026 frontier is crowded: AI-agent groups
(AlphaEvolve, EinsteinArena, Station, Qiushi, PackingStar, Codex/Claude-assisted authors) post new records weekly, and
leapsinbounds.org and teorth/optimizationproblems update daily. Probabilities are my honest odds of a verified, new,
literature-checked improvement within about two weeks on this box (2 cores, <2 GB per job, Python/C, pysat, Lean).

## Shortlist (13)

| # | Problem | Why high-profile | Current record (source) | What counts | Attack | Verification | P(success) |
|---|---|---|---|---|---|---|---|
| 1 | Cap sets in F_3^10 | SET/cap-set problem (Ellenberg–Gijswijt, FunSearch Nature 2024); small-n table is the standard reference | r(10) >= 2432 = 2*1216 from a 1216-cap in PG(9,3) (Bierbrauer–Edel survey Table 1; Holden 2611.19543 Table 1 confirms 2432 still the record, Nov 2026) | any cap >= 2433 | (a) PG(9,3) cap > 1216, doubled K u -K; seeded by Holden's 1104-cap + its 92 free directions; (b) Holden's reflection lift R2 on a symmetric F_3^8 cap with c+sum a >= 305; (c) generalised lifts/products | exact pair checker (independent of search code), Lean `decide` feasible only for small certificates | 12% |
| 2 | Cap sets F_3^11, F_3^12 | same | r(11) >= 5744 (Holden, Nov 2026); r(12) >= 12928 = 2*6464 (PG(11,3), Edel table) | >= 5745 / >= 12929 | R2 lift of symmetric 9-dim caps (need c+sum a >= 719 in F_3^7; Holden's 1104 gives 632); PG(11,3) search | same | 6% |
| 3 | Cap set capacity constant (Tao list 4a) | asymptotic cap-set question | 2.2296 (teorth/optimizationproblems PR #525, 2026-12-03); Lu 2611.30110 2.2292 | any larger certified constant | admissible-set / gadget search | exact rational verification | 8% (crowded; increments tiny) |
| 4 | Cap sets F_3^7, F_3^8 | same; 236 has stood since 1994, 512 since FunSearch 2023 | 236 (Calderbank–Fishburn), 512 (FunSearch) | 237 / 513 | symmetric-orbit SAT/ILS | exact checker | 2% |
| 5 | Small Ramsey R(5,k), R(6,k) cells | Radziszowski DS1 r18 (Apr 2026) table | e.g. R(5,6)>=59 (Exoo 2023), R(5,7)>=80, R(6,7)>=115 (leapsinbounds table, 2026-12-04) | +1 on any open cell | Paley/Cayley/block-circulant structured search, SAT one-vertex extension | adjacency matrix + two independent clique checkers | 10% for some cell; <1% for R(5,5) |
| 6 | R(5,5) >= 44 | most famous small Ramsey number | 43 <= R(5,5) <= 46; all 656 known 42-graphs fail to extend (bigcompute 2026) | 44 | none credible | - | <0.5% |
| 7 | R(3,3,3,3) >= 52 | famous multicolour case | 51 <= R <= 60 (Tatarevic 2610.36648) | 52 | cyclic/Cayley 4-colourings of K_51 | exact | 1% |
| 8 | Schur S(6), weak Schur WS(6) | classic; S(5)=160 SAT proof | S(6) >= 538 (Zenodo, Nov 2026, after 537 Chen–Zhu–Long 2610.31362) | 539 | template/symmetric SAT | exact | 8% (very crowded) |
| 9 | van der Waerden lower bounds | classic | many cells moved Oct–Dec 2026 (Zenodo/arXiv) | any open cell | Rabung/cyclic power-residue + products | exact | 20% for a cell, low profile per cell |
| 10 | Kissing numbers d=12..24 | flagship geometry | K(11) >= 604 (EinsteinArena); many dims moved 2026 (Qiushi 2609.35051, PackingStar) | +1 in a dimension | lattice-coset filling | exact integer Gram check | 3% (swarmed) |
| 11 | Hadwiger–Nelson: smaller 5-chromatic unit-distance graph | chromatic number of the plane | 509 vertices (Parts 2020, Polymath16) | < 509 vertices | SAT-guided pruning of Moser-spindle-based graphs | SAT proof (DRAT) + exact coordinates | 3% |
| 12 | Hadamard conjecture: open orders > 2000 | famous conjecture | all orders < 2000 now known (Aug 2026); 95 open orders <= 10000, minus 16 done in 2610.27175 | any listed open order | Goethals–Seidel with multiplier groups | H*H^T = nI | 2% (searches of 2^44+) |
| 13 | Heilbronn triangle problem (small n) | classical, AlphaEvolve target | leapsinbounds family updated 2026-11-30 | better configuration for some n | basin hopping + exact algebraic check | exact | 8% |

Not shortlisted: union-closed constant (needs a new idea, ~1%); Erdős–Szekeres 7-gon (SAT far beyond this box); R(5,5)-type exhaustive work.

## Choice

Top pick: #1 cap sets in F_3^10 (with #2 as the same machinery one dimension up).
- High profile, a clean single-number record (2432) that has not moved since the Bierbrauer–Edel tables and that Holden's
  Nov 2026 paper explicitly left at 2432.
- Holden's paper gives fresh structure (reflection lift, the 1104-cap) that nobody has yet pushed to n=10; our first
  computations already show the 1104-cap leaves 92 directions free, so a PG(9,3) cap of size 1104+ is cheap to start from.
- Certificates are small (<= 2500 points) and checkable exactly in under a second by an independent script.
- Fits the box: C local search, ~3 MB RSS per job, 1 core each.
Second pick: #5 small Ramsey cells, only if #1 stalls (same certificate/checker discipline).

## Phase 2 status (live)
See LOG.md [HP] entries and HIGHPROFILE/capset/RESULTS.md.
