# PR #194 · #W[1]-hardness of counting linear extensions near Hasse star forests

**PARTIAL.** The PR's headline is a written reduction, not a Lean theorem: exact counting of linear extensions is #W[1]-hard under FPT Turing reductions for posets whose Hasse graph is a disjoint union of stars and isolated vertices once $O(k^2)$ supplied anchors are deleted. This pass does not make that reduction a Lean theorem. It closes the largest formalization gap left by the first pass: the **Fubini evaluation of the order-polytope volume**, which was a named hypothesis and is now kernel-checked **unconditionally** for every finite item set (Theorem F). With it the analytic step of the reduction is checked end to end up to Stanley's identity: the ordered-simplex moment of the oracle polynomial equals the signed sum over item subsets (A), $K!\,p^K$ times that sum reduces modulo $p$ to the signed number of conserving subsets (B), the oracle poset has $n=Kp-T+S$ labels with $n!=p^Ku$, $u$ a unit (C), $K!\,n!$ times the moment reduces to $u$ times the signed count (D), and the order polytope of the oracle poset has volume equal to the ordered moment over $\prod d$ (F). The statement for the number of linear extensions $e(P)$ itself (E) is checked **conditionally**, on Stanley's identity $e(P)=n!\,V$ alone, which is a named hypothesis. **Audit finding of this pass:** the first pass's Theorem E and its Lean hypothesis `VolumeIdentity` carried $\sum d$ where the factor is $\prod d$; each item's root integral contributes $1/d_e$. The smallest fixture has one unit item and cannot distinguish the two. Corrected in Lean, the paper, the README and the proof map. **Exact gaps, all written and unchecked:** (1) Stanley's identity $e(P)=n!\,V(\mathcal O(P))$; (2) the combinatorial half of the reduction (conserving subsets ↔ multicolored cliques, fixed subset size, clique count), whose local lemmas are in Lean; (3) the FPT bounds, prime search and CRT reconstruction, hence the hardness by Hasse feedback vertex number, treedepth and treewidth; (4) the completeness of the interval-star normal form and the #W[P] upper bound. The record was read end to end in the first pass and no error was found in it on paper.

[Paper](preprints/hasse-star-forest-linear-extensions/paper.pdf) · [TeX](preprints/hasse-star-forest-linear-extensions/paper.tex) · [Lean proof map](lean/docs/hasse-star-forest-linear-extensions.md) · [Entry modules](lean/MathProofs/HasseStarForest/OraclePolytope.lean), [OracleResidue.lean](lean/MathProofs/HasseStarForest/OracleResidue.lean) · [Audit](lean/HasseStarForestAudit.lean) · [Original record](research/reports/2026-11-29-hasse-star-forest-hardness/README.md)

## What the kernel checked
An item is an element of a finite type `E` with a start anchor `src e : Fin K`, an optional end anchor `dst e : Option (Fin K)` (`none` is the virtual cap $1$) and a size `d e : ℕ`. `Cut.Forward src dst` says every item points to a later anchor or to the cap. `Cut.cutLoad src dst d S t` is the total size of the items of `S` that cross the cut behind anchor $t-1$. The oracle poset is `IntervalStarOracleSize.Oracle p T dst d`: $K$ anchors in a chain, one root per item with `d e - 1` private predecessors, and `pad p T (beta dst d) t` padding labels below anchor $t$.

```lean
-- A. OrderedIntegral.orderedMoment (ItemPolynomial.oraclePoly ℚ src dst d D)
--      = SignedFilter.signedSum src dst d T p
ItemPolynomial.orderedMoment_oraclePoly (src dst d T p D)
    (hD : ∀ i, (D i : ℤ) = pad (p : ℤ) T (beta dst d) i.val) (hfwd : Cut.Forward src dst)

-- B. Reduces p (K! * p ^ K * signedSum src dst d T p) (signedCount src dst d T)
SignedFilter.signedSum_reduces (src dst d T) [Fact p.Prime]
    (hpT : 0 ≤ T) (hKp : K < p) (hp : T + 1 + ∑ e, ((d e : ℕ) : ℤ) < (p : ℤ))

-- C. card (Oracle p T dst d) = K * p - T + sinkMass dst d;  padicValNat p n! = K;
--    ∃ u, n! = p ^ K * u ∧ (u : ZMod p) ≠ 0
IntervalStarOracleSize.exactOracleCard, .factorialValue, .factorialUnit

-- D. ∃ u, n! = p ^ K * u ∧ (u : ZMod p) ≠ 0 ∧
--      Reduces p (K! * (n! : ℚ) * orderedMoment (oraclePoly ℚ src dst d (dummy labels)))
--        ((u : ZMod p) * signedCount src dst d T)
OracleResidue.normalizedMoment_reduces (src dst d T p) [Fact p.Prime]
    (hpT : 0 ≤ T) (hKp : K < p) (hK : 0 < K) (hp) (hd : ∀ e, 0 < d e) (hfwd)
    (hlo : T ≤ sinkMass dst d) (hhi : sinkMass dst d < T + (p : ℤ))

-- F. (volume (orderPolytope (oracleLe src dst (starLeaves d) (dummyLeaves p T dst d)))).toReal
--      = ((oracleVolume src dst d T p : ℚ) : ℝ),
--    where oracleVolume = oracleMoment / sizeProduct,  sizeProduct d := ∏ e, (d e : ℚ)
OracleResidue.volume_oraclePolytope (src dst d T p) (hd : ∀ e, 0 < d e) (hfwd)
OracleResidue.volumeIdentity (src dst d T p) (hd : ∀ e, 0 < d e)
    : VolumeIdentity src dst d T p (oracleVolume src dst d T p)
--    VolumeIdentity src dst d T p V  :=  V * sizeProduct d = oracleMoment src dst d T p

-- E, conditional on Stanley's identity alone.
--    StanleyIdentity src dst d T p V :=  (extensionCount src dst d T p : ℚ) = (n! : ℚ) * V
OracleResidue.extensionCount_residue_of_stanley (V := oracleVolume …) …
    (hstanley : StanleyIdentity src dst d T p (oracleVolume src dst d T p))
  : ∃ u, n! = p ^ K * u ∧ (u : ZMod p) ≠ 0 ∧
      Reduces p (K! * (sizeProduct d : ℚ) * ((extensionCount src dst d T p : ℕ) : ℚ))
        ((u : ZMod p) * signedCount src dst d T)
OracleResidue.extensionCount_zmod_of_stanley … (hstanley) …
  : ∃ u, n! = p ^ K * u ∧ (u : ZMod p) ≠ 0 ∧
      ((extensionCount src dst d T p : ℕ) : ZMod p) = ((K! * (∏ e, d e : ℕ) : ZMod p))⁻¹ * u * signedCount
```

Abbreviated as Lean, with implicit arguments dropped. The statements of Theorems A and D are spelled out as Lean in the paper, in the preprint README and in the proof map, and so are those of Theorems F and E; the audit type-checks those printed statements verbatim.

* **Items, anchors, cuts.** `Cut.dstNode` maps an item's end to the anchor it enters or to a virtual node $K+1$. `Cut.Forward` requires `src e < dstNode e`. `Cut.exact_load_iff` (needs `0 < K`): load `T` on each of the $K$ cuts iff `outflow src d S 0 = T` and `outflow src d S t = inflow dst d S t` for every internal node `t`. The subsets counted by B are therefore the conserving selections of the record.
* **The oracle polynomial.** `ItemPolynomial.oraclePoly R src dst d D = padPoly R D * ∏ e, itemPoly R src dst d e`, where `itemPoly … e = capPoly R dst d e - X (src e) ^ d e` and `capPoly` is `1` or `X j ^ d e`. It is defined over any commutative ring; `ItemPolynomial.capOf dst x e` is the end of item `e` under a valuation `x` of the anchors, `ItemPolynomial.eval_oraclePoly` evaluates the polynomial at `x`, and `ItemPolynomial.oraclePoly_map` commutes with ring homomorphisms. The moment is taken over `ℚ`.
* **The ordered moment.** For `a : Fin K → ℕ` the monomial `∏ t, X t ^ a t` has moment `monoDen a = ∏ t, (t + 1 + prefixSum a t)⁻¹`, with `prefixSum a t = ∑ i ∈ Iic t, a i`. `orderedMoment` sums `coeff a * monoDen a` over the support. It is linear (`orderedMoment_add`, `_sum`, `_const_mul`). `iterIntegral K f y` is the iterated Bochner integral of `f` over $\{0<x_0<\cdots<x_{K-1}<y\}$, first coordinate innermost (`iterIntegral_zero`, `iterIntegral_succ`). `iterIntegral_eval` evaluates it on every real polynomial, `iterIntegral_eval_cast` identifies the real value of `orderedMoment f` with the integral of `f` mapped into `ℝ`, and `iterIntegral_one` gives the simplex volume `1/K!`.
* **The expansion.** `prod_sub_expand` expands a product of differences over the powerset in any commutative ring; `prod_pieces` identifies the `S`-term with the monomial of exponent `termExp S`, the sizes of the items of `S` at their start anchors and of the other items at their end anchors; `oraclePoly_expand` is the expansion of the oracle polynomial with the sign as a constant coefficient.
* **Prefix exponents.** `sum_indExp`: through anchor `t`, a forward item contributes its size once, at its end anchor if that is at most `t`, and once more if it is selected and crosses the cut behind `t`. `prefixSum_termExp`: the prefix of `termExp S` through `t` is `beta dst d t + cutLoad src dst d S (t+1)`. `cast_prefix_padded`: with `D` the padding of the record the prefix is `(t+1) * p + (cutLoad … - T)`, from `IntervalStarConstruction.prefix_pad` and `sum_Iic_eq_sum_range`.
* **The filter.** `IntervalPrimeFilter.Reduces p q z` is `∃ a b : ℤ, (b : ZMod p) ≠ 0 ∧ q = a / b ∧ z = a / b`. It is unique (`reducesUnique`), and closed under sums and products of integers and reducible rationals. `normalizedFilter`, `normalizedProduct`, `normalizedRange`, `normalizedWeightedRange` are the termwise filter. `SignedFilter.signedSum_reduces` applies it to the actual cut loads; every load error has magnitude below `p`.
* **The oracle size.** `exactOracleCard` needs `0 < K`, positive sizes and a nonnegative padding; `pad_nonneg_of_prime_bound` and `dummyLeaves_pad` provide the latter from `T + 1 + ∑ d < p`; `oracleCard_band` gives `K * p ≤ n < (K + 1) * p` from `T ≤ sinkMass < T + p`.
* **The order and the extensions.** `OracleResidue.oracleLe` is the reflexive-transitive closure of `IntervalStarHasse.Generator`; `oracleLe_partialOrder` proves it antisymmetric for forward items, using the strict rank increase along generators. `LinearExtensions X r` is `{f : X ≃ Fin (Fintype.card X) // ∀ a b, r a b → f a ≤ f b}` and `extensionCount` its cardinal.
* **The order polytope.** `OrderPolytope.orderPolytope X r` is the set of `x : X → ℝ` with `x v ∈ Icc 0 1` for every label and `x u ≤ x v` whenever `r u v`. It depends only on the reflexive-transitive closure (`orderPolytope_reflTransGen`), is closed (`isClosed_orderPolytope`) and compact (`isCompact_orderPolytope`), its indicator is integrable, and its volume is the integral of that indicator (`volume_orderPolytope`).
* **The volume, by Fubini's theorem.** `OraclePolytope.oracleSplit` reads a valuation of the nodes by kind of node — anchors with roots, then private predecessors, then padding labels — and preserves Lebesgue measure (`measurePreserving_oracleSplit`, through `MeasurableEquiv.piCongrLeft`, `sumPiEquivProdPi`, `prodAssoc` and Mathlib's volume-preserving lemmas for them). `OraclePolytope.oracleRegion` is a fibered product of intervals: anchors in the ordered simplex, each root in `Icc (x (src e)) (capOf dst x e)`, each private predecessor in `Icc 0` and its root, each padding label in `Icc 0` and its anchor. `OraclePolytope.anchor_chain` puts the anchors in a chain in the oracle order, and `OraclePolytope.mem_orderPolytope_iff` says a valuation respects the oracle order exactly when its split lies in the oracle region; hence `oracleSplit` maps the order polytope onto it (`oracleSplit_image`), which makes the region measurable and of finite volume. `OraclePolytope.integral_indicator_oraclePolytope` then integrates out one class of coordinates after another: `FiberedIntegral.integral_prod_pi` (Fubini's theorem for an integrand that factors as `g y * ∏ i, f i y (w i)`), `FiberedIntegral.indicator_fibProd` (the indicator of a fibered product is the product of the indicators of its fibers), `OraclePolytope.integral_pad`, `integral_pred` and `integral_root` (the padding labels, the private predecessors and the roots, each over its interval: `FiberedIntegral.integral_indicator_Icc_one` and `integral_indicator_Icc_mul_pow`, the latter the root integral $(b^{m+1}-a^{m+1})/(m+1)$ of `OrderedStarVolume.one_star`), and `FiberedIntegral.integral_orderedSimplex` for the anchors: the Lebesgue integral of a continuous function over the closed ordered simplex is the iterated interval integral `iterIntegral`, by induction on the dimension through `MeasurableEquiv.piFinSuccAbove`. `OracleResidue.volume_oraclePolytope` and `volumeIdentity` are Theorem F; the integrability of the closed form is carried along at each level by `FiberedIntegral.integrable_prod_pi` and `Integrable.integral_prod_left`. The volume identity holds for every finite padding type `D i` and every finite predecessor type with `# (P e) + 1 = d e` (`OraclePolytope.afterRoot_eq`).
* **The correction.** The first pass defined `VolumeIdentity` with `∑ e, d e` and stated Theorem E with $K!\,(\sum d)\,e(P)$. The root integral contributes $1/d_e$ per item, so the factor is $\prod e, d_e`: `OracleResidue.sizeProduct` is the product, `volumeIdentity` proves `V * ∏ d = oracleMoment` for `V = oracleVolume`, and the unit of Theorem E is `K! * ∏ e, d e`, nonzero modulo `p` because `K < p` and every `d e` lies in `0 < d e < p` (a prime dividing a product divides a factor).
* **The smallest fixture.** The audit evaluates, for one anchor, one unit item to the cap, `T = 1`, `p = 5`: `signedSum = 1/20`, `signedCount = -1`, five labels, the moment identity, `normalizedMoment_reduces` at `n! = 120 = 5 * 24`, and `fixture_volume`: the order polytope of the fixture has volume $1/20$.

## What remains written, not checked
These are the exact gaps between the record and a single Lean theorem "counting linear extensions is #W[1]-hard for the star-modulus parameter".

1. **Stanley's identity** `StanleyIdentity`: $e(P)=n!\,V(\mathcal O(P))$ for the oracle poset. Classical [7, Corollary 4.2], not in Mathlib, not formalized here. It is now the only hypothesis of Theorem E. A proof would decompose the order polytope into the chambers of its linear extensions (each of volume $1/n!$, by a measure-preserving permutation of coordinates), which needs the rank permutation of a point with pairwise distinct coordinates and the null set of the diagonals; that was not attempted in this tranche.
2. **The combinatorial half** of the hardness reduction: the network of §1 of the record, the bijection between conserving subsets and multicolored cliques, the fixed size $4m+k+1$ of every conserving subset, and the conclusion that the signed count is $(-1)^{4m+k+1}k!$ times the number of $k$-cliques. Lean has the local lemmas (§3 of the paper), not the assembly.
3. **The parameterized complexity**: the FPT time of the construction, the prime search, the Chinese remainder reconstruction and the resulting hardness by Hasse feedback vertex number, treedepth and treewidth.
4. **The completeness of the promised interval-star normal form** and **the #W[P] upper bound** with a supplied Hasse feedback set: both read, with their local pieces in Lean (`IntervalFactorClique.weighted_count`, `FiniteFieldQuadrature`), not assembled.

The first gap of the first pass, the Fubini evaluation of the volume of the constructed polytope as the ordered moment of the oracle polynomial over $\prod d$, is closed: `OracleResidue.volumeIdentity`. The record was read end to end against the Lean that exists in the first pass; no error was found in it on paper. Checked by hand in that pass: the tag balance at the injectors (`H > 2`·cap forces one carry and one edge), the radix separations at the pair nodes ($2\,\mathrm{Amax}<C$) and the color nodes ($(k-1)\,\mathrm{Amax}<C$, with $C>k\,\mathrm{Amax}$), the variance identity forcing equal endpoint codes, the bound $S\ge 2WH>T$ from the two carries of payloads 0 and 1, the treedepth $K+2$ and height $2K+2$ of the query posets, and the bound $N^k$ on the multicolored clique count. The membership and upper-bound notes were read, not checked line by line.

## The record against the literature

The record's README and the PR body describe Eiben, Ganian, Kangas and Ordyniak (ESA 2016) as having "given decision W[1]-hardness by Hasse treewidth" and "explicitly left the counting-level strengthening open". Read directly, their paper is titled *Counting Linear Extensions: Parameterizations by Treewidth*; its Theorem 7 reads "#LE parameterized by the treewidth of the cover graph of the input poset does not admit an fpt algorithm unless W[1] = FPT", proved by an FPT Turing reduction from the **decision** problem Equitable Coloring[tw] with primes between $n$ and $n^2$ and a divisibility filter. They write: "because Equitable Coloring[tw] is not known to be #W[1]-hard, this does not immediately imply #W[1]-hardness for counting the number of linear extensions", and conclude: "it would also be interesting to establish whether our hardness result for #LE can be sharpened to #W[1]-hardness and to obtain matching membership results", asking in the same paragraph about "stronger parameterizations … the treedepth or even vertex cover number of the poset- or cover graph". So the counting level was settled as fixed-parameter intractability; what was left open is the #W[1]-hardness of counting and the larger parameters. The record's reduction, from the #W[1]-complete clique counting problem, is addressed to those two questions. The paper and the proof map state the corrected relation. The record's files are kept unchanged as provenance; its wording stands as received.

## Provenance and integration
Incoming draft [#194](https://github.com/derekblair/math-proofs/pull/194) at `76a8747f8d3eed2c844e0302d0791e638edc1cfb` supplied the 18-file [research record](research/reports/2026-11-29-hasse-star-forest-hardness/): the README, two further notes, nine Lean files, five Python replays and a check script. The record states that the full reduction "is written mathematics, not a single Lean theorem", makes no priority claim, and reports that the direct Google endpoint was inaccessible to it.

Merge `70e42d15f86f5bb1674c570fddc385402138a66b` has parents `76a8747f8d` and master `5833581e9cd6ad9c9cbfa30f918baccce80f3e07` (through #193). The record has tree `c46238930f191834f7f5921dd14b2d69b7c71ec6`, at that merge, at the head of the first pass and at the head of this pass; the record's files are unchanged.

The first pass's verified Lean snapshot is `d4dbd5c891fd91d18225095575bc6224b55d3026` and its head `549a3f15e5b8dcae170ec3e634c8a7d899ede52d`. This pass adds three modules under `lean/MathProofs/HasseStarForest/` — `FiberedIntegral`, `OrderPolytope`, `OraclePolytope` — and extends `OrderedIntegral`, `ItemPolynomial` and `OracleResidue`: `FiberedIntegral` holds the general measure-theoretic facts (Fubini for a product of fiber functions, fibered products and their indicators, the interval integrals, the ordered simplex as a Lebesgue integral, the indicator of a set of finite measure); `OrderPolytope` the order polytope of an arbitrary finite relation; `OraclePolytope` the split of the node valuations, the oracle region and the integration of the three coordinate classes. Its verified Lean snapshot is `a6c1fe20479d15864c9778d2229cf19980da735c`.

Merge `0aec1266c3` of the current master `0129199622de0fe1223425348c5cbc4f51086f3b` (through #191) has parents `a6c1fe2047` and that master. One conflict, in `lean/Mathproofs.lean`, where both sides append to the import list: resolved as the union, this PR's block and then master's `import MathProofs.HasseTreedepth`. The merge's tree differs from master's tree `2c63465f216cffa4cf6bf0e5ecc844effe025d4f` by exactly the 43 files of this PR (the 18 record files, the 17 modules, the audit, 26 lines of `lean/Mathproofs.lean`, the proof map, the preprint directory, this file and 2 lines in `CONTENTS.md`); the 17 modules, the audit and the three pin files are blob-identical at `a6c1fe2047` and at the merge, so the fresh build below is a build of the merge's import graph. The merge is 18 commits ahead of master and none behind; on top of it the branch carries only commits that record the paper, the README, the proof map, `CONTENTS.md` and this file, and touch no Lean source. (The intermediate commit `cc2eafe166` is a checkpoint of an unfinished draft of `OrderPolytope.lean`; the verified content of every module is that of `a6c1fe2047`.) The `lakefile.lean` needs no change: its `MathProofs` glob covers the new directory. All master entries and imports remain in place.

### The record's replays

The record's `check.sh` compiles its nine Lean files standalone and runs its five Python replays. Replayed from the archive of the first pass's verified commit `d4dbd5c891` on 17 December 2026; the record has the same tree at this head and was not replayed again. The five Python replays are pure computation with no network access and no file access beyond their siblings; under Python 3.12.3 each exited 0 with its recorded output: `serial-flow-replay` all 4,096 two-vertex-per-color tripartite graphs, clique-count histogram 0: 1 699, 1: 1 296, 2: 696, 3: 264, 4: 104, 5: 24, 6: 12, 8: 1; `interval-star-filter-replay` 120 exact grouped counts, 60 literal labelled counts, 64 positive and 35 negative signed coefficients; `independent-cut-replay` seven target and prime fixtures; `interval-factor-membership-replay` 96 labelled-ideal-to-factor comparisons; `hasse-forest-quadrature-replay` 100 exact modular quadratures, 44 with multiple anchors. The `check.sh` also compiles the nine Lean files standalone with `--root` set to the record; that compile ran from 21:13 to 22:10 PST on 17 December, every compiler start waiting for the shared lock: exit 0 for all nine files with 2.5–4.4 s of compile time each and 6.47 GiB at most, the 36 `#print axioms` lines naming only the three standard axioms or a subset of them, and the word scan empty. The same nine files, modulo import lines and the removed `#print axioms` lines, are the nine mirrored modules of the fresh build below. None of these replays supplies a premise.

## Fresh build, audit and replay
Verified on nibbles, 19 December 2026 PST. Each compiler start waited for an exclusive `flock` on `/tmp/math-lean-build.lock`, and also required at least 5 GiB of available memory and the 100 GiB disk floor; no gate delayed a start and no lock wait occurred in the run, although two dev compiles of this tranche had waited 37 and 14 minutes for the lock while other lanes built. The smallest free-space sample was 189,441,425,408 bytes. The lane's systemd scope limits memory to 4 GiB and its peak use in the tranche was 3.23 GB, mostly shared read-only Mathlib pages; the largest peak resident size of a compile as reported by `/usr/bin/time` was 6.00 GiB. Build outputs went to session scratch under the project workshop, since this lane cannot write to `/tmp`. No fetched scripts or hooks ran, and no fetched Lean source was compiled. Local verification was independent of GitHub Actions.

1. Used elan Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The dependency libraries came read-only from an existing project checkout on this machine. All nine dependency checkouts matched `lean/lake-manifest.json` revision for revision with clean tracked files. Only their library directories were on the search path. The SHA-256 list of all 9,049 dependency `.olean` files was identical before and after the run, with digest `5ee8ada5ce03c010a5a3df1e98cd3ad61f0bed5d1634413713ea0fcf7878acb4`.
2. `git archive` of `a6c1fe2047` went into an empty directory. The 17 local sources reachable from `MathProofs.HasseStarForest.OracleResidue`, the audit and the three pin files were copied from it into a second empty directory, and each of the 21 files was compared by git blob identifier with the verified commit, with no mismatch; the same 21 blobs are those of the merge `0aec1266c3`. Compiled from an empty output tree in import order, prepending only that tree to the search path. Each invocation used `lean -j2 --trust=0 -s 65536 -DwarningAsError=true -R . -o OUT/MODULE.olean -i OUT/MODULE.ilean MODULE.lean`. The run passed from 06:51:38 to 07:20:28 PST. The 17 compiles took 369 s of wall time: the first seven 24–50 s each, the last ten 4–12 s. All 17 module logs were empty.
3. Ran `lean --trust=0 -s 65536 -DwarningAsError=true HasseStarForestAudit.lean`. Exit 0 in 5.6 s. All **69** explicit `#print axioms` queries are standard: 66 exactly `[propext, Classical.choice, Quot.sound]`, and three a subset of it — `OraclePolytope.anchor_chain` `[propext, Quot.sound]`, `ItemPolynomial.capOf_of_some` `[propext]` and `IntervalStarConstruction.pad_nonneg` `[propext, Quot.sound]`. The audit also ran `collectAxioms` on every project declaration, private ones included, and rejected dependencies outside the standard list.
4. Ran `leanchecker --fresh -v MathProofs.HasseStarForest.OracleResidue` on the new objects. This replays every constant of the entry module and its whole import closure into an empty kernel environment. Exit 0 after 22 min 25 s with peak resident memory 6.10 GiB.
5. As a negative control, `leanchecker MathProofs.HasseStarForest.OracleResidue.Missing` exited 1.

| Project modules in the import graph | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| `IntervalStarHasse` | 1 | 87 | 41 |
| `IntervalStarConstruction` | 1 | 16 | 13 |
| `IntervalPrimeFilter` | 1 | 19 | 17 |
| `IntervalStarOracleSize` | 1 | 38 | 27 |
| `OrderedStarVolume` | 1 | 25 | 15 |
| `SelectableFlowMoments` | 1 | 4 | 4 |
| `SerialFlowConservation` | 1 | 39 | 39 |
| `IntervalFactorClique` | 1 | 22 | 15 |
| `FiniteFieldQuadrature` | 1 | 17 | 14 |
| `OrderedIntegral` | 1 | 37 | 29 |
| `Cut` | 1 | 40 | 34 |
| `SignedFilter` | 1 | 12 | 9 |
| `FiberedIntegral` | 1 | 26 | 24 |
| `OrderPolytope` | 1 | 13 | 12 |
| `ItemPolynomial` | 1 | 44 | 36 |
| `OraclePolytope` | 1 | 41 | 26 |
| `OracleResidue` | 1 | 28 | 18 |
| **Total** | **17** | **508** | **373** |

```text
modules=17 declarations=508 theorems=373 axioms=#[propext, Classical.choice, Quot.sound]
```

A word scan of the 17 sources and the audit found zero `sorry`, `admit`, `native_decide` or `unsafe`, and no `axiom` declaration. The word occurs in the audit only in `#print axioms` lines and the error-message strings of the sweep. `git diff --check` reports nothing, from master to the branch head.

## Paper
[Reproduction instructions](preprints/hasse-star-forest-linear-extensions/README.md) give the build. The machine has no TeX Live; the paper was built with the installed Tectonic 0.17.0 in untrusted mode from a local copy of its file bundle, with shell escape unavailable and no network. As a control of the setup, the same procedure rebuilt the committed six-page paper of the first pass, `899148ce…`, byte for byte from its TeX source. Two fresh builds of this paper with `SOURCE_DATE_EPOCH=1797552000` produced identical six-page PDFs, and a run of the README procedure from the committed directory reproduced the committed file again. The TeX log records no errors, no warnings and no overfull or underfull boxes. All 18 fonts are embedded Type 1C subsets. Poppler parsed and rendered every page and all six were inspected; Ghostscript accepted the file. The diagram is unchanged. This version adds Theorem F and its paragraph in §1, restates Theorem E under Stanley's identity alone with the factor $\prod d$, records the correction of the first version, updates the module map to seventeen modules and 508 declarations, and keeps six pages; a page break was placed before §5 so that its heading is not orphaned. The first version's paper, `899148ce…`, is superseded.

| Artifact | SHA-256 |
|---|---|
| [paper.tex](preprints/hasse-star-forest-linear-extensions/paper.tex) | `57a5d336e48048ea30930490ccc00753aa525895b4b14a2c91ea54a126d08d7c` |
| [paper.pdf](preprints/hasse-star-forest-linear-extensions/paper.pdf) | `2800e4822419e6d69dc3d9fd88ec6d13311b7db93b5ca70afb6c1057f8ff2422` |

## Novelty and prior work

Google was queried first through a live browser, headless Chrome, on 17 December 2026 PST: thirty queries between 15:20 and 15:56 and one repeat at 20:51, combining "counting linear extensions" with "#W[1]-hard", "#W[1]-complete", "#W[1]-hardness", "W[1]-hard", "feedback vertex set", "vertex cover", "modulator", "star forest", "interval", "sparse posets", "restricted posets", with "linear extensions" and "treedepth", "multicolored clique", "order polytope" and "#W[1]", "#LE" with "#W[P]", the names of Eiben, Ganian, Kangas and Ordyniak, the phrase "sharpened to #W[1]-hardness", and the record's own phrases "Hasse star forest" and "near Hasse star forests". The first ten were sent with their first word cut off by a script fault and are recorded as such; the remaining twenty were sent as written. Three requests, at 15:30 and 15:33, were answered by the automated-traffic check and each succeeded when repeated later. Every successful request returned a results page. The screenshots, page text and extracted links are in the session scratch, with an index.

The quoted search for "counting linear extensions" with "#W[1]-hard" returned one result, a Stack Exchange question of 19 October 2016 listing counting linear extensions among problems whose decision version is easy; one of its five answers cites the classical #P-completeness, and none mentions parameterized complexity. The searches with "feedback vertex set", "treedepth", "vertex cover", "modulator", "star forest", "multicolored clique" and "order polytope" returned the anchor paper, restricted-poset #P-completeness, algorithms, and unrelated uses of the words; Google relaxed the quotes where nothing matched. No result states a #W[1]-hardness of counting linear extensions, or a hardness by the Hasse feedback vertex number, treedepth or vertex cover number.

The primary sources were then read directly.

* Eiben, Ganian, Kangas and Ordyniak, [ESA 2016](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2016.39), LIPIcs 57, 39:1–39:18, doi:10.4230/LIPIcs.ESA.2016.39, read from the Dagstuhl PDF (18 pages, SHA-256 `4686ffe62527316cba430154b5519c0820230a3fbfe72cc6315baf102c7cea61`): abstract, Section 1.1, Theorem 7, the proof outline, the concluding summary of the reduction and Section 5, quoted above. The journal record, *Algorithmica* 81 (2019) 1657–1683, doi:10.1007/s00453-018-0496-4, was confirmed in Crossref.
* Kangas, Hankala, Niinimäki and Koivisto, [Counting Linear Extensions of Sparse Posets](https://www.ijcai.org/proceedings/2016/0092.pdf), IJCAI 2016, pp. 603–609 (SHA-256 `bd32d7cee94ea4cf85d09d17674537a7631c75fcf181022d5a35a1139b0d05b9`): an $O(n^{t+4})$ algorithm by cover-graph treewidth; their conclusion asks "Does such an algorithm exist for the treewidth of the cover graph or some other poset parameter?"
* Chan and Pak, [Linear extensions of finite posets](https://arxiv.org/abs/2311.02743), arXiv:2311.02743v2, 26 February 2025; EMS Surveys in the Mathematical Sciences (2025), doi:10.4171/emss/97 (SHA-256 of the arXiv PDF `8bc8c4a0f4c5bc54d579e95aff3e38e1bb97e904ce16c9d91dec451d897c2f87`): §2.4 states $V(O_P)=e(P)/n!$ from Stanley; Theorem 12.1 lists "#LE is in FP for … posets with bounded treewidth [EGKO16]"; the survey records no parameterized hardness beyond [4].
* Stanley, [Two Poset Polytopes](https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf), Discrete Comput. Geom. 1 (1986) 9–23 (SHA-256 `5e5bc631f9f36377f80c6f39d3ff19660f3d21ed16aff655960141fde9a61f28`): Theorem 4.1 and Corollary 4.2, $V(O(P))=e(P)/n!$, the identity left as a hypothesis of Theorem E.
* Dittmer and Pak, Counting linear extensions of restricted posets, Electron. J. Combin. (2020), doi:10.37236/8552, arXiv:1802.06312: #P-completeness for posets of height two, of dimension two and incidence posets, from the arXiv abstract.
* The Stack Exchange question 36794 and its five answers were read through the Stack Exchange API; the page itself refused the request.

The arXiv record was swept the same day: "counting linear extensions" returns 19 papers, with "parameterized" none, and "linear extensions" with "#W[1]" or "W[1]" returns five, three on queue layouts of posets and two on function spaces; by title and abstract none treats a parameterized hardness of counting. OpenAlex returns 34 works titled on counting linear extensions; the only parameterized hardness among them is [4]; 46 works match "linear extensions" with "#W[1]-hard", none on counting; and of the 17 works citing the journal version of [4], by title none is a parameterized hardness result for #LE. Semantic Scholar refused the request (HTTP 429) and was not used.

No priority is claimed. The reduction has not been refereed; this pass certifies its analytic step, now including the order-polytope volume, only. No new search was run on 18–19 December 2026: this tranche adds no claim beyond the Fubini evaluation of a polytope's volume, a standard technique, and adds no priority wording.

## Scope
Theorems A–D and F hold for every finite item set with forward items and positive sizes, with the padding of the record; they do not depend on the network of the reduction. Theorem E is conditional on Stanley's identity alone. The hardness, completeness and upper-bound statements of the record are written. The record's replays are exact computation in Python, `[COMPUTED]`, not certified by the kernel, and are not used by any Lean proof. The treedepth, height and size bounds of the query posets are written. Nothing here bears on the interval orders of Theorem 12.1's remark or on approximate counting.

## Reproduction
From the verified commit, in a fresh directory holding the seventeen sources, the audit and the pin files, with `OUT` empty and `DEPS` the colon-separated library directories of the pinned dependencies:

```bash
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0
export PATH="$TC/bin:$PATH"
while read -r m; do
  test "$(df --output=avail -B1 . | tail -1)" -gt 107374182400
  flock /tmp/math-lean-build.lock \
    env LEAN_PATH="$OUT:$DEPS" lean -j2 --trust=0 -s 65536 -DwarningAsError=true -R . \
    -o "$OUT/${m//.//}.olean" -i "$OUT/${m//.//}.ilean" "${m//.//}.lean" < /dev/null
done < modules.txt   # the seventeen dotted module names in import order
flock /tmp/math-lean-build.lock \
  env LEAN_PATH="$OUT:$DEPS" lean --trust=0 -s 65536 -DwarningAsError=true HasseStarForestAudit.lean
flock /tmp/math-lean-build.lock \
  env LEAN_PATH="$TC/lib/lean:$OUT:$DEPS" leanchecker --fresh -v MathProofs.HasseStarForest.OracleResidue
```

`modules.txt` is:

```text
MathProofs.HasseStarForest.IntervalStarHasse
MathProofs.HasseStarForest.IntervalStarConstruction
MathProofs.HasseStarForest.IntervalPrimeFilter
MathProofs.HasseStarForest.SelectableFlowMoments
MathProofs.HasseStarForest.OrderedStarVolume
MathProofs.HasseStarForest.SerialFlowConservation
MathProofs.HasseStarForest.IntervalStarOracleSize
MathProofs.HasseStarForest.IntervalFactorClique
MathProofs.HasseStarForest.FiniteFieldQuadrature
MathProofs.HasseStarForest.OrderedIntegral
MathProofs.HasseStarForest.Cut
MathProofs.HasseStarForest.SignedFilter
MathProofs.HasseStarForest.FiberedIntegral
MathProofs.HasseStarForest.OrderPolytope
MathProofs.HasseStarForest.ItemPolynomial
MathProofs.HasseStarForest.OraclePolytope
MathProofs.HasseStarForest.OracleResidue
```

The record's own checks are `bash research/reports/2026-11-29-hasse-star-forest-hardness/check.sh` from the repository root.
