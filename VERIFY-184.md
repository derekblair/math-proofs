# PR #184 · Majority-order balance and adjacent maximizers

**PASS.** The exchange inequality, width-two adjacency theorem and nine-element counterexample in [PR #184](https://github.com/derekblair/math-proofs/pull/184) are unconditional at their stated scope. The only hypotheses are the stated finite order, the distinctness and incomparability conditions for the swap, and, where applicable, a strict total majority order, a pair to compare and the width bound. No probability estimate, enumeration certificate or conjecture is assumed.

[Paper](preprints/majority-chord/paper.pdf) · [Source](preprints/majority-chord/paper.tex) · [Proof map](lean/docs/majority-chord.md) · [Main theorem](lean/MathProofs/MajorityChord.lean) · [Audit](lean/MajorityChordAudit.lean) · [Original statement](research/reports/2026-11-29-majority-chord/balance-critical-chord.md)

## Scope and provenance

The original head `7d11b769aaa6bf1af810b875cad8f3645726bd9f` supplied the written exchange argument, arithmetic lemmas and concrete counts. The original programs defined their own searches. A proof relating every search output to the uniform sample of linear extensions, the general exchange proof and the localization theorem were missing. There was no mirrored paper.

First merge `35d1de33860d7fdd6099af94c43fa61c9fea1673` brought in master `d6621b1b7d4b7cec9604f5d27c483cf2ab87bdef` through #140. The 13 original dossier files remain byte-identical, with tree `661c1982b7523bb407a34e894d5706834fa19dd3`. The original statement has SHA-256 `82c4f7a8f8f247427526b8676e30c842568da6cb2eef5ea4aaf4d05bef40cbf9`. The final additions preserve all entries and imports in master, adding two lines to `CONTENTS.md` and three to `lean/Mathproofs.lean`.

The verified Lean snapshot is `a91610d7bf24d1828dceb16cce3d1e4a833e52b0`. The paper and proof map are at `6f5c70ea0b7cb40259ff78db3710d5a41babf400`. This receipt is separate. The Lean files did not change after the clean build.

## Obligations and discharge

| Obligation | Checked statement or argument |
|---|---|
| Uniform labelled extensions | `extensions` filters a finset of all permutations by all strict comparisons. `mem_extensions` gives precisely a full, duplicate-free listing that respects the relation. `generate_nonempty` chooses a minimal remaining element using well-foundedness. `total_pos` establishes a positive denominator, even for the empty poset. `votes_add` and `complementary` split the uniform measure on any two distinct labels. |
| Strict majority | `Majority.wins` checks every oriented pair in a listing. This rules out ties and cycles. `Majority.respects` shows why every strict precedence must run forward. `minority` takes the minimum of the two votes. `adjacent_iff` identifies maximization in counts with maximization of the rational balance, comparing against all distinct pairs. |
| Failed swaps | For incomparable $x,y$ with $y<_L x$, `exchange_iff` proves both directions of the predecessor-or-successor obstruction. `Blocked.backward` and `Blocked.witness` give the orientation and the incomparable witness. `exchange_twice` and `sum_exchange` justify reindexing. |
| Quantitative exchange | For any third label $z$, `exchange_probability` proves $2p(y,x)\le p(z,x)+p(y,z)+\Pr(B_{xy}\setminus\{y<_L z<_L x\})$. Here $p(u,v)$ means the probability that $u$ precedes $v$. `loss_le` and `chord_bound` give the bound with all failed backward swaps. `Critical.defect_zero` and `critical_shorter` remove the error for critical pairs. This requires no majority hypothesis. |
| Localization | `shortest_exists` accepts any pair reaching a threshold. Applying it to a maximum from `Majority.best` supplies the case of every threshold up to that maximum. For each intermediate label, `Shortest.antichain` and `.obstruction` force a three-element antichain, a noncritical oriented pair and a strictly positive deficit bounded by the sharpened loss. At width at most three `.middle_chain` puts all intervening labels in a chain. |
| Adjacency and loss bound | `adjacent_of_guard` suffices when every majority-oriented triple forming an antichain has critical endpoints. `Six.guard` checks an example with 42 extensions. `width_two` and `headline` require only width at most two and a strict majority list on at least two labels. This lower limit is necessary for the existence of a pair. For a cap of $B$ failed backward swaps per majority-oriented incomparable pair, `logarithmic_bound` proves $2N(\delta-A)\le B\lceil\log_2(n-1)\rceil$, where $A$ is the adjacent optimum and $\delta$ the global optimum. |
| Exact finite examples | `mem_generate` and `generate_nodup` prove completeness, legality and no duplication. `extensions_eq`, `votes_eq` and the other counting lemmas connect the recursion to all permutations. Kernel reduction verifies every vote entry. `Obstruction` requires a strict poset, strict majority, exact total, unique oriented maximizer, adjacent upper bound and attainment, a strict gap and an adjacent optimum above one third. `Nine.maxima` and `Ten.maxima` give both rational optima with explicit attainment. `Nine.failure` and `Ten.failure` negate `HasAdjacentMax`. |
| Threshold transfer | `adjacent_transfer` takes the intervening chain and the integer gap bound. For a real threshold $t$ put $T=\lceil Nt\rceil$. The gap assumption of Theorem 5 gives $Np(z,b)+2T<Np(z,a)+N+2$, hence at most $Np(z,a)+N+1$ by integrality. `AutonomousThree.adjacent_third` proves the width-at-most-three result for an autonomous triple with just the relation $a<_P c$. Internal counts and the external comparison bound follow by actual bijections and an injection. |

### Exact control data

| Quantity | Nine | Ten |
|---|---|---|
| Strict predecessor masks | `[0,1,0,0,3,0,59,13,123]` | `[16,0,17,23,0,16,2,95,223,114]` |
| Majority order | `[0,3,2,1,5,4,6,7,8]` | `[4,1,0,5,2,6,3,7,9,8]` |
| Width and sample size | 4 and 566 | 3 and 347 |
| Consecutive reverse counts | `[159,253,278,280,143,0,266,160]` | `[113,124,91,171,166,81,0,149,106]` |
| Unique maximizer and balance | $(2,5)$ at $282/566$ | $(5,6)$ at $172/347$ |
| Best consecutive pair | $(1,5)$ at $280/566$ | $(5,2)$ at $171/347$ |
| Middle label, failed swaps, sharpened loss | 1, 60, 30 | 2, 60, 35 |

An independent calculation tested all $9!$ and $10!$ rank permutations against the mask relations. It matched all 181 vote entries, both strict majorities, the unique maxima, adjacent counts, antichain and chain-cover widths and both swap counts. A further $6!$ check matched the criticality example. These checks use separately written code and supply no input axioms.

**Boundaries.** Failure at the maximum leaves the consecutive one-third question open. Both witnesses clear one third. No unrestricted balance theorem or priority claim is made. The [width-three census](research/reports/2026-11-29-majority-chord/balance-majority-width-three.md) asserting minimality through size nine and the [infinite ladder argument](research/reports/2026-11-29-majority-chord/balance-adjacent-module.md) are separate research claims outside the PR headline. This verification covers the ten-label witness and autonomous triple. It does not certify the census or the ladder injection.

## Clean build and replay

The final Lean run on bakkie was 15 December 2026 23:55:49 UTC to 15 December 2026 23:58:32 UTC. Each Lean and paper build used `flock` on `/tmp/math-lean-build.lock` and a free-space gate of 100 GiB. The minimum recorded availability for the final run and both renders was 1,635,192,602,624 bytes.

* Lean via elan at `leanprover/lean4:v4.35.0`, compiler `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. All nine dependency checkouts matched `lean/lake-manifest.json` and were clean on tracked files. Mathlib was `56a005855ea17e0b0958f73ec801ae140b0a1679`.
* A fresh source archive and empty output directory isolated this proof from previous builds. `LEAN_PATH` included only the fresh output and eight precompiled dependency library directories. The unused Cli checkout had no compiled library. Each component used `lean -R . --trust=0 -DwarningAsError=true -o <fresh-output> <source>` in dependency order. No fetched scripts or hooks ran.
* The scope comprised the 11-module library, its separate audit and the four original standalone Lean files. For the standalone checks, the hyphenated file was copied unchanged to `CriticalChordCertificate.lean`. The repository-wide umbrella was checked for import preservation and forbidden tokens. No full repository rebuild or hosted CI result is claimed.
* The scan covered all 17 changed Lean files and the pinned lakefile. Zero whole-word matches for `sorry`, `admit` or `native_decide`. The negative control `leanchecker -v MathProofs.MajorityChord.Missing` failed with the expected missing-module message. `leanchecker -v MathProofs.MajorityChord` succeeded and listed exactly the 11 compiled modules. All four standalone replays succeeded as well.
* The explicit prints cover all named theorem statements. The audit traverses every compiled constant in the specified modules, including generated helpers, and collects transitive axiom dependencies. A separate traversal with the same checks selected the four standalone module names. Imported dependencies and audit drivers are excluded from the declaration totals.

| Scope | Modules | Declarations | Theorem declarations | Named prints | Distinct axioms | Nonstandard |
|---|---:|---:|---:|---:|---:|---:|
| Integrated library | 11 | 402 | 329 | 88 | 3 | 0 |
| Original standalone files | 4 | 45 | 17 | 15 | 3 | 0 |
| Total | 15 | 447 | 346 | 103 | 3 | 0 |

The union is exactly `propext`, `Classical.choice` and `Quot.sound`. No new axiom is declared.

## Paper

Two fresh directories containing only the identical source were compiled with Tectonic 0.17.0, `SOURCE_DATE_EPOCH=1797292800`, `--only-cached` and `--untrusted`. The outputs and committed PDF agree byte for byte. Both passed `qpdf --check`. The paper has 4 pages and 59,024 bytes. All 14 fonts are embedded. The TeX logs contain no overfull or underfull boxes, missing characters or unresolved references.

* PDF SHA-256 `2873e64ab435d5575482cc4bdfe79a882c11acc64a46f04b11665971b2bb217f`
* TeX SHA-256 `67424e102aa6f62ae07bf37982c0ef4074b9aedd47d3dc08b16da07e2f1cc272`

## Replay and axiom transcript

```text
'MajorityChord.Inc.symm' does not depend on any axioms
'MajorityChord.Listing.ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Listing.atIndex' depends on axioms: [propext]
'MajorityChord.mem_extensions' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Majority.minority_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.minority_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.votes_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.votes_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Majority.no_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Majority.respects' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.generate_nodup' depends on axioms: [propext, Quot.sound]
'MajorityChord.legal_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.mem_generate' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.extensions_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.size_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.filter_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.votes_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.finListing' depends on axioms: [propext, Quot.sound]
'MajorityChord.exchange_twice' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.exchange_idx' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Listing.exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Blocked.backward' does not depend on any axioms
'MajorityChord.Blocked.witness' does not depend on any axioms
'MajorityChord.Critical.unblocked' does not depend on any axioms
'MajorityChord.exchange_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.loss_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Critical.defect_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.sum_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.exchange_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.chord_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.critical_shorter' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.shortest_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Majority.best' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Shortest.local_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Shortest.antichain' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Shortest.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Shortest.middle_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.adjacent_of_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.width_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.halve' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.logarithmic_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.generate_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.total_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.share_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.complementary' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.exchange_probability' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.adjacent_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.adjacent_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.AutonomousThree.reorder' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.AutonomousThree.swap_ab' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.AutonomousThree.swap_bc' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.AutonomousThree.thirds' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.AutonomousThree.gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.AutonomousThree.adjacent_third' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Obstruction.global_max' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Obstruction.not_adjacent_max' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Obstruction.above_third' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.defect_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.loss_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Six.strict' depends on axioms: [propext]
'MajorityChord.Six.width' depends on axioms: [propext]
'MajorityChord.Six.two_plus_two' depends on axioms: [propext]
'MajorityChord.Six.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Six.majority' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Six.guard' depends on axioms: [propext]
'MajorityChord.Six.adjacent_max' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Nine.strict' depends on axioms: [propext]
'MajorityChord.Nine.width' depends on axioms: [propext]
'MajorityChord.Nine.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Nine.counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Nine.majority' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Nine.adjacent_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Nine.swap_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Nine.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Nine.failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Ten.strict' depends on axioms: [propext]
'MajorityChord.Ten.width' depends on axioms: [propext]
'MajorityChord.Ten.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Ten.counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Ten.majority' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Ten.adjacent_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Ten.swap_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Ten.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Ten.failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Obstruction.exact_maxima' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Nine.maxima' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityChord.Ten.maxima' depends on axioms: [propext, Classical.choice, Quot.sound]
MathProofs.MajorityChord.Basic declarations=44 theorems=23
MathProofs.MajorityChord.Enumeration declarations=27 theorems=19
MathProofs.MajorityChord.Exchange declarations=113 theorems=108
MathProofs.MajorityChord.Localization declarations=49 theorems=42
MathProofs.MajorityChord.Probability declarations=16 theorems=14
MathProofs.MajorityChord.Module declarations=38 theorems=32
MathProofs.MajorityChord.Obstruction declarations=28 theorems=18
MathProofs.MajorityChord.Six declarations=19 theorems=17
MathProofs.MajorityChord.Nine declarations=30 theorems=25
MathProofs.MajorityChord.Ten declarations=30 theorems=25
MathProofs.MajorityChord declarations=8 theorems=6
MODULES=11 DECLARATIONS=402 THEOREMS=329
AXIOMS=3 [Classical.choice, propext, Quot.sound] NONSTANDARD=0
replaying MathProofs.MajorityChord
replaying MathProofs.MajorityChord.Ten
replaying MathProofs.MajorityChord.Nine
replaying MathProofs.MajorityChord.Six
replaying MathProofs.MajorityChord.Obstruction
replaying MathProofs.MajorityChord.Module
replaying MathProofs.MajorityChord.Probability
replaying MathProofs.MajorityChord.Localization
replaying MathProofs.MajorityChord.Exchange
replaying MathProofs.MajorityChord.Enumeration
replaying MathProofs.MajorityChord.Basic
'adjModuleCDF' depends on axioms: [propext, Classical.choice, Quot.sound]
'adjModuleChainTransfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'ladderCounts' depends on axioms: [propext, Classical.choice, Quot.sound]
replaying AdjacentModuleCDF
'BalanceMajorityNine.count' depends on axioms: [propext]
'BalanceMajorityNine.strictMajority' depends on axioms: [propext]
'BalanceMajorityNine.adjacencyExact' depends on axioms: [propext]
'BalanceMajorityNine.farExact' depends on axioms: [propext]
replaying BalanceMajorityNine
'BalanceMajorityWidthThree.strictPoset' depends on axioms: [propext]
'BalanceMajorityWidthThree.widthThree' depends on axioms: [propext]
'BalanceMajorityWidthThree.count' depends on axioms: [propext]
'BalanceMajorityWidthThree.strictMajority' depends on axioms: [propext]
'BalanceMajorityWidthThree.adjacencyExact' depends on axioms: [propext]
'BalanceMajorityWidthThree.farExact' depends on axioms: [propext]
replaying BalanceMajorityWidthThree
'CriticalChordCertificate.normalize' depends on axioms: [propext, Classical.choice, Quot.sound]
'CriticalChordCertificate.shorter' depends on axioms: [propext, Quot.sound]
replaying CriticalChordCertificate
AdjacentModuleCDF declarations=4 theorems=4
BalanceMajorityNine declarations=17 theorems=4
BalanceMajorityWidthThree declarations=21 theorems=6
CriticalChordCertificate declarations=3 theorems=3
MODULES=4 DECLARATIONS=45 THEOREMS=17
AXIOMS=3 [Quot.sound, Classical.choice, propext] NONSTANDARD=0
```
