# Strict balance inside designated antichains

This research handoff studies the one-third–two-thirds problem for designated antichains with sparse distinguishing outsiders. It does not settle the general conjecture.

- [Four-label result](balance-four-full-neutral.md): strict balance if every distinguishing outsider misses at most one label, with arbitrary neutral outsiders. The three-label obstruction concerns the designated pair requirement only.
- [Weighted perimeter results](balance-exchangeable-perimeter-sharp.md): ten labels for two exceptions on each side, seven for the asymmetric 2+1 case, and 2k+1 labels for k exceptions confined to one side. Sharpness claims for the larger thresholds are for the stated abstract exchangeability relaxation, not for all posets.
- [Poset-to-perimeter transfer](balance-sparse-outsider-perimeter.md) and [marked-gap comparison](balance-four-neutral-small-side.md) give the analytic arguments.

Lean checks the supporting finite/algebraic certificates, not all of the analytic and poset reductions. For local reproduction, run each Python and JavaScript replay in this directory and check each Lean file individually with Lean 4.34.1 and Mathlib. No priority claim.

- [Actual six-label threshold perimeter](balance-six-actual-census.md): no six-label obstruction through 13 elements; gives an unlimited-size four-omission-type condition, and an abstract certificate that endpoint product weights alone are inadequate. The unconditional actual threshold still lies between 6 and 10.
- [Regular omissions with a central neutral block](balance-regular-hammock.md): both orientations of a designated pair are at least 51/151 for five or more labels, improving to 9/25 for six or more under the stated regularity and exterior decomposition assumptions.

- [Sharp disjoint-omission threshold](balance-four-disjoint-full.md): four designated labels suffice with a strict explicit margin when distinct nonempty omission types are disjoint separately on each side, with no size cap and arbitrary neutral relations. [Three fail in an explicit seven-element example](balance-three-disjoint-counterexample.lean). This supersedes the earlier [five-label bound](balance-disjoint-omissions.md).
- [All-moment marked-gap inequality](balance-marked-gap-all-moments.md): strengthens the harmonic bound to all positive moments, improving the heavy-first threshold in the cap-two setting.

- [Exact thresholds by overlap budget](balance-overlap-thresholds.md): with at most zero, one, or two conflicts, the exact designated thresholds are four, five, and six respectively. The 11- and 15-element witnesses are Lean checked and independently replayed.

- [Overlapping ordered-gap comparisons](balance-split-six-ordered-gap-competition.md) tighten geometric necessary conditions for actual extension laws. [The unilateral pin bound](balance-unilateral-triple-pin-bound.md) gives a constant-margin central cross pair in its restricted split-six case. These do not settle unrestricted six or conflict budget three.
- [Unilateral canonical boundary pins](balance-unilateral-pin-third.md): strict pin bound `1/3−29β/120` and a mixed split-six theorem, including when the opposite sole-pair block has sufficiently small isolated-label pin. [Sharp limit as β tends to zero](balance-unilateral-pin-asymptotic.md): `1/9` (attained in a two-star family), with an explicit cutoff for pin below `1/6`. Lean checks the abstract algebra, not the full poset geometry. General split six is still open here.

- [A further mixed split-six regime](balance-unilateral-pin-medium.md): arbitrary neutral relations and arbitrary isolated-label pin on the sole-pair side when the other block's no-excursion probability is at least `2/7`. Exact 79-leaf certificate and supporting Lean; a 67-element exact example rules out a positive-correlation shortcut, not the balance conjecture. Separately, [a stretched-chain result](https://github.com/derekblair/math-proofs/blob/8035684fe2766ef1a13c147c0dbb0993d6534b10/research/reports/2026-11-29-compressed-jump-number/poset-chain-wide-gap-sharper.md) concerns exception-versus-chain comparisons rather than designated antichains.

- [Small baseline and private-cohort mixed split-six regimes](balance-mixed-high-M-and-private-cohorts.md): pin `<5/24` at `M≥2500` with arbitrary neutral relations, and `≤8/45` for private cohorts with common gates at any baseline. Exact replay and Lean arithmetic; the intermediate arbitrary case is open.
