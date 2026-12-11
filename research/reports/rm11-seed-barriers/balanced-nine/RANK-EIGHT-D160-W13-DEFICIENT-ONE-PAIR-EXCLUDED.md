# Every low-pair short side has full rank at thirteen corrections

At half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), the thirteen-correction case requires at least **21 full-rank** short spectral sides with at most one collapsed correction pair, and at least **29** in the spectral-XOR or deficient-line subcases. Here short means nine or ten sites, and full rank means spanning the seven-dimensional cut hyperplane. The whole endpoint and the overall bound are unchanged. This is an exact mathematical/census result, not a Lean proof.

The [geometric argument](RANK-EIGHT-D160-W13-DEFICIENT-LINE.md) shows that ten-site sides always have full rank and the only deficient nine-site sides have rank six. The [rank-dependent pair bound](RANK-EIGHT-D160-W13-RANKED-PAIR-SHELF.md) guarantees 21 or 29 of the short low-pair directions. It remains to make their rank explicit.

The [previous half-XOR replay](RANK-EIGHT-D160-W13-RANK-SIX-HALF-XOR-CLOSED.md) excludes that mode for every deficient size-nine chart with at most one collapsed pair. In zero-XOR mode, the earlier count-six rank obstruction is local and does not depend on the total budget; the other scalar candidates have 8, 10 or 12 local corrections. Under the signed affine maps preserving the zero-mode flag, this gives 12 classes and two occupied-pair possibilities each. Direct exact replays covered 19 of these 24 class/pair combinations. The remaining five are:

- centered weight 72 at counts 8, 10 and 12, with zero occupied paired positions;
- centered weights 72 and 84 at count 12, with one occupied paired position.

The one-occupied partitions have 28 and 22 possible centered-zero keys. The zero-occupied runs partition by two projected ordinary multiplicities in {0,1,2}, giving nine prefixes each. The sole unfinished prefix, count 8 and both multiplicities zero, was partitioned by three more ordinary multiplicities. Twenty-six of the 27 subprefixes finished directly. In the remaining all-zero prefix, at least one of the 31 later ordinary sites must be occupied because the local count is eight. Splitting on that first occupied site and its multiplicity 1 or 2 yields 62 disjoint shards. All 62, all 26 siblings, and all other registered shards are terminal with zero surviving opposite means. The audit verifies each exact manifest, every expected terminal bucket and all replacement coverage.

Thus neither mode admits a deficient short side with the stated pair cap. If deficient lines do exist among the spectral cuts, their three members must each have at least two correction pairs.

The full-rank replay is a separate open task. Its exploratory opposite-cut filter uses exact Fourier imbalance addition and subtraction. For a secondary direction with local imbalance u, the opposite imbalance v has abs(v) ≤ 9−abs(u). If the radical pair fixes that linear bit, the necessary occupancy intervals may be applied in the two halves separately. Implementation and independent interval controls are included; no new full-rank exclusion is claimed here.

The terminal archive unpacks next to the audit scripts in the rank-six checkpoint directory. Run `python3 rank-six-zero-final-audit.py` there, along with both signed orbit audits.
