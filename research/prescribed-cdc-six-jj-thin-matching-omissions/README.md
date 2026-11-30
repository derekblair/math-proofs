# All-thin J/J with matching omissions: complete exact exclusion

This is a finite case of the robust six-mark tree problem, not the full result. At each end of a single common Helly edge, the two exterior arms each support five marks and are thin in their own five-mark palette (no complete vertical or horizontal line). The unordered omitted pair is the same at both ends. The five-mark catalogue and cut envelopes are separately verified dependencies. A robust real counterexample not already absorbed by a pure-pair period has actual thin arm profiles covered by this catalogue; the new calculation rules out this matching-omissions case.

## Opposite-arm pairing

Call the omitted marks x,y. In both physical ends, let A,C be the arms omitting x and B,D those omitting y. Fix the first fork orientation L(A) xor R(B). The second fork can be ordinary or globally swapped by tau (exchange B and C while preserving stem A); call this choice t. The underlying old palette sigma exchanges A and C while preserving B. Because R = tau L and sigma = L⁻¹ tau L, the matching equation is exactly

    A xor sigma^t C = sigma (B xor sigma^t D).

This is a pointwise load equality. At y the left side must vanish, since both B and D omit y; at x the right side must vanish because both A and C omit x. Thus we can pair arms **across** the central edge, conditioning on identical appropriate raw private-mark loads. After that, both sides vary only on the four marks other than x,y. Their XOR total is zero when t=0, and B when t=1: all original arm loads have XOR A and sigma A=C. Three coordinates determine the fourth, so each difference set is a 64-bit bitmap. To permute the four common labels one must restore the fourth with the correct affine total, separately for each orientation. The code checks both orientation options without mixing them. The ordinary Lean file verifies the coordinate equality for both orientations.

## Conservative stencils and cuts

The original profile pool after all orientations has 298,615 distinct color/upper-singleton-cap rows. A row can be replaced by another only if the new color bitmap is a subset and its cut cap is higher, i.e. every old possibility is coordinatewise bounded by a new possibility. Both tests are monotone through forks and through the conditional difference relation, so any robust original failure would still survive in the selected lower/higher representation. Keep 24,505 rows, from which choosing the first arm up to the common-label S4 leaves 1,140. The opposite arm may have any of its 24,505 orientations relative to that first one.

The full graph's singleton cut for y depends only on A and C; at each end their sibling arm's cap is the empty-label cap (0,1). The singleton cut for x likewise depends only on B and D. We filter incompatible cut caps before generating the code sets. The combined cut for {x,y} is exactly expressible in these four private caps and provides the final necessary condition. Retain every oriented cap pair differing after this reduction. The program does not identify robustness with these three necessary screens, nor with feasibility of an upper cap. It proves matching even for the resulting relaxed candidates.

There are 15,222,957 paired joins passing their first singleton screen. Discard any paired code with **both** bitmaps full: every opposite pair has a nonempty difference code in each orientation, checked across the whole pool of non-full pairs. (Indeed a supported mark in every genuine nonmono arm can get old B, which sigma fixes.) The remaining distinct relative-rotation-normalized signatures number 42,318. Apply the full relative S4 and the output sigma to the other side: 317,897 distinct signatures. The final grouped count is 13,452,765,246 cap-compatible ordered pairs among these nontrivial cases. All have nonempty intersection in a common orientation.

The default search uses a popcount-pigeonhole gate: if either pair of bitmap sizes sums to more than 64 they cannot be disjoint, so it is sufficient to loop through the sparse popcount buckets for failures. The count of cap-compatible pairs is computed separately from cap multiplicities without relying on this skip. An optional unbucketed checker scans the whole same Cartesian collection, checking both bitmap intersections directly; do not infer its result until it has finished.

## Replay and controls

Run `./replay.sh /path/to/verified/profiles.txt` with GNU C++20, Python 3 and Lean 4.27. Add `BRUTE=1` to include the slower unbucketed terminal scan. The catalogue SHA-256 must be `93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3`. The supplied artifact is source-only.

The independent Python control computes all literal six-mark fork colors on 1,300 fixtures, independently computes both opposite-pair sets and verifies the affine permutation reconstruction on an arbitrary common-label ordering. It checks 942 matches and 358 disjoint pairs. Lean verifies the local recoding identities and the monotonicity of color and cut stencils. It does not implement the catalogue or terminal search independently.

This excludes only matching omissions for the four-thin common edge. Omission intersection sizes one and zero are not covered, nor are longer common cores or the full six-mark problem.
