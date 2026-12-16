# Reciprocal omissions: exact complete branch exclusion

Local six-mark marked-tree flow calculation for precisely one common edge. At its two ends use two proper five-support arms. Here the two V-only rich arms omit different marks x,y; the companion on the x-omitting side omits y, and conversely. The computation allows either thin or V-only companions but excludes H-type arms everywhere. It uses the preceding normalized five-mark catalogue and its cut envelopes as given (expected SHA-256 below). A *physical* profile or match here means one of the actual array of load values used in the catalogue rows, not a claim that every compatible cut-cap label is jointly physically attained. Capped cut data are conservative upper bounds, so every robust original object passes their test.

## Exact two-anchored-line test

Normalize the common stem to A=01, and keep each V-only rich arm in the left position of its local fork. Choose one complete old-A line (constant old high) in that arm. In the first orientation it becomes a B-direction fibre at the output: low is constant and high ranges over all even vectors with a prescribed bit at the missing mark. The second orientation is obtained by tau, which fixes A and exchanges B,C. The other endpoint's two orientations are treated independently.

If we use B at both ends, the fibres intersect exactly when their low anchors agree. The two prescribed high bits lie at distinct marks, so an arbitrary choice of them extends to an even high vector by assigning a third mark. Applying tau globally gives the identical criterion for C/C. Thus an endpoint's 32-bit full low image is enough for these orientations.

For B/C on the two endpoints, the even-direction sum spans exactly the load differences with the required two scalar identities. This follows by decomposing each coordinate in the B,C basis: the B coefficient on the x-omitted end must vanish at x and the C coefficient of the y-omitted end at y; each total coefficient is even because the overall difference has total zero. At x the left V arm is absent and the right companion is absent, so the B/C scalar test is that the old high bit of the left companion agrees with the high bit of the right V anchor. The symmetric equation holds at y. These two tests are independent because they draw on disjoint arm choices. Applying tau globally covers C/B. The low image and the two scalar option sets thus give an **exact** test for restricting both V arms to their complete lines.

A high bit is constantly 1 on a rooted branch exactly when it forks into a monochromatic arm of that marked color and a branch without that mark. For the necessity, the parent high formula for independent choices is v_left xor p_right xor v_right. Constancy implies both terms constant; under tau closure both children then have constant high 0 and constant lows, and those lows differ. Inducting via the same argument, high constantly 0 forces an entirely monochromatic or entirely absent branch, with its low being 1 or 0 respectively. This is a structural interpretation of narrow scalar exceptions, not needed by the census code.

Under reciprocal omissions, the endpoint cut masks {x},{y},{x,y} depend only on the singleton cut caps of the two arms. For any actual choice of cut side, child cut contributions add, or one pays an extra stem edge and uses the reverse pair; clip at 4. Testing existence of independent cap choices for each of three masks is a safe necessary screen, not equivalence with full robustness.

## Census and precise scope

The 3,012 companion and 5,867 V-line descriptors form 434,404 end cohorts, grouped under 95,434 color keys. There are 188,706,835,216 ordered pairs. Of these, 304,314 fail the complete-line test, and 124,596 in 11,064 color-group pairs survive the three upper-cut screens.

A specific strict-line failure pair, using local missing marks 0 (rich) and 1 (companion) at each end before mirroring the second end, is

    low 0x00030333, companion option 3, rich option 1, caps (8,10,13)
    low 0x44c8c800, companion option 2, rich option 2, caps (5,8,10)

The options are bit sets (1 means {0}, 2 means {1}, 3 means both). The two end cohorts expand to respectively 168 and 3 distinct three-tuples of full physical load bitmap, 31-mask cut upper envelope and six-bit anchor projection. All 504 ordered pairs pass conservative cut tests across all 31 masks and match in full physical color space. In fact every one matches already by the six-bit test that retains only one side's known complete lines and uses the other full endpoint. The independent Python checker starts from the emitted *arm* loads and caps, verifies literal failure of the strict test, reconstructs the forks by explicit six-tuples, and verifies the one-line gate and full intersections.

## Complete one-line lift of all strict-line misses

For every remaining cohort, replay all possible arm combinations respecting its exact projected color key and conservative singleton cut caps. Each end generates a pair of 64-bit code sets (and may retain its full upper caps). In its own local coordinates x=0, y=1, the first set describes the output of its known V lines in one orientation, projected to (low[0..4], high at x); every point in one such code's high fibre is physically attainable. The second set describes the full endpoint in both orientations, projected to (low[0..4], high at y), then mirrors the missing marks 0 and 1 for matching with the other endpoint. For a fixed right twig (q,w), the raw right palette has low q xor w and high w. The two projections are calculated independently by distribution of XOR over the two actual child load sets; no surrogate profile or cardinality criterion is used.

It is enough if either endpoint's first set intersects the other's second set. A common code extends to a full physical match by saturation on the complete-line side, with the opposite load chosen as the witness. The program tries this test for every exact projected pair on the 124,596 ordered residual cap cohorts, comprising 6,228 distinct end cohorts and 787,199 distinct endpoint route-and-cut signatures. All 1,280,091,276 expanded pairs pass. No additional full cut screen and no physical fallback are required globally, although the 504-pair control above exercises the latter.

An independent direct packed-vector checker recomputes the code lifts without the six-color palette table, and omits duplicate full cut envelopes after the first screen. It tests the same implication at the coarser signature granularity. The common first-stage cohort validator and input catalogue remain dependencies for both checks.

**Scope:** this excludes the reciprocal distributed-VV case (both companion arms omit the other V arm's missing mark). It is not an exclusion for exactly one such omission, for cases with no V arms, for longer common subtrees, or for the full six-mark conjecture. The proof uses an exhaustive exact checking program and separate ordinary Lean algebra lemmas, not a fully kernel-checked closure theorem.

## Reproduction

    ./replay.sh /path/to/verified/profiles.txt

Expect catalogue SHA-256 `93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3`. The source-only packet does not include previously generated catalogue data. GNU C++20, Python 3 and Lean 4.27 are used. Lean verifies the even-parity extension and recoding bits in `ReciprocalBits.lean` and the saturation/tau matching reduction in `VLineProjection.lean`; it does not independently certify the whole C++ catalogue enumeration.
