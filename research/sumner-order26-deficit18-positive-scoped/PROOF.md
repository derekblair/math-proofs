# Order 26, deficit 18: all incoming-positive partitions except one high-score mode

Fix a marked leaf parent p with 8 incoming branches and a distinguished real
outgoing singleton, in an oriented tree on 26 vertices. This covers positive
inward excess e (at least one incoming branch has order >1). Every such tree
embeds in every tournament on 49 vertices, except for the still-open proof
obligation below. "Except" means uncertified, not a counterexample.

## Exact size-partition split

Put D=8+e, and r=25−D. Replace all incoming branches at p by D p-inleaves,
keeping its entire outgoing forest. The resulting same-order tree has a
leaf parent with ≥9 opposite arcs. The independently verified actual-host49
deficit-17 theorem therefore embeds it, giving D compatible predecessor
seats at the particular p image. Repack all branches in largest-first
order using the genuine rootless size bounds C (each accepted branch uses
its actual order seats, not its capacity) and fill singleton leaves last.
Any root image in the pool points to p, so no prescribed root result is
needed to repack.

There are 794 admissible nonsingleton size lists over e=1..16: they arise
from unordered partitions of e into at most eight parts, adding one to each
and then padding with singletons. Of these, 762 already fit in the D
seats from the deficit-17 transfer. Of the 32 overflows, all but two have
largest b and D−8 in the existing verified host49 protected-score table.
See exact classifier; every other nonsingleton branch can be embedded in
no more than six compatible seats, with D−b≥7, and all ordinary singletons
are postponed. The same protected-score proof depends on b, D, r, r' and
retained-core trim budgets, not the count of original incoming branches:
after placing b at most b predecessors are consumed, so at least D−b≥7
remain and at most their actual branch mass is subsequently used.

The maximal protected cases for b≤16 were already included in the
pinned D17 actual-host49 score and core source. The earlier numerical
program also included the sole B17 state, but only for working maximum
indegree m≤31. It cannot license an omitted high-score range. At b=17
necessarily e=16 and only the outward reserve remains.

The two other overflowing lists at e=16 are eight B3 branches and two B9
branches with six singleton leaves. A 49-tournament always has a nonsink
of indegree ≥24: if no sink, average indegree is 24; otherwise remove the
sink and use unchanged average indegree 23.5 on the remaining 48. Any
24-compatible pool seats the eight B3s by four six-vertex blocks each
partitioned into two transitive triples (the checker verifies all labeled
six-vertex tournaments). Any two B9s pack into 24 by the exact non-pure
B9/15 theorem and signed-pure-star switching in the companion capsule.
Six left positions after the two B9s seat the singleton leaves. The
nonsink p provides its outgoing reserve in both cases.

## Sole B17 mode, exact known ports and still-open region

Let T be the working host after deleting an actual terminal sink if there
is one; Q=48 or 49 and m=max indegree in T. Every original indegree of a
working vertex equals its working indegree, whether or not a sink was
deleted. For m≤31 the original score and actual connected-core proof
carries over with same state (b,e')=(17,16). At m≥40 the entire B17
fits directly in a maximal pivot's predecessor pool: combine the integral
Dross–Havet few-leaf bound and conditional degree-7/8 refinements, with
the Ai–Lian bi/non-bi bound max(32,64−2ℓ), and the known small leaf bounds.
For ℓ=2..16 these give the safe array
17,18,28,30,31,32,34,36,37,39,40,38,36,34,32.
Each host degree m≥24 always leaves enough S seats for seven remaining
incoming leaves, and p is chosen nonsink in the ambient host.

New cap32 at ℓ7: the weighted Dross–Havet certificate from #249 gives
n+ℓ−1+floor((n+ℓ−2−W)/2), with its exact antidirected special calculation.
For n17, ell7 and a directed path x→y→z, W≥3: if maximum length is ≥3
immediate; otherwise x starts a longest directed path, so x is a source.
If its outdegree≥2 the first up-edge weight is 2, and if outdegree one x
is an underlying leaf so J(x)≥1. The cap is 23+floor((22−3)/2)=32.
For antidirected orientations the two root minima sum to 20; unless
both equal 10, one is ≤9 and the result follows. Exact minima from the
star formulas in #249 give f=32−3s+ℓ_s, where s counts sinks and ℓ_s is
their underlying leaf count. Thus only (s,ℓ_s)=(8,2) and (9,5) need checks.
They are each other's reversals and the finite driver processes the
1,297 underlying skeletons supporting those choices, using rootless
proper-cap direct and actual-width adaptive median checks at host32.
1,090 direct, 190/9/8 adaptive at h4/5/6, 1,777 model checks, no residue.
No self-use of a B17/32 cap.

The remaining B17 range is therefore a genuine bounded frontier:
32≤m≤39 with leaf-conditioned cap >m. Some exact score/geometry
subcases further reduce it, but not asserted in this standalone package.
Zero-inward excess is a different forest problem, not certified here.
No unrestricted order26 or Lean-level theorem is claimed.

## Sources and replay

The D17 order26 theorem and its legacy protected-score data are in
Peter-Sumner-D17-N26-Full.tar.gz (c552bc1442e7588836880a738386d770bfaf7a1b91e47f4022ffba0b35364483,
nested POSITIVE directory). These are independent valid predecessor
proofs; none relies on this D18 packet. The published weighted Dross–Havet
argument is in [PR249](https://github.com/derekblair/math-proofs/pull/249),
and the many-leaf input is [Ai–Lian](https://arxiv.org/abs/2608.11667).
The B9/15 exact capsule is included unchanged
(9a7cfca71361d52e19a6a741032aae75dfb6040723dd458612e2c06582ebb390).
Run classifier for the finite split and anti32.js for the ℓ7 signed kernel
(current capacity at most31 for order16; no assumed order16 cap30).

