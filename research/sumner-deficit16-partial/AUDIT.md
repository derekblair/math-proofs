# A scoped deficit-16 partial calculation

This packet concerns oriented trees of order n admitting a leaf whose
parent has at least n−16 arcs opposite its attaching arc, counted up to
global reversal. The host has order 2n−3. It gives exact lower bounds
on covered classes, not a completed deficit-16 theorem. The embedding
geometry uses the existing written median-order and branch-atlas proofs;
the finite replays are exact, not Lean-formalized. No priority claim.

## Coverage audit

Normalize the eligible center with d=n−16 incoming jobs and one reserved
outgoing singleton. Incoming excess e and additional outward spend sum
to fourteen. Branch shape counts from the Euler transform are signed
rooted counts. The following unresolved *upper bounds* are on separate
raw word sets: e=0, e=2..6 after removal of structural words, and e=14
with one incoming branch of order 15 in the conservative leaf window.
The other cases are covered. Outward spend≤7 always passes the outward
test; spend 13 with positive e has e=1 and is structural. The finite
order corrections are subtracted from total coverage pessimistically,
so we need not assume any of the misses have distinct unrooted images.
The earlier family (minimum deficit 15) is already covered and is added
only after the strict-word counts have been corrected.

At stable orders at least 4,988,417,100 / 5,536,584,069 are covered.
The order 30 lower bound is 4,988,417,097 / 5,536,584,066; the order 29
lower bound is 4,888,405,760 / 5,536,584,033. No order-28 proof is
asserted here. The structural count 2,322,512,160 is a separate statistic
within strict raw words, not a quantity added to the lower bound; it
may overlap the successful median witnesses.

For q≤d−7 nonsingleton incoming jobs, collapsing a qualifying branch
adds one incoming singleton, so there are at least eight such equivalent
singleton leaves in the predecessor. The predecessor's certificate
uses a core of width ≤8 containing its center, or a directed path
through it (having at most one incoming singleton along the path).
Thus at least one of the interchangeable leaves is an exterior left
job. Replacing it with the universally order-b branch leaves its
surplus/offset unchanged and raises every later width demand by exactly
2(b−1), the amount by which the left lane is enlarged. In the only
degree-sum equality case (n=29,b=2), the predecessor at n=28 is a
double star of two adjacent degree-14 centers with 13 dominant arcs
and one minority outgoing/incoming leaf each. The common edge is
dominant at both because the minority edge is a leaf. Its two rooted
forms are interchanged by a tree anti-isomorphism: interchange the
centers and reverse the correspondence of their majority/minority
leaves. Reversing the host and its median order, and then applying
that anti-isomorphism, restores the prescribed marked center and
preserves the predecessor width form. This is not an inference of a
smaller-host certificate from an unmodified larger-host result.

For q≥d−6, e≥7 and outward spend≤7, so the centered inward queue and
the exact outward replay cover the structural tail. The incoming
partition control covers all admissible partitions of e≤14 into
branches of order at most 14 at d=13. At larger d one appends singleton
jobs; the only newly admitted q=14 pattern has fourteen order-two
nonsingletons and zero surplus at every job, and is immediate. At a
directed outward arm of k vertices beyond p, all new left jobs have
order at most 14−k. Serving them first is safe since
δ(b)+ceil(k/2)≤13 and the d+e original incoming vertices still remain.
The pinned feedback inequalities then decouple the outward tests
from the incoming forest. The last exception (one b15 branch) uses the
separate leaf-dependent bounds; its 27-seat pure stars are treated
by the quantified pinned fallback, not by an invalid rootless bound.

The order-14 outward weighted program identifies copies only after
recording their order, number of attached leaves, seat surplus, and
recursive list of positive children. Negative children affect order and
leaf counts but cannot occur in a directed outward path from the root;
the certified left-lane bound handles them without retained orientation.
The highest order branch can occur only alone in its spend row and is
classified when generated, rather than double counted later. The
weighted result accounts for every forest count separately. For outward
spends 8..11 take the sharper exact failure bounds from the older
literal spine-refined replay; at spend 12 use the weighted replay.
These alternate bounds need not reject the same literal forests:
taking the minimum count is enough for the upper bound on misses.

The finite inventory and signed rooted/reversal branch counts have
separate exact controls. Replaying the exceptional census recovers
the predecessor order-27 strict total 850,786,101, including the
14 slot deletions, 6 higher overlaps and 15 duplicate words; the
cutoffs for deficit 16 use the correct finite corrections rather
than the stable total.

## Remaining bottleneck

At stable orders, the certified upper bound on unproved raw words is
548,166,969. It splits into 545,626,220 in the inward order-15 leaf-6–12
window, 2,340,535 in the pure outward row, and 200,214 in the remaining
low incoming-excess rows. These are *proof residuals*, not counterexamples.
The unrooted branch atlas sufficient to close the largest item at 28
seats contains 20,599,520 reversal classes, verified separately by
equivariant tree dissymmetry. Closing that component would not by itself
resolve the outward or other low-excess residuals. Order 29 has the
larger 27-seat window.

Run `sh replay.sh` with Node, sha256sum and a writable TMPDIR. The
weighted and literal scans are finite and larger than the arithmetic
controls. The manifest checks source and complete reference output.

## Pinned prerequisites

The chronological predecessor chain is linked by the
[deficit-15 order-27 bridge](https://github.com/derekblair/math-proofs/blob/b53e30811167c036b42ec591a3de66dbe502528e/research/sumner-deficit15-order27-bridge/PROOF.md),
[order-28 bridge](https://github.com/derekblair/math-proofs/blob/7d4b385a19d9f9b119aefa481d83468abeed7986/research/sumner-deficit15-order28-bridge/PROOF.md),
and [stable result](https://github.com/derekblair/math-proofs/blob/49a5cb863cc3137616f661b63523f6143db20a4f/research/sumner-deficit15-stable-complete/PROOF.md).
The refinements at branch orders 8–10 use the directed-spine atlas
reported in the order-27 bridge; the accompanying small-branch
atlas script reproduces those three local caps. Orders 11–13 use the
pinned high-inward deficit-13 and deficit-14 proofs linked in the bridge,
order 14 uses the complete 26-seat theorem. The raw branch caps in
order 1–14 are 1,2,4,6,8,10,15,17,19,20,22,23,24,26.
The leaf-sensitive individual bounds use
[Dross–Havet](https://arxiv.org/html/1812.05167)
and the oriented path/three-leaf results cited in those predecessors.

For reference, the exact directed-arm inequalities underlying both
outward scans are as follows. An outward path of k+1 vertices
beginning at p is consecutive in a median order. Let N_L and N_R be
the orders of attached left and right jobs; a left lane of width
2N_L−1 and right lane of width 2N_R−1+k exactly exhaust the host
outside the path. With prefix P and b+δ guaranteed seats for a
current job, the sufficient width at distance j from its lane is
2P+2δ+j−1. Median feedback in the block with j intermediate core
positions leaves at least b+δ suitable unused exterior positions
after excluding those j positions and all earlier jobs. At depth i
the right distance is k−i, so the inequality becomes
2P+2δ−i≤2N_R. Decreasing order of 2δ−i minimizes the maximum
deadline demand by an adjacent exchange. On the left i is instead
the distance itself; δ+ceil(i/2)≤N_L−P suffices.
