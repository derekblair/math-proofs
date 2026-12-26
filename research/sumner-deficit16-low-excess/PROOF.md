# Exact low-excess deficit-16 certificate

This confirms every one of the 200,214 low positive incoming-excess
proof-residual words from the preceding deficit-16 lower-bound packet
at n=31 in a tournament on 59 vertices. The same normalized words are
certified at every n≥31 by adding incoming singletons, as detailed
below. The pure outward and order-15 inward cohorts are not included.
No unrestricted Sumner, historical priority or end-to-end Lean claim.

## Roster and exact overlap with the predecessor

Normalize the eligible center p by putting d=n−16 arcs inward. Reserve
one outward singleton. This leaves incoming excess e plus outward
spend t=14−e. At e=2..6 the preceding proof gave a residual of
200,214 rooted words. Our independent signed multiset generation uses
the following decomposition, with one row per e:
  
| e | t | outward forests | incoming forests | product |
|---:|---:|---:|---:|---:|
| 2 | 12 | 40,415 | 4 | 161,660 |
| 3 | 11 | 1,435 | 10 | 14,350 |
| 4 | 10 | 143 | 81 | 11,583 |
| 5 | 9 | 15 | 402 | 6,030 |
| 6 | 8 | 3 | 2,197 | 6,591 |

The outward forest generation constructs all rooted signed trees
as multisets of signed child trees. It emits only failures of the
older literal spine-refined outward finder for t=8..11, exactly
the same source and test as the predecessor. At t=12 the retained
grouped-weight predecessor used an unrefined outward finder. We
emit all literal unrefined failures at t=12. Its job bounds are
weakly larger branch-by-branch than the grouped test's: all leaf
refinements are identical and only the universal bounds at orders
8–10 differ (18/20/21 before improvement versus 17/19/20).
Hence every grouped failure is in the literal failure set, since
the same centered queue and choice of a directed outward arm are
tested. Their full roster sizes and failure counts agree. Thus
the equality of 40,415 establishes equality of these actual
outward failure sets, not only of totals.

The incoming generator independently constructs literal signed
rooted multisets by exact branch order. Remove order-two branches
and every order-sized universally embeddable oriented path. The
only path exceptions here are alternating paths of order 3, 5
and 7, recognized directly at all degree-two vertices. We join the
remaining inward forests, outward failures, reserved singleton,
and the signed inward unit fillers. Deduplicated outward signed
forest codes and independently checked full centered tree codes
distinguish the outputs. At n≥31 the normalized center is unique
by the degree sum of two distinct vertices. Here e≥2 gives at
most 13 outward jobs, below the at least 15 inward jobs. Thus
no reversal ambiguity at p or higher-degree overlap arises.
Their 200,214 rooted codes are distinct strict reversal classes.

## Exact centered-block certificates

The adaptive finder is the pinned order-27 proof's median
pattern/injection engine ported to n=31, d=15 and actual host
order 59. The verifier exhausts all median patterns of the block
length; each candidate pattern includes adjacent forward arcs
and is checked against all vertex permutations via independent
DP. For every tree it fixes a split L+h+R=59 *before* choosing
the compatible core embedding. For each exact median pattern,
it independently reconstructs an injection of a connected
subtree including p, checks every used arc, finds the actual
off-core components and attachment signs, and recomputes the
feedback deadlines directly from available central-neighbor
counts, branch size and guaranteed seats. A certificate succeeds
only when every exact pattern admits an appropriate injection
with the same exterior widths.

Specifically, an exterior lane of width W, with d' central
positions between the attachment and the lane and c suitable
neighbors in those central positions, guarantees at least
floor((W+d'+1)/2)−c suitable exterior positions. For a job of
order b with verified seat guarantee u, after earlier jobs
the prefix P through that job must satisfy
P≤floor((W+d'+1)/2)−c−u+b. These are exact integer
deadlines. Seats use the same pinned leaf and directed-spine
bounds as the preceding adaptive proofs. An unrooted branch
witness suffices because every one of its selected vertices
already has the correct attachment relation.

At larger n, to add r incoming leaves of p put 2r more seats
on the left of the same block and keep the right width. The
chosen core includes p and has at most five vertices. At
n=31 there are at least twelve incoming p singletons
(q≤3 inward nonsingletons), so there is an exterior incoming
singleton at p in each core certificate. Insert r more
identical jobs with the same old deadline after that job.
Left-lane deadlines increase by r; each new prefix is at
most the old prefix plus r. The right lane and consecutive
median patterns are unchanged. This proves stable transfer.

The exact arithmetic joins the certified rows to the pinned
partial lower bound:
4,988,417,100+200,214=4,988,617,314 at n≥31.
Only 545,626,220 high-inward and 2,340,535 pure-outward
raw proof residuals remain from that lower-bound packet
(547,966,755 in total). These are unresolved proof cases,
not counterexamples.

Replay regenerates the entire literal roster and model search.
An independently written Python checker enumerates all median
patterns of the displayed block widths by permutations, joins
every successful normalized receipt with its actual input,
and checks all model and host sizes. Precise per-width and
per-excess counts are in AUDIT.log. Large generated sources
are indexed by their exact hashes rather than checked in.

Pinned precedent: [order-27 proof and adaptive method](https://github.com/derekblair/math-proofs/blob/b53e30811167c036b42ec591a3de66dbe502528e/research/sumner-deficit15-order27-bridge/PROOF.md).

## Separate order-30, host-57 reduction

The same five raw low-positive-excess families can be independently
inflated using fourteen incoming jobs, rather than fifteen. The input
comparison checks that their canonical signed rooted branch lists agree
after deleting exactly one incoming singleton at `p`; it is a roster
comparison, not a downward embedding transfer. The order-30 solver is
called with the actual host size 57 and exhaustively reconstructs the
median patterns, width split and literal injections independently. The
same finite-model accounting is checked from scratch by the independent
receipt audit with its order-30 parameters.

At n=30 in these rows there is at least one outward branch besides the
reserved singleton, so the marked center has degree at least 16. A second
eligible center would have degree at least 15; these degrees sum to more
than 30, impossible for two vertices in a 30-vertex tree. At most 13
outward jobs are possible since e≥2 forces t≤12. Thus the opposite
polarity does not reach 14, and these distinct centered words are strict,
with no overlap with the higher cutoff. The finite lower bound from the
preceding packet increases by 200,214 to 4,988,617,311 at n=30. This does
not claim n=29, nor the e=0 or high-inward cohorts. A separate independent
proof treats the high-inward row; combinations with it must count the
disjoint rows only once.

Pinned input proof: [deficit-16 partial calculation and audited coverage](https://github.com/derekblair/math-proofs/blob/c145ec7dbb75762ce21b47c3921efd844714d8ab/research/sumner-deficit16-partial/AUDIT.md).
The archived `base.js` is byte-identical to that packet's `outward-old.js`.
