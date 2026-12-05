# The positive-inward deficit-18 sector at order 26, actual host49

Let p be a designated vertex of an oriented tree on 26 vertices,
with exactly eight incoming branches and a genuine outgoing singleton
reserve. Assume its incoming excess is positive, meaning that some
branch attached by an arc into p has order larger than one. Then the
tree embeds into every 49-vertex tournament. This is only the stated
positive sector. It does not assert order26 deficit18 zero-excess,
unrestricted order26, the general Sumner theorem, or Lean verification.

## Disjoint cases independent of the new capacity

The previous proof and exact classifier in PREVIOUS-PROOF.md and
PREVIOUS-classify.py reduce 794 admissible incoming partitions to
762 direct compatible predecessor replacements, 29 original
protected-score cases with largest branch size <=16, two explicit
small packing exceptions (eight B3, or two B9 plus six singleton
leaves), and exactly one remaining B17 partition. The two exceptions
use the bundled B9/15 nonpure and six-seat partition capsule
(0, 1, or 2 pure order-nine stars handled by its separate switching
proof). The direct replacements use only the independent order26
deficit17 predecessor. The protected-score cases are actual host49,
not a smaller-host extrapolation. Every surviving rootless
component is embedded entirely in a sign-compatible seat pool or
repaired by the indicated protected-score argument. This proof
rests on the exact prior scoped capsule and is not a separate claim
of novelty for every partition.

## Exact final B17 bridge and ambient reserve check

In the B17 case the rest is exactly seven singleton incoming leaves
and the single outgoing reserve: 17+7+1+1=26. Given any actual
49-tournament, if it has a terminal sink z remove exactly z from
the working tournament. A terminal sink is unique. Thus Q is 48
or 49, and every working vertex retains its original indegree.
Let m be maximum working indegree; m>=24 by averaging for both Q.
Every working vertex is an ambient nonsink (because the actual
terminal sink was removed, if one existed).

If m<=31, use precisely the already verified b=17,e'=16,r'=1 case
of the protected-score argument. In LEGACY-LOW the mode starts at
Q=48, tests m from max(24,floor(Q/2)) through min(U(17,l),32)-1,
and if the genuine conditional cap U(17,l)<=m use direct embedding
instead. The exact checked order17 connected-core stage contains
118,780 marked shells, no remainder. This is not an assertion
that the earlier low-score source tested any m>=32.
The working pivot is an eligible score a>=24 and keeps the actual
B17 attachment root inside its predecessor pool. At most 17
images of B17 consume its predecessor seats, leaving ≥7.

The low-score repair **does not reserve the omitted sink in
advance**. Working minimum outgoing degree is Q-1-m, while the
ambient minimum is 48-m (the extra terminal is a successor of every
working vertex if Q=48). The fixed code surplus 31-m at b=17 is
based on this *ambient* degree; it may legally use the sink in a
repair. Independently the source trim budget T=Q-2-m restricts the
number of newly placed branch images outside the initial predecessor
core: even if every such image consumes a working successor of p,
its at least Q-1-m working successors still have an unused seat.
Thus the delayed reserve can always be placed in a working successor;
there is no duplication between the removed terminal and reserve leaf.
If the whole B17 already fits directly in predecessors, no repair
consumes any successor and either compatible ambient reserve is fine.

If m>=32 choose a maximal working pivot p and any one of its ambient
successors as the outgoing reserve. Its whole predecessor pool is
disjoint from that successor and contains an induced tournament on
32 vertices. The order17/host32 theorem fits the full B17 there,
and any of its seats points into p so the actual branch root
makes the correct arc. The chosen pivot keeps m-17>=15 further
predecessors, so all seven original incoming leaves fit. This proof
does not impose a score restriction beyond choosing an ambient
nonsink among the working vertices.

The previous exact signed census counts 120,227,537,405 new strict
positive reversal classes after the known 29,260,854,917 classes
through deficit17. Thus these two scoped conclusions together give
149,488,392,322 distinct qualifying reversal classes by that census,
not an exhaustive count of all embeddings. Zero-excess weight
ledgers are rooted words (a different counting universe); do not
add them to those reversal-class counts.

## Pinned dependencies and replay
The scoped earlier packet, its B9 packet, and the source-only
order17 theorem have exact hashes below. The top source packet
contains complete order17 signed reasoning and per-stratum deep
replay; its smaller-cap chain does not depend on this D18 bridge.
The inherited legacy low-score controls are separately embedded
here to recheck the actual 49-host states, including b17 at m<=31.
Run bash replay.sh for source integrity and exact classifier.
Run bash replay.sh --legacy for numeric+root-containing core replay.
No external accounts or network are needed for these controls.
