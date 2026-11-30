# The pure star is the unique order-14 obstruction at tournament order 25

**Computer-assisted theorem.** Every orientation of a 14-vertex tree other
than the all-out and all-in stars occurs in every 25-vertex tournament.
The two stars are one class up to global reversal; their universal
tournament order is exactly 26. This does not claim a classification for
any other tree order, nor does it establish publication priority.

The cyclic order-25 tournament has outdegree and indegree 12 at every
vertex. Both exclusions, including the reversal symmetry of this particular
host, compile in Lean in this packet. At order 26 the mean outdegree is
12.5, so a vertex of outdegree at least 13 supplies the out-star; reverse
arcs for the in-star. The other orientations embed at 26 by restriction to
a subtournament on 25 vertices.

## Disjoint complete corpus

Let the degree of an eligible leaf mean the number of arcs at its parent
opposed to the parent-to-leaf arc. Partition oriented trees by the maximum
of this statistic; it is invariant under isomorphism and global reversal.
Each displayed row is a whole sector (the pure star is in the first row).

| Maximum | Classes | Universal at 25 | Source |
|---|---:|---:|---|
| 0 or 1 | 1,775,627 | 1,775,626 | [low sector](../sumner-order14-host25-low-complete/README.md) |
| 2 | 2,320,706 | 2,320,706 | this packet |
| 3 | 934,541 | 934,541 | [strict three](../sumner-order14-host25-strict-three-complete/README.md) |
| at least 4 | 269,381 | 269,381 | [high sector](../sumner-order14-degree-four/PROOF.md) |
| total | 5,300,255 | 5,300,254 | [independent total](../sumner-order14-complete/PROOF.md) |

## Closing strict degree two

Generate all marked vertices with an outward marked leaf and two inward
branches, reversing the entire tree when necessary. Exact rooted signed
words and center/reversal normalization identify each orientation class:
canonical codes compare as exact integers, not probabilistic hashes. Reject
any raw instance with a larger eligible opposite degree before counting it.
The checked census has 4,526,055 raw forms, of which 1,031,511 are rejected
raw forms, and yields exactly 2,320,706 distinct strict-two classes.

The two runners independently enumerate the same full canonical stream.
Only certification is sharded, over disjoint half-open ordinals
[0,1,160,353) and [1,160,353,2,320,706). Their blocks partition these
intervals with no omitted or repeated ordinal; the final roster lists all
literal misses. On fresh replay no saved checkpoint is read.

The inherited [branch bounds and spine method](../sumner-order14-complete/PRIOR.md)
certify 2,173,552. On the remaining 147,154 cases, a [fixed connected-core
and contiguous median block](../sumner-order14-complete/CORE-PROOF.md)
of order at most six certifies another 147,132. For every successful fixed
certificate, an independent checker rechecks the literal core injection,
outside components and their integer deadlines, over an independently
generated exact ordered tournament model set. This accounts for 1,012,198
tree/model checks. No discarded search history is relied on.

The exact remainder consists of 22 distinct literal canonical codes. Both
their strict degree and recomputed key are checked after decoding. Actual
median feedback and the independently checked [rotation-Hall
capacity](../sumner-order14-host25-strict-three-complete/ROTATION-HALL.md)
certify 19 at widths through six (1,415 checked tree/model pairs).
The same argument certifies the last three, codes 1899654735552,
1848650741440 and 1848651790016, with the first seven positions as core
block and the remaining 18 on the right. The two exact enumerators agree
on the entire 1,343-model set. All 4,029 remaining tree/model checks pass.
The fixed, adaptive, and direct sets are joined with no unclassified key.

The proofs for the other three degree sectors and their complete replays
are linked above; this packet is the last missing sector, not a substitute
for those proofs. The actual feedback and branch unavoidability arguments
are mathematical dependencies, not assumptions that a search miss is an
obstruction. [Lean embeds the original oriented tree from sufficient
composition hypotheses](../sumner-actual-tree-deadlines/README.md); here
Lean checks the two star obstructions and stated arithmetic, not the
census, numerical certificates, or complete classification end to end.

Replay with Node v24.22.3 and the repository Lean/Mathlib environment:
run `sh replay.sh`. It rebuilds both clean shards, compares their exact
outputs, redoes both adaptive checks, checks a separate literal partition,
and compiles the Lean star certificates. The split text files reconstruct
one ordinary auditable JavaScript source before replay.
