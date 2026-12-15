# Clean width nine with actual pure-incoming pairing

Within a clean run of a reverse 2-degeneracy order of the auxiliary
graph M, each new high vertex consumes one live frontier edge from
each of two distinct older sources and emits two frontier edges.
Assume those two incoming edges are a designated pair: the two cubic
midpoints are adjacent in the original graph, centered at the new
high. This requirement is imposed at EVERY high added in the run,
and is not asserted for arbitrary run markings.

**Theorem.** For constant frontier width 9 in this convention, any
19-step run forces a simple C8 or C16 in the original graph. A
literal 18-step abstract history avoids both (and C4), so the bound
for these short cycles is sharp for the isolated clean-run model.
No unrestricted width-nine/ten claim, no cutoff at longer lengths,
no full Erdős–Gyárfás claim. Ordinary Lean checks the conditional
density arithmetic (Density9.lean), not the window certificate.

## Why the directed window works

Orient each history edge from older to newer. Start from the
isolated frontier sources, discarding old edges, as a subgraph of
the actual history. Every stored directed edge is paired at its
head in the genuine graph and its unique incoming mate really
exists there. In an auxiliary simple cycle of length t with k
chronological sinks (two incoming cycle edges), each sink may use
a direct pair shortcut, giving length -1 compared with subdivision.
Each mixed turn has exactly one incoming edge used and its omitted
mate edge is absent from the whole cycle, because it could only
occur as the second cycle edge at that vertex. There are t−2k
mixed turns, by counting incoming ends on the cycle. Each may use
its omitted mate midpoint to add one edge. These choices are
independent: removed centers are all distinct, the added mate
midpoints are all distinct since their actual head owns them,
none of those midpoints lies on the subdivided cycle, and the
two role classes are disjoint. Therefore every length in
[2t−k, 3t−2k] occurs as a simple cycle upstairs.

Examples: t=5 gives C8 precisely when k>=2, in this cycle.
For t=6 or 7, C16 occurs when k<=1 or <=2, respectively.
The exact search tests all t<=10 using this formula, which includes
t=4 (C8) and t=8 (C16), and t=9/10 shortening outcomes. It need not
claim all true paired-core short cycles arise from simple M cycles.
Indeed the packet's independent figure-eight exhibit has only
simple windows [5,7] and [9,13] yet still has a genuine simple C16
via a repeated high.

## How independent replay proves upper and lower bounds

The generator uses an oriented live-path graph quotient, retaining
edges on simple paths of length <=8 between live sources, then a
canonical colored directed graph key. This is only a discovery
algorithm. The independent checker does not trim or canonicalize.
All initial multiplicity partitions are represented by edgeless
rows. In each row, it tries every pair of distinct live sources.
For each pair the certificate gives either:
1. A directed subgraph embedding from a smaller-rank state into
   the actual one-step successor, preserving multiplicities and
   covering all its positive-stub sources; or
2. A sequence of distinct high vertices closing through the fresh
   vertex which the verifier uses to construct and directly check
   a literal simple C8 or C16 of midpoints and high vertices.

A represented vertex can have one stored incoming arc even though
its actual two incoming arcs are paired. The literal checker can
then use a phantom for the other incoming midpoint, attached only
to its high and to the stored mate. This phantom is justified by
the original assumption: an incoming arc in the oriented
embedding always came from a genuine insertion and owns a real
unique mate. Phantom vertices at distinct heads are assigned
different real midpoints (each midpoint belongs to one pair), nor
can they duplicate a tracked midpoint (which would have to
terminate at the same head and would already be stored). Verifier
checks all adjacent pairs and the wrap, and distinctness, not just
integer length. Extra ambient edges do not harm the cycle.

Decreasing ranks certify the finite upper bound without trusting
pruning or canonicalization. Any actual continuation gives an
allowed pair choice in its live-source representation; a literal
cycle ends the no-dyad branch, and otherwise the directed embedding
extends the induction. This holds even if the actual original
prefix retains additional edges. Last, literal.py rebuilds the
full untrimmed abstract 18-step history and exhaustively checks
absence of C4, C8 and C16; it also independently checks the strict
repeated-high figure-eight.

Exact receipt: 266,027 states, 30 initial partitions, 677,602
rank-decreasing embeddings, 1,260,927 literal C8 terminations,
and 2,794,905 literal C16 terminations. The max rank is 18.

## One conditional density consequence

If a putative minimum counterexample admits a reverse-degeneracy
order in which every clean run either has width <=8 or has width
9 with the actual pure-incoming convention, then each clean run
has length <=18 (use previous width-eight theorem). With d dirty
vertices, h+18<=19d since first/last vertices are dirty. As before,
d<=k+E+Delta=(3k+E)/2 and l-2h=l0+(k+E)/2, so h+18<=57(l-2h)
and 115n+18<=172l. This condition on the ordering/marking has not
been removed.

Replay: bash replay.sh, C++20 and Python3. It generates a transient
large (~114 MiB) certificate and checks the bound and literal
controls. Only source, digest, and small receipts are included.
Prior input: Ducoffe–Dumitru arXiv:2609.28594 Lemma 3.5, and
the separate paired-trail core criterion. No priority claim.

A separate result, SYNCHRONOUS.md, treats strictly layered synchronous
strands using only their underlying auxiliary graph. Every three
consecutive layers with at most 14 sites per layer force auxiliary
C4 or C8, and a literal three-layer nonforcing witness exists at 15
sites (SyncSharp.lean verifies its red/blue graph). It is not an
arbitrary asynchronous width theorem.
