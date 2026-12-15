# Exact clean-strand widths seven and eight

A frontier evolution is a simple graph history. Start with w live
stubs at arbitrary sources, and in each step consume one live stub
at each of two different sources, join those two sources to a fresh
vertex, and install two new live stubs at the fresh vertex. On a
clean 2-in/2-out interval of a reverse 2-degeneracy order this is the
literal history of the auxiliary graph M: every frontier edge is a
live stub whose source is the earlier endpoint. One may discard all
old edges at the start and retain only its live sources. This gives
a subgraph of the original history and cannot create cycles. The
multiset of initial source multiplicities is an arbitrary integer
partition of w, all of which are certified.

**Theorem.** In the absence of C4 and C8 in M, width seven has at
most thirteen clean steps and width eight at most fifteen. These
bounds are sharp for the abstract frontier evolution. Thus a clean
run of fourteen at w=7 or sixteen at w=8 forces C8 or C16 in the
original graph by the auxiliary doubling lift. There is no
assumption on triangle pairings, pair mark orientation, or
possible dyadic lengths above 16 in the original graph.

## Candidate generation (not trusted by the verifier)

At a state, enumerate every pair of distinct live sources. A
forbidden new cycle must contain the fresh vertex, so it occurs
exactly when the old graph has a simple path of length two or
six between the chosen sources. Retain all live vertices and
precisely the edges lying on any simple path of length at most
six between distinct live sources. This is an exact reduction
for future short-path tests: each block traversed entirely in
the old graph by a future simple path has endpoints among the
old live vertices (no new attachments arise at old dead
vertices), has length at most six, and is simple. Thus every
future old block is retained in its entirety. Labels of states
are identified up to colored graph isomorphism (color is stub
count), using refinement and individualization. A longest
continuation integer is computed by DFS with recursion-stack
checking.

## Independent certificate, sufficient for the theorem

The proof checker does NOT implement canonicalization, live
path trimming, or the generator's old-path cycle test. Each
certificate state is an explicit finite simple graph, stub
counts, and an integer rank. All root multiplicity partitions
are represented by empty graphs of rank at most the stated
bound. In every state the checker tries every available pair
of different live sources. It inserts the actual fresh vertex
in a neighbor-list graph and directly tests for simple C4 and
C8 through that vertex. If absent, the row must supply an
injective map from the vertices of a strictly lower-ranked
state into the fresh graph. The map sends every certified
edge to an actual edge, preserves stub counts and covers all
positive-stub vertices in the fresh graph. It need not be
surjective on dead vertices or preserve any absent edges.

Ranks certify bounded continuations by a decreasing-rank
induction. This also proves soundness of using a subgraph:
when the actual prefix contains a certified state and exactly
the corresponding live sources, every actual pair choice is
a certified pair choice. A cycle detected in the state is
a cycle in the ambient prefix. Otherwise the embedding
extends across the fresh vertex and composes with the mapped
lower-ranked state, preserving every live source. Starting
with an edgeless copy of the initial frontier applies even if
the actual prefix already contains extra edges. Thus no
hypothesis about correctness of the generator's trimming or
isomorphism procedure is needed for the certified upper bounds.
The sharp lower controls replay literal insertion sequences in
full untrimmed graphs.

| w | states | roots | moves with embedded child | moves closed by an actual cycle | max |
|---|---|---|---|---|---|
| 7 | 24,309 | 15 | 45,647 | 219,070 | 13 |
| 8 | 330,375 | 22 | 693,288 | 4,206,049 | 15 |

There is a conditional linear consequence in the general
high/cubic notation. Let a putative minimal counterexample
admit a reverse 2-degeneracy order of all h=|H| whose clean
runs have width at most eight. Let k=l1 count private
incidence, E=sum_H(d_G-4), and Delta=2h-e(M). Then k=2Delta+E
and the number d of dirty vertices is at most k+E+Delta
(the union of non-degree-four and short earlier-neighbor sets).
Since both ends of a nonempty order are dirty, at most d-1
clean runs exist. All have length at most 15 (combine with
previous width-six result, or add inert singleton stubs to
embed a smaller-width run in width eight). Consequently
h<=16d-15<=24(k+E)-15<=48(l-2h)-15, using
l-2h=l0+(k+E)/2. Rearranging gives 145l>=97n+15.
This asserts neither that the prescribed order exists globally
nor that every bounded k forces a dyadic cycle. Width nine not
certified in this packet.

## Replay

Run bash replay.sh with a compiler supporting C++20. The source
generator emits two transient certificates (~45 MiB total scale);
the independent verifier audits them and the literal untrimmed
witnesses. Only source and small receipts are included. The
digests bind the exact generated corpus. Ordinary Lean checks the
two conditional density rearrangements in Density78.lean; it does
not verify transition generation or certificate replay.
Prior input: Ducoffe–Dumitru, arXiv:2609.28594, Lemma 3.5
(https://arxiv.org/html/2609.28594v1).

With every clean width at most seven the sharp cap 13 similarly gives
85n+13 ≤ 127l. Neither rearrangement applies if the relevant order
has wider clean runs.
