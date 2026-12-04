# Linear-time spacing test for a supplied Euler tour

The fixed-tour criterion in [EULER-TOUR.md](EULER-TOUR.md) has a quadratic
explicit-pair encoding. It can instead be decided in O(t) time and space,
where t is the number of core visits in the supplied tour, the core vertices
are indexed, and positions and r fit in machine words. The bound includes
finding a marking, not searching for a different tour or deciding clique
factors in unrestricted graphs. It applies to compact subdivision lengths:
positions come from prefix sums, without expanding all subdivision vertices.
Outputting an explicit partition additionally takes time proportional to
the number of graph vertices.

## Compression

Let x_i mean visit i is kept. Same-vertex exclusion uses a sequential
at-most-one chain: for each occurrence after the first, let p indicate that
a preceding occurrence has been kept. Require (not p or not x_i), and
use two binary implications to propagate p and x_i to the next prefix
variable. A legal marking extends by assigning the actual prefix ORs;
conversely, two true visits of one vertex would violate the exclusion.

Unfold the circular visit list twice, adding the total word length to
positions in the second copy and reusing each original literal. For original
visit i, the forward window consists of subsequent distinct visit occurrences
strictly less than r positions ahead, stopping before i's copy. Two pointers
advance monotonically through this list: each visit copy enters and exits at
most once. A queue with two stacks represents the window. At each push
allocate a fresh aggregate q, adding binary implications from q to the
pushed visit literal and to the previous top aggregate, if any. The top
aggregate thus implies every visit literal present in its stack. A popped
entry restores the old aggregate; a transfer reverses the back stack into
an empty front stack, assigning fresh aggregates on each push. The persistent
clauses remain valid even after an aggregate is no longer on the queue.

For each nonempty stack at query i, add the clause x_i or q_top. If x_i
is false this forces all visit literals in the window true, precisely the
required forward pair conditions. Conversely, a legal marking extends to
all aggregate variables by setting each to the AND of its historical stack's
visit literals. This satisfies every propagation implication and all query
clauses. An unordered pair meets the original distance criterion exactly
when at least one of its forward arcs is short; visiting all original
i covers both possible directions. Thus the compression preserves the
set of solutions on the original literals, not merely satisfiability.

There are fewer than 2t arrivals and each transfers at most once. Including
the sequential chains and query clauses gives at most 6t variables and
13t clauses. Linear-time SCC-based 2-SAT solves the resulting instance;
any label with no kept visit is filled in as in the quadratic proof.
There is no hidden list of the quadratic pairs.

This uses standard primitives (a sequential at-most-one encoding and
[Two-Stacks sliding aggregation](https://hirzels.com/martin/papers/arxiv20-daba.pdf)).
The claim is a linear algorithm for **this identified sufficient condition**,
versus its literal all-pairs baseline, not a literature-priority claim for
these primitives or for arbitrary graph-power clique factorization.

## Replay

`python3 linear_marking.py` cross-checks 15,000 circular instances against
the explicit-pair solver and verifies 3,313 resulting partitions on their
literal graphs. A dense 120,000-visit stress instance generates 599,993
variables and 1,319,974 clauses and is rejected by the compressed formula.
The replay is not a Lean verification.
