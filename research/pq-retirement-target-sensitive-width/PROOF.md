# A target-sensitive width lower bound for linear optional wrap budgets

Use the same static unary-wrap DAG and clean-atomic no-rollback model as
the width-frontier proof in PR #250. Let there be n canonical terminal
slots. Write tau for the minimum number of slots meeting every **nonempty**
full capability of a destination of a paid record. If there are no such
destinations, set tau=0. Every implementation supporting all independent
retirement orders must have protected width

    s >= ceil((n-tau)/2).

In particular W(n,s) >= max(0,n-2s), since tau is no larger than the
number of paid records. This lower bound can be stronger for a proposed
construction when many wrapped destinations overlap. It is additional
to, not a replacement for, the exponential bounded-union bound in #250.
The partition into pairs gives the exact no-wrap threshold ceil(n/2)
within this model. No general finite positive-wrap optimum is asserted.

## Proof

Let Z be a size-tau hitting set of the nonempty paid-target capabilities,
and let U be the surviving slots after omitting Z. For a seed with full
capability contained in U, every path from it to a terminal is free:
otherwise its first paid edge has a destination with a nonempty capability
reachable from the seed, including some slot in Z. So for all seeds
usable for U or any subset of U, the seed's full capability equals its
free-only terminal reachability.

The free edges form a directed forest (at most one incoming free edge,
no cycle). Free-only reachability sets of canonical terminals form a
laminar family: two sets intersect only if their seed vertices have a
common reachable canonical terminal, in which case the vertices are
comparable in the chain of free ancestors of that terminal. Intersect
each of those free sets with U; laminarity still holds.

The inclusion-minimal nonsingleton sets of the restricted laminar
family are disjoint. Omit one point from each, obtaining S⊆U with
|S|≥ceil(|U|/2). No nonsingleton restricted free set is contained in S:
it would contain a minimal nonsingleton and hence an omitted point.
Thus any seed usable for S reaches at most one slot. A valid quiescent
state forwarding all of S therefore needs at least |S| resident seeds.
There is a legal history reaching S (retire its complement), completing
the lower bound. This is independent of dynamic alias choices, since
the witness S defeats every usable seed in the fixed graph.

With no paid records the lower bound is ceil(n/2). Use disjoint
pairs (one singleton if odd), one seed per nonempty pair initially,
and free derivations to the pair's two canonical terminal seeds. A
retirement in a two-live pair atomically replaces its seed by the
surviving terminal; any other retirement simply erases one seed.
This meets the same width under every history.

Independent finite control: generate small directed acyclic unary
graphs, compute full and free reachability independently, brute-force
a minimum target hitting set, and check the constructed live subset
against every actual graph vertex. This is a structural count within
the stated graph model, not a security reduction, cryptographic
algorithm, or lower bound on arbitrary encodings or multi-source wraps.
