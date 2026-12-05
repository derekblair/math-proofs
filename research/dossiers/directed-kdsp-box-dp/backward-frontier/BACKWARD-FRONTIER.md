# Directed k-DSP with bounded simultaneous backwards crossings
Scope: strictly positive arc weights, exact shortest-path supports,
and a supplied vertex order and width budget (or the recognized
signed-alignment promise below). This is not an unrestricted
linear-in-k exponent, not a priority claim, and not a Lean proof.

## Exact conditional decision, with paths
The input is a weighted digraph with the k pairs, a total order of
its vertices and integer b>=0. An arc is backwards if its tail is
later than its head. The decision is whether a disjoint shortest-path
tuple exists with **at most b selected backwards arcs crossing any
one prefix cut**. The number of distinct backwards arcs used over
the whole tuple may be arbitrarily large. Output the paths on YES.
A NO is a NO for this bounded-width question only. If an unconstrained
witness exists but all witnesses violate b, the algorithm returns NO
to the bounded-width question. If one knows independently that a
witness of width <=b exists whenever any witness exists, then the
algorithm solves the original decision question. Without a prescribed
or efficiently derived order this promise is vacuous: a known tuple
itself can be ordered forwards, but finding it is the task.

Precompute each exact terminal-shortest digraph D_i. These are DAGs:
distance from s_i increases strictly on its arcs. A pair s_i=t_i
reserves that vertex and has only the zero-arc path; compute distances
in the original graph before deleting forbidden vertices from other
supports. If two different pairs require the same vertex as a terminal,
reject immediately. In a multigraph for decision and vertex witnesses
one can drop dominated parallel arcs and keep one minimum-weight copy. The signed recognition can omit a zero-arc label from its distance constraints and crossing budget, while the sweep still reserves its terminal.

For any prefix L, the forward crossing count minus backwards crossing
count of path i is 1[s_i in L]-1[t_i in L], by cancellation on the path.
Thus a width-b solution has at most k+2b total crossing witness arcs
at every cut. The sweep state stores only the identities of those
selected crossing arcs, with labels.

When processing v, choose either no incident selected arcs (nonterminal),
one incoming and one outgoing arc of a common label (nonterminal), or the
correct single arc of the prescribed label (a nontrivial endpoint). All
chosen arcs must be in their exact label support. The subset to processed
vertices must equal precisely the current state entries incident on v.
Delete those entries and insert chosen arcs to not-yet-processed vertices.
Reject any state exceeding total k+2b or backwards b. Take the empty
state initially and finally. Multiple histories yielding the same cut
state have identical possible continuations: every processed incidence
constraint has been settled, and every edge incident on both sides is
recorded. There is **no connectivity partition** to retain. Globally, the
chosen arcs for a given label meet the degree conditions of that path;
any extra component would be a directed cycle, impossible in D_i. Paths
are vertex-disjoint because a vertex chooses at most one label. Conversely,
any bounded-width tuple supplies legal local choices throughout. Standard
predecessors recover selected arcs and their actual per-label paths.

At most (1+km)^(k+2b) states per cut, using m as the arc count. Each
vertex has polynomially many local choices, regardless of exponent.
After simplifying parallels the bound is n^{O(k+b)} with polynomial
space per cut-state record. For rational weights and tolerances encoded with total input bit length L, clearing a common denominator needs at most polynomially many bits in L. Distances, offsets, additions, and comparisons therefore use polynomial time in the input bit length per arithmetic operation; the stated exponent counts graph-size dependence and carries a polynomial bit-length factor. For a supplied order, a polynomial preprocessing
certificate can upper bound b without a witness: for each cut and each
D_i, longest-path DP with indicator weights for backwards crossing arcs
gives the maximum over all its individual shortest paths. Summing these
maxima for the cut and taking the maximum over cuts bounds every
tuple; a cheaper alternative counts all backwards arcs in the union.

## Automatically derived order under a signed-offset promise
Supply nonnegative tolerances Delta_i. On the vertices of D_i let
pi_i(v)=dist(s_i,v), and delta_i>0 be its smallest arc weight.
(An unreachable pair is an immediate original NO.) Look for signs
eps_i in {+1,-1}, offsets theta_i and one scalar h(v) such that

    |h(v) - (eps_i*pi_i(v)+theta_i)| <= Delta_i     (v in D_i).

Enumerate signs. For fixed signs the intervals at v have a common
point exactly when every lower endpoint is at most every upper endpoint:
for each pair i,j supporting v, impose

    theta_i-theta_j <= eps_j*pi_j(v)-eps_i*pi_i(v)+Delta_i+Delta_j.

Use Bellman-Ford on the k difference-constraint variables; if feasible,
take h(v) as the largest lower endpoint. Non-supported vertices have
arbitrary h. This recognition takes 2^k times polynomially many exact
comparisons and additions; inferring a satisfactory tolerance vector
is not asserted. If no sign pattern works, the class was not certified,
not an original NO.

Sort by h, ties arbitrary. For a prefix cut use any scalar x between
the maximal h on its left and minimal h on its right, possibly equal.
Set phi_i=eps_i*pi_i+theta_i. A crossing arc's endpoint interval in
phi_i meets [x-Delta_i,x+Delta_i]. Otherwise its endpoints would both
lie strictly on the same side of the cut by the inequalities. Along a
path these intervals follow one another in monotone order, each length
at least delta_i; at most two are not entirely within the band and
still touch it, and the entirely contained intervals have disjoint
interiors. Thus every path uses at most 2+floor(2 Delta_i/delta_i)
crossing arcs at every cut. The same sweep, with a total crossing
budget summed over labels, is an unconditional original decision
and witness algorithm **on recognized inputs**, in
n^{O(k+sum_i Delta_i/delta_i)}. No division of real weights is needed
by the recognizer; an integer bound for the quotient can be obtained
by comparisons with integer multiples, capped by the maximum relevant
arc count. In particular if the sum is O(k), this is n^{O(k)}.

## Exact cyclic examples and checks
Two rails have private gates a_i,b_i at level 2i (0<=i<=N).
Between adjacent gate levels add a shared hub h_i and separate private
alternatives p_i,q_i, each at level 2i+1. The forward route through
either h_i or p_i goes from a_i to a_(i+1); the backwards route through
either h_i or q_i goes from b_(i+1) to b_i. These are all arcs.
Pairs are a_0 to a_N and b_N to b_0. Unit weights imply exactly
these monotone supports; each arc is in an exact shortest support.
The N hubs form one strongly connected set: two-step routes go
from each hub to the next via an a gate, and back via a b gate.
Take disjoint private alternatives, or any choices not using a hub
twice. The physical-level order has simultaneous backwards width 1
for every witness, yet every witness uses 2N backwards arcs in total.
The unit case has exact signed alignment by layer level.

For the perturbed instance, assign weight 2N to every arc except
an arc out of a b gate, which has weight 2N+1. Intended lengths
are 4N^2 and 4N^2+N. A nonmonotone route uses at least 2N+2 arcs,
cost at least 4N^2+4N, so the supports are unchanged. Physical level
times 2N is aligned with tolerances (0,N), signs (+,-), offsets
(0,4N^2). On consecutive hubs the two potential changes have absolute
sizes 4N and 4N+1, so **no** sign choice gives exact (zero slack)
alignment when N>=2. This demonstrates a genuinely approximate
recognition example, not a claim that prior algorithms cannot solve it.

Run `python3 replay.py`: 1,120 exact random positive-integer graph
differentials compare the sweep's width-b answer for b=0,1,2,3 against
exhaustive path-tuple enumeration, and validate returned walks.
The recognized signed subfamily (639 controls) is separately compared
against exhaustive unconstrained decision. Six unit and five perturbed
rails are checked through 100 stages. Four further controls cover zero-arc pairs, coincident terminals, and the necessity of computing distances before excluding reserved vertices. Exact predicates use integer
weights/offsets; the proof covers real weights with exact additions and
comparisons. The code is a reference checker, not a highly optimized solver.

## Baseline and limits
[Cao–Qi–Wang, §11](https://arxiv.org/html/2611.34013v1#S11)
establish fixed-k polynomial time for directed positive-weight k-DSP
and ask for smaller exponents. The scoped result here supplements the
general n^{O(k²)} paper argument in
[math-proofs draft #131](https://github.com/derekblair/math-proofs/pull/131).
In contrast to bounding the number of backward arcs crossed in total,
or deleting a small feedback vertex set from the whole support union,
this budget counts only simultaneously crossing arcs on a selected tuple.
The rail has vertex-disjoint directed cycles on widely separated
stages (two neighboring hubs and their a,b gates), so a feedback vertex
set of the union also grows with N. The rail may have other tractable
structure; it separates these parameters, not runtimes. The restricted exponent can be smaller than the earlier general guarantee on inputs satisfying the recognition condition; no tight best-known bound is asserted for every overlap of these restricted classes. No general
method of finding a useful order or reducing the unrestricted exponent
to O(k) is proved here.
