# Balanced partition optimal through two shared slots

## Model and exact scope

Consider the fixed finite acyclic unary-wrap retirement graph.
A seed's literal capability is the set of canonical slot keys it
can reach. A destination has at most one incoming free arc;
every other arc costs one immutable unary wrap. The API must
support every independent order of retirement by one online strategy, with at most s
resident seeds at any quiescent cut. Each later seed is reachable
from a previous resident. Enrollment and routing metadata are
authenticated; enrollment is clean and trusted, metadata is
nonsecret, and retirement erases atomically without rollback,
later secret issuer, or multi-source unlock. The ordinary API
returns an authorized object key only. This is a combinatorial
resource theorem and not a claim about a real KEM, a deployment,
or any argument outside this graph model.

The actual initial cover uses exactly s seeds u_i. Each has a
nonempty private block P_i, whose slots occur in that seed's
capability and in no other initial capability. There are at
most TWO multiply covered slots. Within this class, the optimal
paid count at peak s is exactly

    (s-r) f(b) + r f(b+1),  b=floor(n/s), r=n mod s,
    f(1)=0 and f(m)=(m-2)(2^(m-1)-1) for m>=2.

The attaining option uses s disjoint balanced blocks. In particular,
at n=12 and s=3 no scheme with this initial-cover condition can
beat 42 wraps. This does not settle an initial cover with three
shared slots, one without private slots in every lane, or one
with fewer than s initial seeds.

## Two prior local facts (exact games, not projected capabilities)

The two earlier receipts are the alias-robust peak-one count
(archive SHA-256
74b7326494743b9e37702c9d8262c577f88a015959e0a6d477414524aaa5ad71)
and the single-overlap game
(archive SHA-256
95b5ad86e9cccab97a816cf472dcafa0de53e102300fa51e63a3006a1b35f7e5).
We state the relevant facts explicitly.

The minimum paid count of a one-seed lifetime over m independent
slots is f(m). For any accessible family of nonempty labels with
a specified single-deletion policy, if all sinks are singletons
and every slot in each label can reach its singleton through the
declared moves, the general exact cost is E_policy-V_policy+1.
For its lower bound, use a selected graph D which is the union
of all witnessed route paths of the online strategy; choose
consistent seeds for each history prefix. Include same-capability
paths from singleton witnesses to their canonical terminal.
Then the stronger structural estimate is

    |E(D)| - |V(D)| + 1 >= E_policy - V_policy + 1.

Indeed, each route for unit deletion uses only its starting and
ending label. Let h_T count weak same-label components in D.
Each contains a witnessed history state, so supplies at least one
distinct crossing for each successor label. Internal arcs total
at least sum_T(|V_T|-h_T). Hence |E(D)|-|V(D)|+1 is at least
1+sum_T(out(T)-1)h_T, which is at least the stated policy value:
h_T>=1, all nonsinks have out(T)>=1, and each singleton sink
has h_T=1 after terminal consolidation. Every D vertex is reached
from the selected initial seed u and u has no incoming edge in D.
The free subgraph is a forest. If it has c free components,
the exact selected paid count is

    paid(D) = |E(D)| - |V(D)| + 1 + (c-1).

This version exhibits the surplus charge for missing free parents.

Second, whenever all s private blocks are still nonempty at a cut
and there is exactly one live shared slot z, some owner's current
seed can win its *literal* one-seed retirement game on its current
private block plus z. This includes a sole owner. With private
blocks nonempty, each block necessarily consumes exactly one
resident and its future residents remain descendants of that
block's initial root. If no owner won its local game, sequentially
play each owner's finite losing strategy with other private
blocks fixed. Either a losing action retires z, in which case
the same local failing continuation really can be requested
while other blocks stay nonempty, or the owner must eventually
abandon z with nonempty private set. Retiring its final private
slot while holding z is never a losing move: derive canonical z.
Once abandoned, z cannot return to that still nonempty private
lane. Thus all possible owners would be defeated, contradicting
global availability. This argument remains valid when a slot
was formerly shared but now has only one owner.

## Hall step, then the only nontrivial failure of Hall

Suppose both shared slots x,y exist; the easier scopes were handled
by the preceding facts. Say i is good for X subset of {x,y} when
u_i can derive a seed with LITERAL capability P_i union X from which
the full one-seed local lifetime is winning. Initial routes to
this seed are allowed; there is no projection of an actually
held capability. Every lane is good for empty X by retiring both
shared slots globally first and then holding all other private
blocks fixed nonempty. By actually retiring y (respectively x)
and applying the single-overlap fact, there is at least one good
owner for x (respectively y). A descendant capable of winning
implies goodness of the original root, by reachability.

If distinct good owners for x,y can be chosen, or if any lane is
good for {x,y}, assign all slots to disjoint blocks accordingly.
The associated literal one-seed counts add: selected paths leading
to nonempty states only charge destinations whose nonempty full
capabilities lie in their respective block. No paid edge can
have destinations in two disjoint nonempty supports. For integer
m>=2, f(m+1)-f(m)=m*2^(m-1)-1, and f(2)-f(1)=0;
these marginal costs are increasing. Thus the sum of f is
at least the balanced partition cost. Conversely use independent
canonical subset-lattice graphs on a balanced partition, paying
all except one free incoming arc per proper label, and update
one block at a time by its unit-deletion arc with atomic erasure.

It remains to consider Hall failure: each singleton good-owner
set is nonempty but there is no distinct pair, so both consist
of the same unique lane h. Assume h is not good for the doubleton.
Let p=|P_h|, and let the other positive private sizes be q_j.
There is at least one other lane since x,y were multiply covered.

## The unique good owner can play a weak, still literal local game

From its original full seed u_h, lane h wins the unit-deletion
one-seed game on P_h union {x,y} with just one exception: when
the requested next exact label would be {x,y} (retiring the last
private slot while both shared remain), the local play may stop.
Equivalently take the policy on all nonempty subsets except {x,y},
and all unit-deletion moves between those labels. Every label in
this policy is actually reachable by some path from the full
label; every slot in any label can reach its singleton (delete
one shared first, if needed). The claim involves literal labels,
not the x,y-projection of a seed holding something else.

To prove it, suppose the weak local game is losing. Keep all
outside private blocks full and choose the bad moves of the
finite local recursion while both shared slots are live. Its
current local losing seed always has both shared slots until
the global strategy drops one; other aliases of the same full
private/held-shared state reached in advance cannot repair a
losing state because any viable descendant could have been
used at the next move. Consider the possibilities:

* If a bad move is the actual retirement of one shared slot,
  execute it. If h still carries the other, its new local
  state is losing for the exact ordinary one-seed game (the
  weak exception no longer applies). If it does not, it is not
  an owner of the remaining slot. No exterior current seed can
  be a winning owner: the exterior block is still full and a
  winning descendant would make that original lane good for
  the surviving singleton. In either case this contradicts
  the single-overlap fact just stated, with private blocks all
  nonempty.
* If a bad move further retires a private slot leaving at least
  one, the global response either maintains both shared slots
  in h, staying losing, or drops one. In the latter case retire
  the other shared slot globally. Now no h seed can regain the
  dropped one while its private block is nonempty; again no
  external lane is good, contradicting the one-overlap fact.
* The exempt move, retiring the last private slot with both
  shared alive, is not a bad move in the weak game.

While both shared slots remain live these cases exhaust the
losing moves. So the weak game wins. Removing the node {x,y}
from the nonempty subset lattice deletes p+2 arcs (p incoming
and two outgoing); it lowers E_policy-V_policy+1 by p+1.
Hence the selected transport graph D_h of the weak strategy has
cycle rank at least f(p+2)-(p+1). The selected pure-private
one-seed graphs D_j of the other lanes require at least f(q_j)
paid edges each. All these graphs are vertex-disjoint, as all
vertices retained have nonempty full cap inside the disjoint
allocated supports.

## Surplus marks are the only outside route to shared capability

Define the integer weak baseline

    L = f(p+2)-(p+1) + sum_(j≠h) f(q_j).

Let w be any actual record budget. Mark the top of every free
component of D_h other than its root component, and also
mark the source of every paid edge outside the union of selected
graphs. Marks may coincide, and still count individually.
There are at most w-L such marks: each nonroot free component
of D_h is charged by the selected-graph identity above, and
outside paid arcs are separately charged. Each pure-private
selected graph contributes at least its stated f(q_j).

Consider any possible descendant v of an exterior root which
reaches one of its own private slots AND a shared slot. Follow
a path to that shared canonical slot. If its first paid arc is
outside D_h, it cannot belong to a selected pure-private graph:
the source of such an arc has full capability inside another
pure private support, and therefore cannot reach a shared
terminal along the rest of this path. Hence this first paid
arc's marked source is freely reachable from v.

If instead the first paid arc belongs to D_h, take its source;
or if the whole path was free, take its canonical shared
endpoint. In both cases the chosen point lies in D_h (both
shared canonical endpoints are included in D_h) and is freely
reachable from v. The top of its D_h free component is also
a free ancestor, so it and v are comparable in the actual
free forest. The top cannot be a free ancestor of v, since it
has no exterior private slot. Thus v freely reaches the top.
The top cannot be u_h: that would give v access to h's private
slots, which were absent even from v's original exterior root.
So the top is one of the marked nonroot component tops.

For any single mark, all vertices freely reaching it form a
chain, so their subsets of private slots in one lane are nested
and yield at most one distinct subset of any given size. This
uses exact reachability first. The projections are only a way
of counting forbidden cases for good outside states; they do
not replace any actual seed. Thus in every exterior lane there
are at most w-L different k-subsets of private slots which
could be precisely the private slice of a seed still reaching
either shared slot.

If w-L is smaller than
min_(j≠h) binom(q_j,ceil(q_j/2)), every exterior lane has a
nonempty middle-size subset absent from those chains. Retire
down to these subsets in each exterior lane, while leaving
h full and both shared alive. At the resulting cut, every
outside lane must have lost both shared slots and can never
regain either while its private subset stays nonempty. Freeze
all exterior private sets at this cut. The actual global
strategy is now a literal one-seed lifetime for all of h's
private slots and both shared slots: the other s-1 residents
are fixed to their own nonempty private blocks in origin,
and can never reach any h slot or shared slot. When h's
private slots are all gone there remains only one seed word
available to the shared slots, and any such seed must be a
descendant of h's earlier resident, by the same lost-access
argument. So the full local h lifetime wins. Its full-capacity
starting seed is a descendant of u_h, contradiction. We have
proved, in the Hall-failure, non-full-good case,

    w >= L + min_(j≠h) binom(q_j,ceil(q_j/2)).

## Comparing to balanced partition

Put q=min q_j. The middle-binomial function is nondecreasing
(hence the minimum is its q value) and at least q for q>=1.
For q>=p+1, the final term alone cancels the weak deficit p+1,
giving the sum of f on the partition sizes (p+2,q_j).
If q<=p, instead move one slot from the p+2 block to a q block.
The reduction in sum f is
Delta_(p+1)-Delta_q>=p+1, where Delta_m=f(m+1)-f(m).
For q=1 use Delta_1=0 and
Delta_(p+1)=(p+1)2^p-1>=p+1. For q>=2 use
Delta_(p+1)-Delta_q >= (p+1)2^p-p2^(p-1)
=(p+2)2^(p-1)>=p+1. Hence here L alone is already at least
the balanced count. This proves the exact class theorem.

## Small adversarial controls and nonclaims

A counterexample to the tempting intermediate assertion
"some original owner must be good for both whenever Hall fails":
use two initial roots with capabilities {a,x,y} and {b,x,y}.
The first reaches literal {a,x}, {a,y} and singleton leaves,
but not {x,y}. The second reaches {x,y} and b but neither
{b,x} nor {b,y}. The singleton good owner is exclusively the
first for each slot. Nevertheless the global width-two game
wins: if a shared slot retires first, use the remaining shared
slot with a in the first lane and b alone; if either private
slot retires first, use {x,y} and the other private singleton.
All stated descendants exist, with canonical terminals shared.
So this is a genuine adaptive handoff, not a smaller-wrap
counterexample to balanced partitioning.

The control checks this fixture, all candidate goodness tests
as literal online games, exact finite weak lattice counts,
and scalar cases. It is not formal verification of the
general argument. Replay:
`set -euo pipefail; sha256sum -c SOURCE.sha256; node control.js | diff -u REPLAY.log -`.
