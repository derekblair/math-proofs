# One shared slot cannot improve the balanced-width construction

## Scope and conclusion

In the same static finite DAG retirement model, authority is unary
reachability to canonical terminal keys, with at most one incoming
free edge per vertex and one immutable unary wrap per other arc.
A single online strategy must handle every legal order of retiring
individual slots using a quiescent cover of the exact live set, from descendants of the
previous residents, with trusted authenticated clean enrollment,
atomic erasure, no rollback, no subsequent secret issuer, and no
multi-source unlock. The peak is s seeds. Only the authorized
object-key API is in scope; this is not a security or deployment
claim.

Assume the actual full initial resident set has exactly s seed
vertices u_1,...,u_s. Each u_i has a nonempty private block P_i,
consisting of slots accessible from u_i and no other initial
resident. Apart from these disjoint private blocks at most one
slot z exists; if it exists it is reachable from at least two
initial residents, called its owners. The overall minimum wrap
count within this class is exactly the amount for the balanced
s-block disjoint partition:

    (s-r) f(b) + r f(b+1),
    b=floor(n/s), r=n mod s,
    f(1)=0 and f(b)=(b-2)(2^(b-1)-1) when b>=2.

The balanced attaining example uses zero shared slots. The lower
bound applies even when z is shared. It does not assume future
retirement states are canonical or use disjoint capabilities.
It leaves either two or more shared slots, an initial resident
without a private slot, or fewer than s initial residents open.

## Tracking private blocks

Every future resident is descended from at least one original
u_i, by the single-source transition rule. While all private
blocks still have some live slot, at least one resident must
cover a private slot of each block, and no resident can cover
private slots from two blocks. Thus exactly one resident belongs
to each block at such a cut, and its origin is necessarily u_i.
Its actual capability is exactly the currently live subset of
P_i, with z also possibly present if u_i owns z and z is live.
Furthermore its predecessor for the next move must be the prior
resident of the same block when that block still has any private
slot. No other prior resident, nor descendants of those peers,
can reach any of the block's private slots. Once this resident
loses reachability to z, no future resident of the same private
block can recover it as long as its private block is nonempty.
This last assertion relies on fixed reachability and the absence
of a fresh issuer or multi-source derivation.

## One owner must win the whole augmented local lifetime

For an owner i define its local one-seed game on P_i union {z}.
Start at original u_i. The player selects the next seed, reachable
from the prior seed, and must always match the exact locally live
set. The adversary may retire any remaining slot, including z.
On empty retain no seed. This is a finite perfect-information
game: legal moves reduce the local live set by a slot, and graph
and seed choices are finite. A live state is winning if for every
actual retirement a winning successor of exact next capability
is reachable. This recursion also allows changing aliases before
the next retirement, since descendants are already admitted for
that move. Winning is inherited backwards along reachability
between seeds of the same capacity, by transitivity. If a state
is losing, there is a retirement for which no winning successor
is reachable.

Suppose every owning original root loses this game. Maintain z
live and preserve at least one private slot in all blocks.
Take an owner whose current resident has not yet abandoned z,
which is still losing in its local game if no moves of that block
have yet been requested: its exact capability is still all of
P_i union {z} and it is a descendant of the original losing
root. This remains true even if the global strategy proactively
changes aliases. Drive this block with adversary moves chosen
from its local losing-game recursion; preserve all other private
blocks. This process has only the following possibilities:

* If the losing move retires z, actually retire z globally and
  keep forcing local losing moves thereafter. While this private
  block is nonempty, there is only its one resident seed available
  for it. A global strategy must follow exact local choices from
  the same lane. Leaving this block empty cannot give a local
  failure (erasure is always available), so a losing recursion
  eventually contradicts global correctness while all other
  private blocks remain nonempty.
* If the move retires a private slot and at least one remains,
  a global exact local successor still carrying z would remain
  losing. If the owner drops z instead, freeze this block at that
  nonempty private subset; it can never regain z. Resume at a
  still-unprocessed owner whose private block was not touched.
  Proactive abandonment in unprocessed blocks helps the argument.
* Retiring the last private slot while z is still live cannot be
  the losing action at a state with z: that state's seed can
  derive canonical z directly by its reachable path. The resulting
  lone-z local game is winning.

If no contradiction occurred on a z-retirement branch, the finite
strategy would therefore force each owning block to abandon z
while all private blocks remain nonempty. This contradicts
availability of z in the actual global live set. Hence at least
one original owner i is winning in the full augmented local
one-seed game. The argument does not require the actual global
strategy's individual lanes to be optimal, only that it always
works under independent retirement orders.

## Charges are disjoint, and the numerical optimum

Use the separately proved arbitrary-depth peak-one count f(m)
for the winner's local graph on P_i union {z}. For each other
block j, if z exists retire it globally first, then keep every
other private block fixed nonempty while playing every retirement
order in P_j. If no z exists, start directly with all blocks.
The private-block tracking lemma gives a genuine one-seed
lifetime for P_j: before its final deletion this block still has
a private slot, afterward its seed may be discarded. This costs
at least f(|P_j|), by the same theorem. Each selected graph for
these one-seed lower bounds can be restricted to paths leading
to nonempty local capabilities; thus every charged paid arc has
nonempty destination capability contained in its corresponding
block. Distinct allocated blocks are disjoint (only the winning
owner receives z), so their charged arcs are distinct. No count
collapses arbitrary secret-bearing auxiliary state, which is
excluded by the model.

For the quoted f(m) result see the prior peak-one packet, SHA-256
74b7326494743b9e37702c9d8262c577f88a015959e0a6d477414524aaa5ad71.
Its proof is the single-deletion subset-lattice component balance
with one fixed canonical terminal per singleton. Here f(2)-f(1)=0,
and for m>=2, f(m+1)-f(m)=m*2^(m-1)-1 is increasing. Thus among s
positive block sizes summing to n the sum of f is minimized by
balanced sizes, via transferring one element from a block at
least two larger than another. The usual disjoint subset-lattice
construction attains the lower bound online and satisfies this
initial-cover condition.

At n=12 and s=3 the class requires 42 records, the known n+30
upper; thus any better positive gadget at this endpoint must use
a different full initial cover architecture. This does not close
the unrestricted gap.

## Replay

The independent tiny control builds explicit unary reachability
DAGs with two two-slot private blocks and one common canonical
slot. It solves whole global and local retirement games from
literal vertex capabilities, with arbitrary safe two-seed online
successors. It checks both-win, one-win, and both-lose fixtures,
and random finite variants. It also checks the convex allocator
against all integer block-size partitions in a bounded domain.
These are finite checks and not Lean verification. Run
`set -euo pipefail; sha256sum -c SOURCE.sha256; node control.js | diff -u REPLAY.log -`.
