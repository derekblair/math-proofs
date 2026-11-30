# Six labels: nine-position exact gap compression and 72 protected positions

**Scope.** Conditional on the preceding six-mark reductions (any robust
counterexample can be made monochromatic-cherry-free and have at most ten
mixed cherries), there is a robust no-flow example on at most **1,784**
physical vertices if there is one at all. The earlier root-to-mark Menger
certificate alone together with the new colour compression gives 4,344,
without the new protected-position lemma. The existence of such an example
is not claimed. Robust means every cut with marks on both sides has size
at least four in the marked quotient, counted with parallel multiplicity.

## Exact word replacement inside an unprotected gap

The internal vertices of a monochromatic-cherry-free physical cubic tree
form a tree whose leaves are its mixed cherries. Suppressing the degree-two
vertices of this internal tree gives at most 18 junctions and 17 shafts
when there are at most ten cherries. Each shaft word lists the marks on
its pendant leaves in order. Keep all junctions and cherry leaves fixed.

Fix an incoming hue 1. The exact transfer relation of a word lists the
outgoing hue and the six pendant XOR sums over all proper assignments.
At a letter a with incoming hue c, choose any outgoing hue d distinct
from c in {1,2,3}, and XOR c^d into coordinate a. This exhausts proper
local colourings and preserves balances. All three initial colours are
equivalent by a common automorphism of F2². The 37 checked rules replace
a contiguous word by a shorter word on its own letters whose exact
relation is a subset of the old relation. A colouring of the shorter
tree therefore extends by restoring the old word at the same two actual
boundary hues and with the same loads at every mark. In particular a
no-flow instance stays no-flow. Renaming the letters in a rule does not
affect this argument.

Two additional parity rules apply to any block of length at least two.
If all letter multiplicities are even, delete the block. A flow after
deletion extends by alternating its boundary hue c and another hue d
along the old path, putting c^d on all old pendants; each mark gets XOR
zero. If exactly one mark a has odd multiplicity, replace the block by
a single a. Its two boundary hues c,d are distinct. Alternating them
along the odd-length old block gives the same endpoints and exactly the
required load c^d at a. Both arguments cover attachments to any junction
or previously modified region.

Every exact rewrite is strictly shorter. An irreducible gap can have
no contiguous instance of any rule, nor a block covered by the parity
rules. Normalize every word by order of first appearance of its labels.
Starting at the empty word, extend by an old or next new label;
at each extension it suffices to consider suffixes because all
proper prefixes survived. The exact counts at lengths 0 through 10 are
1,1,1,1,1,2,4,9,18,13,0. Hence no irreducible word can reach length ten:
a length-ten prefix of an irreducible word would itself have passed.
This is an arbitrary-length argument, not a bounded test on the original
shaft lengths.

## 72 protected positions, without splitting off odd vertices

In the marked quotient, keep every interior tree edge and every
cherry pendant edge as mandatory. Declare only pendant edges at shaft
positions optional. Choose an inclusion-minimal subset of optional
edges such that the spanning subgraph consisting of those edges plus
the mandatory edges still has all terminal cuts of size at least
four. This is possible because the original quotient itself is robust.
Optional edges not chosen are *not* deleted from the physical colour
instance. They are only omitted from a certificate subgraph.

For a selected optional edge tx, t is its terminal mark and x is a
shaft vertex. By inclusion-minimality, deleting tx makes some terminal
cut drop below four. In the certificate this was a cut of size exactly
four crossing tx. Orient its side S so that t is in S and x is not,
and choose a terminal u outside S. The minimum t-u cut has value four.
For each ordered pair t,u with mincut four, take the intersection
S(t,u) of all size-four t-side cuts separating u. It is still a t-side
minimum cut: the intersection and union of two t-u sides both separate
those terminals, so each has size at least four and cut submodularity
bounds their sum by eight. Iterate intersections in the finite graph.
Since t is in S(t,u) and x was outside at least one of its defining
sides, the chosen edge tx crosses S(t,u). For each such ordered pair
charge at most its four crossing edges; there are at most 6*5 ordered
pairs. This first gives 120 protected positions. For any terminal with
more than four chosen optional edges, every charging cut has at least
one mandatory internal tree edge: otherwise all internal vertices
are on the same side as x, opposite t, and all of t's chosen edges
would cross. Therefore such a terminal has at most 3*5=15 chosen
edges, or 90 in total over all six terminals.

For the stronger bound, write h for the largest number of chosen
edges at any terminal. The case h≤12 immediately gives at most 72.
Otherwise choose maximizer t. Call one of its canonical cuts a
three-charge cut if it crosses three chosen edges incident with t.
Each one has exactly one internal tree edge and no other crossing
edge. Its outside internal component R thus contains exactly three
chosen t neighbors, and includes all neighbors of each other terminal
assigned to that side. At least one other terminal is on that side.
For two cuts with different sets of three charged edges, their
components R are disjoint: two components obtained by cutting on
single edges of one tree are nested, disjoint, or cover the tree.
Covering would imply that all chosen t neighbors are among the two
sets of three, impossible for h>6. Nesting would give the same
three edges. Thus counting distinct sets of charged edges gives
disjoint regions, with disjoint nonempty sets of opposing terminals.

If one such region R contains exactly one terminal label u on its
outside cut side, every chosen or mandatory neighbor of u is within
R. Every other terminal has some neighbor outside R: if it is not t
all its neighbors are there, and t has at least h-3 neighbors there.
To show u has at most eleven chosen edges, suppose it has more. Any
three-charge canonical cut at u would have three chosen neighbors of
u opposite, and another chosen neighbor on its own side. Its internal
edge is on a path between these neighbors and is therefore internal
to R. All vertices outside R consequently lie on the same side of that
cut. They cannot lie on the u-side: every other terminal has at least
one neighbor outside R, and no terminal other than u has pendants
crossing this cut, so the cut would not separate any terminals. It
follows that the three-charge cut isolates u among terminals. All
isolating three-charge canonical cuts at u are then the same: each
is feasible for every ordered pair (u,v), so any two such canonical
minimum sides contain one another by the defining inclusion minimality.
The five canonical cuts at u thus cover at most 3+4*2=11 chosen edges
(or only 5*2=10 without a three-charge cut), contradicting the
supposition.

The five canonical t-cuts cover all h chosen t edges; if they have r
distinct three-charge edge sets, they cover at most 3r+2(5-r).
Thus a terminal having 13,14,15 chosen edges requires respectively
at least 3,4,5 disjoint nonempty regions among its five other labels.
These force at least 1,3,5 singleton regions, respectively. Each
singleton region provides a terminal having at most eleven choices.

Moreover no singleton terminal u can be counted by two distinct
high terminals t,t' (having at least thirteen choices). Their two
singleton-u regions would both contain the neighbors of u, and
both omit all the neighbors of a fourth terminal w not in {t,t',u}.
The two tree components therefore intersect without covering the
tree and must nest. But the region for t contains three t neighbors,
which the region for t' must exclude (only t' pendants cross its cut),
and the same statement with t,t' reversed rules out either nesting.
Hence the compensating low terminals are distinct across all highs.

If all high terminals have thirteen choices, give each its own
distinct low: each pair sums to at most 24, and all unpaired
terminals have at most twelve choices, for total at most 72.
A degree-fourteen high requires three distinct lows, so there is
at most one such high. If there is also a thirteen high there are
four distinct lows and the sum is at most 14+13+4*11=71; without
one, the bound is 14+3*11+2*12=71. A degree-fifteen high forces
the other five all low, giving 15+5*11=70. Therefore at most
**72** shaft positions need protection.
This proof uses unit cut cardinalities and the mandatory tree; it
assumes no parity or splitting off at cubic nonterminals.

A gap contains no protected position, so in the certificate subgraph
every gap vertex has degree two, with only its two path edges. The
certificate after any gap substitution (old or new, including an empty
word) simply uses the new through path and ignores every new pendant
within the substituted block. Suppressing these degree-two vertices
on either side gives the same labelled certificate multigraph. This
suppression preserves terminal cut values: for any fixed assignment
of sides to the two endpoints, the minimum contribution of a
subdivision path is zero if the endpoint sides agree and one otherwise.
Thus the robust certificate survives every rewrite, and the new whole
quotient remains robust. This remains true for the older 200-position
Menger choice as well: whenever no path uses the pendants of a gap,
a witness path uses the whole gap or does not enter it, and a given
edge-disjoint family uses that through path at most once.

With B protected positions there are at most 17+B gaps. After
terminating rewrites the number of internal vertices is at most
18+B+9*(17+B), and the whole cubic tree has exactly twice its internal
vertex count plus two vertices. For B=72 the bound is 1784; B=90, B=120, and the older B=200 bounds are 2144, 2744, and 4344 respectively.

## Replay and scope

Run `LEAN=/path/to/lean bash replay.sh`. The producer uses packed XOR
sets and exploits palette symmetry between terminal colours 2 and 3.
The independent checker exhausts all literal three-colour walks and
compares records with all three possible outgoing colours, then
independently checks irreducible word counts against the supplied rules.
Ordinary Lean `decide` checks every transfer inclusion, the suffix
census, and the two numerical bounds. The cut-submodularity and graph
lifting arguments are the proofs above, not end-to-end Lean theorems.
