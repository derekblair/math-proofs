# Complete disjoint (1,5) versus (1,5) common-edge case

We consider a robust six-mark no-flow object whose common Steiner
intersection is one edge. Its two exterior supports at each endpoint
are disjoint and have sizes one and five. The singleton labels x and
y differ, since equality would give a cut of size two separating this
label from every other mark. Contract both mono twigs to single leaves.
The earlier mono/mono thin kit handles the case of two thin five-arm
profiles. Here we handle every case with at least one rich five-arm
profile. The assumptions are the previous exact five-mark rooted
catalogue and the ordinary and unconstrained-relative robust five-mark
theorems. No end-to-end six-mark Lean theorem is claimed.

## Known thin or V-only extreme

If either exterior five-arm profile is thin or V-only, an exact catalogue
contains it. In the V-only case it must be a first rich birth because
adding a twig to any rich child creates a horizontal line. The other
five-arm is rich here (the remaining thin/thin case is handled
separately). Enumerate the known arm's literal profiles up to the
common-label S4 stabilizer while keeping the private mark fixed.
Build its entire physical six-mark endpoint by the mono graft formula,
which is verified in the mono/mono thin kit. Enforce the necessary
private singleton cut. The known endpoint's whole physical profile
and its conservative paired upper cut envelope now determine a
permissive five-arm no-match mask and monotone per-pair cut demands.

The no-match mask consists of two-orientation compatible complements
and is tau-closed. For each paired local mask, enumerate the legal
(numerical) five-arm cut pairs after requiring both placements of the
mono label at the outer robust cut. The bounds are represented by
antichains of complements of minimal demands. Different contexts with
the same color mask may have their demands loosened by pointwise
antichain union. An independent Python calculation regenerates the
exact target tables from 2,170 eligible literal thin endpoint contexts
and 7,983 eligible literal V-only endpoint contexts respectively.
They give 1,539 and 2,483 distinct mask/paired-demand records before
their literal union; the union has 4,002 rows.

Reach a first rich birth along the unique rich chain. Two rich children
would fork full, a pure pair period prohibited in a true no-flow
object via the relative five-mark theorem after merging a pair.
For each chain step use a same-support lower stencil for the thin side
branch with an upper cut cap, which does not lose any actual candidates.
Invert universally through both fork orientations and propagate the
relaxed paired demands by the verified min-plus rule. Iterate
equal-cardinality reverse edges to saturation; larger masks precede
smaller. For each reverse mask test every possible first rich birth,
including V-only direct roots. The result is 3,185 canonical initial
targets, 8,751 reverse states, 46,612,800 stencil probes and
4,289,854,676 terminal rich-birth comparisons. Only 5,205 terminal
comparisons pass the color subset test, and all fail their required
paired cuts, direct and inherited.

## Both extremes with a horizontal line

In the common-edge normalization, same mono colors require both
private loads (p,v)=(1,1), and different colors require both (0,1).
The shear for the different-color mode is (q,w) -> (q+w,w) on
the four common labels; see the exact two-mode algebra in the mono/mono
thin kit. For a horizontal anchor with bit 1 at its private label,
use the ordinary horizontal row in same-color mode. For private
bit 0 use the row's tau-diagonal. If opposite private horizontal
bits differ, the two directions are independent and choosing
p_common=q_common=s_common+t_common makes the common loads agree;
their parity is odd as required. If both private bits are 1,
different-color mode with one ordinary and one diagonal row works
by choosing p_common=t_common and q_common=s_common+t_common,
both even. A V anchor with private p=1 also matches against any
horizontal anchor in same-color mode, using that fixed high word
on the common labels and filling its freely available corresponding
low word. EdgeH0.lean verifies the common-coordinate parity and
matching identities in ordinary Lean.

Any surviving object therefore lies in the H0/V0 family: each arm
has a horizontal row, all horizontal anchors have private v=0,
and all vertical anchors have private p=0. This condition strongly
restricts inheritance. At a parent with an H predecessor, the
standard fork inclusions H' contains H+P_twig and V' contains H+V_twig
force both twig scalar coordinates to equal the same constant.
The exact two-terminal scalar table permits only the scalar (0,0)
in that situation, so this twig entirely lacks the private label.
Then H' also contains V+V_twig, so the predecessor has no private
V=1 anchor either. Thus the entire rich-H suffix uses private-absent
side twigs. If the first H instead follows a V-only predecessor
(the other possible first rich birth), its side twig has a constant
private v determined by that predecessor's V anchors, so it is
either private-absent or mono-private. A first H from no rich
predecessor is already a literal rich birth in the input catalogue.

The virtual singleton cut opposite the other mono leaf requires
first oriented cost at least 3 in the outside arm after this
construction. An absent twig leaves that first cost unchanged at
every continuation; this allows the safe initial cut pruning.
The exact forward closure produces 411 possible H0/V0 profile
orbits (including H without V), using 3,835,710 actual continuation
products. Among 7,652 literal robust-private orientations and
1,570,892 normalized pair tests, every pair glues in color even
before the remaining cut tests.

Combining the two cases with thin/thin eliminates the complete
(1,5)/(1,5) scope. Combining with the disjoint small and mixed
endpoints kits eliminates every single-edge common intersection
whose exterior supports are disjoint at both ends. It does not
exclude overlapping supports at one end or a common intersection
with multiple edges.

The independent target generation, finite forward/backward scans
and small ordinary-Lean calculations are replayable by
`bash replay.sh`. Pass the exact input catalogue or regenerate it
from the adjacent five-mark source packets.
