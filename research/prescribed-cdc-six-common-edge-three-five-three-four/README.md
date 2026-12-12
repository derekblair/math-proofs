# A single common edge: overlapping (3,4) versus overlapping (3,5)

In the established robust six-mark tree reduction, suppose the exterior
arms at the ends of a common edge have supports (3,4) with one shared
mark and (3,5) with two shared marks, respectively. This packet rules out
that noflow configuration for any thin or rich five-supported profile at
arbitrary depth. Each endpoint union is all six marks and all four arms
have proper support, so the common intersection is exactly this edge.
No statement about other endpoint types or longer cores follows.

Fix the (3,5) supports to masks 7 and 62, with arbitrary old rooted
profiles. There are 60 ordered (3,4) support-mask pairs with union 63.
The S2×S3 stabilizer of masks 7 and 62 gives exactly 12 possibilities,
checked exhaustively by ordinary Lean:
(7,57), (7,58), (11,53), (11,54), (11,60), (14,51), (14,57),
(25,39), (25,46), (26,39), (26,45), (56,15).
Both side pairs are assigned oriented loads by XOR, including their
overlapping marker coordinate. The load of the common edge is normalized
to A and each endpoint includes both B/C rotations.

Use the exact rooted four-mark catalogue for all known arms. The robust
five-mark merge-and-restore theorem removes genuine pure-pair periods.
The 58 literal capped three-support profiles and the 9,011 four-support
profiles are structurally reduced to six and 201 lower color stencils.
Each actual profile contains its selected stencil, and each paired cut
capacity is conservatively dominated by the corresponding raised caps.
The reduction applies to both three-supported arms independently.

## Complete inverse and cut transfer

For each fixed known triple, build every available old five-arm load by
matching with the precise opposing profile and actual known three-arm
loads of the overlapping end. A noflow free profile is contained in the
unmatched mask intersected with its old tau image. For a cut 2m+x, the
old five-arm uses m, and the known three-arm its restriction to the low
three labels. Testing both placements x of the omitted mark with the
exact clipped paired product gives the conservative inverse demands.
The prior exact two-terminal scalar table rules out incompatible loads
and required costs. A second inverse implementation precomputes the
load atoms on a fixed opposing endpoint then takes their union; the
direct and atom computations agree on every literal control.

## Final finite and arbitrary-depth terminals

- Thin: the exact coarse screen retains 36,509 literal five-profile
  possibilities. Restore every original 3/3/4 owner tuple for those
  candidates, including otherwise identical colors with compatible upper
  caps. This tests 26,387,168 known-arm triples and 301,101,507 literal
  five-profile probes. All 14,982,364 exact color containments are cut
  incompatible.
- Rich: 2,785 literal coarse masks give 1,264 canonical root masks and
  3,037 states in the verified arbitrary-depth one-rich-child inverse.
  Mark every state where any relaxed-cut terminal birth fits; following
  all ancestry edges ignoring finer cut feasibility leaves 118 possible
  canonical roots. Restore all original known-arm cohorts at these,
  leaving 1,613 exact literal targets, 720 canonical. The exact
  backward closure has 1,236 states and 873,232,881 terminal birth
  comparisons, with 1,688 color containments and zero whose paired cuts
  qualify. No bound on the depth of the five-support arm is required.
- Independent checks: 1,536 separate six-coordinate Python controls
  (128 evenly spaced true known triples per support orbit) reconstruct
  the opposing two-orientation colors, all 31 clipped cut pairs, exact
  inverse masks and all 16 cut demands. The ordinary Lean modules
  independently check complete support geometry and reverse-cut
  arithmetic. The outer terminal search is C++, not a single
  Lean-kernel theorem about all original graph instances.

Use `./replay.sh ROOTED_FIVE_CATALOGUE ROOTED_FOUR_CATALOGUE [HASHED_CACHE]`.
The verified four/five rooted input digests are pinned. The optional
cache supplies lower profiles and caps; omitting it regenerates them.
