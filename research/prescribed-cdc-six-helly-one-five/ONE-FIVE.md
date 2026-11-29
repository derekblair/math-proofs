# Six marks at a common center with exactly one five-label arm, no six-label arm

The three support sizes are (3,4,5) or (4,4,5) when every mark is
in at least two arms, exactly one arm supports five labels, and
no arm supports all six. The latter problem geometry holds at a
common vertex of the six marked Steiner subtrees. A label w is
absent from the five-label arm, and thus occurs in both smaller
arms. In (3,4,5), their intersection is only w and their visible
private label groups have sizes 2 and 3. In (4,4,5), their
intersection is w plus one all-three label and their visible
private groups have sizes 2 and 2. This follows by mapping each
size sum to 12 plus the number of labels in all three arms.
Remaining coordinates may be canonically labelled within each
of these groups; all relative labelings of each catalogue are
accounted for.

The known four-label catalogue supplies the two smaller arms.
If such an arm has a full own-support profile, merge its support
in the real tree and use the established robust ordinary theorem
on at most four labels, obtaining balance outside that support.
The full profile restores their individual balances after a
fixed, globally normalized stem. A pure pair period similarly
reduces to the robust five-mark theorem. For all remaining arms
take the existing exact four-profile catalogue and appropriate
absent coordinates, with conservative clipped cut bounds.

Run the colors of the two smaller arms in the two distinct
nonstem palettes relative to the common stem into the other arm.
For every attainable row pair impose that their two loads at w
are equal in actual F2², i.e. cancel, and take both palette
orientations. For (3,4,5), the four visible stored coordinates
can be divided among private groups (the omitted fifth is
forced). For (4,4,5), take the four private labels as stored
coordinates; the one visible shared label is again forced by
global stem conservation. This makes exact conditional join
evaluation a product of private-coordinate masks grouped by
the four possible matching w loads. At the same time, for each
visible marked cut minimize the rooted fork cost over the two
possible assignments of w. Keep upper bounds after labeling,
and require the unconditioned fork to have clipped cut four for
separating w from all other labels; it is the only side that
contains w.

A zero conditional profile cannot occur in a robust noflow
configuration: merge two visible marks and use the five-mark
ordinary theorem; w stays separate and balances in a merged
flow. The same physical merge offsets a pure visible pair
period in any subsequent exact conditional profile. A full
profile matches any opposite five-label arm.

## Finite orbit preprocessing

An atom that is rich in all five visible coordinates meets every
opposite inherited-rich arm because the latter always has a
complete H row. Only opposite thin profiles or first rich
births need terminal testing. This direct exact test leaves
zero possible cut-compatible comparisons. If an atom is thin
and matches an existing ordinary thin profile with dominated
cuts, its future can be treated as already in the original
five-profile cut-closure certificate. This does NOT claim a
single physical rooted cap realizes the coordinatewise
envelope; the old ordinary finite-table proof works as an
upper-envelope verification with this extra virtual atom,
and its reroot stays outside this thin virtual atom.

Several conservative screens discard further thin atoms before
the one-special computation:

- Let P,V be the scalar normalized coordinate projections.
  If V is full, the atom meets every inherited rich H, so
  direct terminal comparisons versus only thin or first births
  suffice. If P is full, it meets every V column. All inherited
  profiles H without V are a V-only birth plus a thin twig,
  since combining with any H would make V. For an atom with
  |V|>=12, a disjoint opposite H has at most 4 anchors; its
  V-only birth column count and the thin twig's V projection
  both must be <=4 by the fork anchor inclusion. Check that
  finite extra opposite set exactly.
- More generally if H,L are the horizontal/vertical anchor
  sets of an inherited profile, and P,V the side twig's
  scalar coordinate projections, next guaranteed anchors are
  H' ⊇ (H+P)∪(L+V) and L' ⊇ H+V. This is just the normalized
  fork formula p'=v+q+b, v'=p+b and tau, using complete rows
  or columns on the rich side. Keep only lower anchors (union
  need not be exact), and upper cut costs. At the final 1462
  candidate atoms the minimum |P| is 7 and minimum |V| is 9.
  A disjoint opposite can have at most 7 H and 9 L anchors.
  Dropping any larger lower state is safe: horizontal anchor
  count never falls, while excess vertical count at an
  intermediate state forces excess horizontal at the next
  fork. The code tracks at least one extension from a first
  rich birth. It discards exactly 55 additional atoms.
- A lower profile F' subset F can be substituted without losing
  soundness of later pure-pair pruning if F'+K=F+K for EVERY
  visible pure pair subspace K. Palette maps preserve K and
  each fork product preserves this equality. If a branch with
  virtual lower profile acquires a K period, an actual real
  smaller-mark merged flow projects into the same quotient
  profile; use that virtual period to cancel the required
  difference, obtaining a true flow (all virtual lists are
  lower subsets of the exact real conditional profiles).
  Twelve (3,4,5) atom rows are replaced by existing ordinary
  atom rows by this test, with dominated upper cut costs.
  The four-label catalogue is not being called physically
  realizable for arbitrary inflated upper envelopes.

Then the one-special residual closure only lets an ordinary
side join a tagged side, and tests all tag positions at
disjoint terminal comparisons. Rich inheritance descent and
reroot are as in the already checked proper-overlap certificate.
This is not yet a general Helly theorem: three-arm patterns
having multiple five-label arms or at least one full six-label
arm are outside this exact scope.

## Completed terminal certificate

After the seed screens the exact one-special closure has 3147
thin orbits and 20322 first rich birth orbits, with 1050952740
child joins. Among 317980626 disjoint tagged/ordinary terminal
comparisons exactly three survive the cut test. All three are
special first-rich births opposing ordinary thin profiles, of
sizes 252/4, 254/2, and 255/1. The optional relative-merge check
does not remove any of the three cases. The independent literal
terminal checker verifies the actual masks, H/V axes, all paired
cut tests and relative palette projection for each row.

If a putative actual noflow reduces to one such split, root at
either of the rich birth's two child stems in the collapsed tree.
Each original arm at that fork is thin, and in every rotated split
the two-arm side is either thin or itself a first rich birth.
The census then forces all three original thin arms to have size
at most 8. But a birth can have at most 2×8×8=128 points, contrary
to each of 252,254,255. The rotation junction cannot be the special
atom: it is thin and is treated as one leaf. Thus both exactly-one-
five support patterns stated in this packet admit a flow.

The repository replay regenerates the three input tables from sibling
checkpoints and validates every generated table against `DATA.sha256`.
As a faster equivalent entry point, pass both exact ordinary-five input
tables (profiles, then thin) to `replay.sh`. The archived and independently
audited explicit terminal certificate is a conservative finite computation,
not an end-to-end Lean proof.
