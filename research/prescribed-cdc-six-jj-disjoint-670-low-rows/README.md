# Disjoint J/J: all 670 small projected isolated-arm rows

A specific exact family of the six-mark common edge problem. Let all
four old exterior arms be five-support thin, with disjoint omitted
pairs {0,1} and {2,3}. The larger disjoint-omission case is not solved
by this artifact. The established mixed-five-leaf and affine-support
results are dependencies, together with the pinned five-mark thin
catalogue.

An obstruction may be normalized so arm A (omitting 0) has no affine
good edge to either opposite arm. Otherwise the two-by-two graph of good
connections has a perfect matching after relabeling, so an old direction
basis spans the whole difference space and matches. The same-direction
support test is derived in the separate affine checkpoint and included
here with its ordinary Lean algebra. Moreover, each of the four
cross-end opposite-arm relations must be nondominated by the five-leaf
relation family. If any is dominated, use the previously verified
mixed theorem in that pairing. These conditions are necessary for an
obstruction and do not assert that any residual tuple is physically
robust or lack a color match.

## Reconstruct all cases, then select the low-row family

Take the exact conservative lower profile family of 17,595 old shapes
and its S4-oriented opposite-pair joins. The catalogue entry hash is
pinned. `coverage.cpp` computes the fully known paired differences,
tests five-leaf containment of both orientation sets, and retains
747,105 exact nondominated masks. `owners.cpp` reconnects each
difference mask to its generating old profile pair, testing the two
classes of old affine directions for good-edge availability.
The source generates 753,039 normalized bad edges, of which 285,015
also fail the affine support rule. Expand their relative label orbits
to 14,364,072 literal bad edges and 5,025,612 literal joint-hard edges.

For A and each of its two opposite possibilities C,D, retain only its
two hard-edge restrictions; for the other left arm B retain both
nondominated restrictions. Count all ordered pairs of admissible C,D
at fixed A,B as a product of the two independent list sizes. This
generates precisely the projected candidates necessary past the two
sufficient gates. With A normalized up to swapping the two always
present labels, there are 8,871 rows. Count 8,505 rows with nonempty
projection and a total of 4,064,741,709,920 projected quartets over
all rows.

Here we exclude **all** rows with at most 1,000,000 projected quartets,
not a running-time prefix. There are 670 such rows, of which 366
are zero rows and 304 nonzero. Their exact generated total is
158,412,880. For every nonzero row the checker independently confirms
its enumerated size matches the row census.

A valid upper antichain is assigned per lower profile and fixed
complementary cut mask. Map each actual old catalogue row to its
largest contained lower profile, breaking ties by the fixed IDs,
and merge all paired upper caps induced by such mappings. Since mask
choices are independent across cuts, this is conservative rather
than exact physical realizability. A real obstruction passing the
rooted catalogue must satisfy all of these upper screens.

## Exact positive terminal

* **158,412,880** projected quartets are emitted;
* **158,412,880** pass the 31 paired upper-cap checks (none discarded);
* **158,412,880** have their exact physical fork colors tested;
* **0** have disjoint endpoint profiles.

The direct route constructs both full normalized endpoint bitmaps and
tests intersection. The independent early route builds the right
endpoint bitmap, then tests ordinary-orientation left colors one
by one, stopping only upon a valid actual common color. The right
profile is tau-stable, so no left alternative orientation can add an
otherwise missing success. This route independently checks
409,863,639 literal witness assignments with zero negative cases.
The code applies caps before colors, but every emitted case passes
the cap check, so the exact positive comparison on these rows is
valid even without that filter. That statement does not extend to
the untested high rows.

## Replay

Run `./replay.sh /path/to/verified/profiles.txt` using GNU C++20 and
Lean 4.27. The verified catalogue byte hash is
`93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3`.
All intermediate deterministically generated inputs are checked
against their byte hashes. The terminal uses ordered C++ exhaustive
checks; ordinary Lean verifies the cap/affine/relative orientation
identities, not the entire C++ enumeration within the kernel.
This replay does not require or use the separately proved fixed-A=0
SAT certificate (which is outside the low-count criterion).
