# Rank seven, unsigned-short orbit u107: at most fourteen occupied fibres

This is a restricted exclusion in the 31-point, minimum-ten branch of the
balanced nine-variable nonlinearity-242 problem. For the particular signed
weight-ten short orbit u107, it improves the previously published upper bound
on occupied spatial quotient fibres from 18 to 14. It does not exclude u104
or any of the other 25 signed short orbits, the remaining smaller projection
sizes in u107, or the full conjecture. This is written mathematics with
exact external replays, not an end-to-end Lean verification.

## Reduction

Use the coordinates and clean-peripheral exclusion established in
`RANK-EIGHT-D158-THIRTY-ONE-POINT-RANK-SEVEN-PERIPHERAL.md` and the
earlier at-most-eighteen projection note. The 21-site opposite half is a
ternary signed function on F2^5 × F2^2. Partial Walsh inversion leaves a
four-channel vector on every spatial F2^5 fibre. The desired Fourier support
in the principal channel is the 15 edges of K6, viewed as the five unit
characters and their pairwise sums. Each other channel desires {0,31}.
A missing desired point costs two and an extra point costs one; the sum of
the four costs is at most twelve. None of the three peripheral costs is
zero, by the earlier clean-peripheral exclusion.

On a fibre with one physical point, all four channels are active.
With two or three physical points, the active channel count is exactly
two or three respectively. With four physical points it is one or four.
These statements follow by applying the order-four Walsh matrix to all
81 ternary rows. If q fibres are occupied, list the exceptional active
channel masks and their physical sizes. The positive physical excesses,
physical size minus one, sum to 21-q. For each exceptional mask, all other
fibres are common singleton support. When the active mask has size one or
four, a four-physical-point fibre may create it. A size-four mask on a
physical singleton belongs to the common support, not the exceptional list.
The support-join code explicitly includes a size-one exceptional mask.

Let w be the channel's spatial support size, v its Fourier support size,
and t the desired support size. Over F3, the order-32 Walsh matrix satisfies
WᵀW=32I; a coordinate has square 1 if it is nonzero and 0 otherwise.
Consequently v≡2w (mod 3). If d is the defect, then
d≡v−t≡2w−t (mod 3). Enumerate all peripheral signed spectra of cost
through four, and all principal zero-cost spectra. This yields valid
lower bounds for every inverse size, using the congruence for higher
costs. This is independent of the later Gray-code spectrum evaluation:
the control script computes each sum directly. Global negation leaves
support unchanged, so it fixes the first nonzero spectral sign.

For q=18 there are 18 possible weight profiles up to peripheral
permutation, six survive these bounds, and they have eight cost profiles.
For q=17 there are 36, five survive, and each of the five has exactly one
admissible cost profile. For q=16 there are 65 weight profiles, seven
survive, and each has exactly one admissible cost profile. For q=15 there are 111 weight profiles; only
(12,12,12,12) survives, necessarily with costs (0,4,4,4). Peripheral permutations are permitted by the
action of GL(2,2) fixing the principal character and permuting the other
three; the support test does not require any sign or unsigned Walsh
condition beyond the listed necessary conditions.

## Exact replay

For each admissible case, construct channel dictionaries by choosing
omissions and extras of the required total cost and enumerating all
normalized signs. The inverse Walsh sum over F3 gives the spatial mask.
Choose one exact dictionary as anchor. Enumerate the exceptional channels'
supports by choosing their distinct physical fibre labels inside or outside
the anchor as prescribed; all remaining anchor sites are precisely the
common singleton fibres. Distinct exceptional sites of an identical type
are listed in increasing order. Reconstruct the four required support
masks and check the dictionaries, cheapest first. The largest dictionary
is generated only when a triple has passed, and then only the requested
fourth masks are kept. Its emptiness is never assumed simply because it is
expensive.

Run `bash replay-rank7-weight107-sparse-projection.sh`. It generates the
profiles from scratch and replays them with two tie orderings. All
twenty-one have zero four-support matches. The closest q=18 mode has
principal/peripheral inverse sizes (17,17,16,16) and defects (1,5,3,3):
3,840 requested fourth masks arise from the first three dictionaries, and
not one belongs to the fourth. No q=17 mode gets as far as a shared triple.
For q=16 two modes pass a triple; the fourth dictionary rules out all
38,080 and 32,320 distinct requested masks respectively. Neither signed
phase joins nor the remaining full-rank unsigned constraint are needed to
exclude q=15 through q=18. For q=15 the join first fixes the two cheapest
dictionary masks and splits the 32 sites into four classes by their
membership in these masks. The two masks cannot even fit any eligible
exceptional layout: neither orientation needs a third-support check.
