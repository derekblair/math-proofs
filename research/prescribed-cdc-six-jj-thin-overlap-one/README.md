# All-thin J/J with one commonly omitted mark

This is the exact single-common-omission case of the robust six-mark
marked-tree problem, not the full conjecture. At both ends of a single
common Helly edge the two proper exterior arms have five-support thin
profiles. Their unordered omitted pairs intersect in exactly one mark.
The previously checked normalized five-mark profile catalogue and its
upper cut envelopes are required.

## Two opposite-arm relations

Let A,C omit the common mark x. Let B omit y at the first endpoint and D
omit z at the second, where x,y,z are distinct. Keep A,C as the first arms
of their respective forks. A global swap of the nonstem palette colors
allows us to take the ordinary orientation at the first endpoint. For
choice t in {0,1} at the other endpoint, the equation is

    A xor sigma^t C = sigma (B xor sigma^t D).

Here sigma fixes the old palette color B and exchanges A,C. Both sides
are pointwise vectors of loads on the six marks. The left side is zero
at x by support. The right side is zero at x exactly when the B and
sigma^t D loads at x coincide. These restrictions draw on separate arms.
Both differences have XOR total 0 when t=0 and B when t=1. Therefore
after dropping x, four of the remaining five colors determine the fifth
and one 256-bit word records the exact possibilities. When relabeling,
reconstruct that fifth coordinate with the correct total for the
orientation. It suffices if either of the two corresponding words
intersects, without mixing orientations.

On the left pair, ignore cuts altogether: choose a subset stencil
actual load profile for each catalogue row up to all label permutations.
This leaves 164 canonical stencils and 17,595 literal relabelings.
Normalize the first arm, let the second range over all relabelings
relative to it, and construct the two full XOR differences. The words
full in both orientations can be discarded, since the opposite pair is
nonempty in both orientations (verified by its positive size minima).
There are 61,511 distinct other pairs. Their sizes are at least 82 and
127 respectively. Taking subset stencils at the pair level leaves
19,432 rows; reintroducing every S5 relabeling of the common five
coordinates gives 1,225,770 literal pairs. Subset replacement is safe:
it is enough to find an intersection for the lower masks.

On the right pair, use the lower-profile/higher-cut stencils that retain
the singleton {x} caps, as in the matching-omission proof. A robust
original graph must pass the paired cut screen for x using just these
two arms: each of the other two arms omits x. Normalize the first arm
up to S3 on the three marks other than x,y,z, and exhaust relative
orientations of the second arm. The resulting 4,275 × 24,505 lower
profile choices give 56,034,342 paired joins after the upper singleton
cut. Drive exact computation of the two masks using slices: require
matching input color at x and partition the output by the private
loads at y,z. Only two additional coordinates of these vectors remain,
so a fixed class of the sumset uses an ordinary 16-bit XOR table.
The small minima of the complete masks are 42 and 47 respectively.

The individual left minima 82 and 127 certify a match by pigeonhole
whenever the right ordinary or swap mask has more than 174 or 129
points, respectively. The other right joins give 170,150 exact
distinct word pairs. Applying the correlated size frontier of both
left orientations certifies 140,581 further pairs; 29,569 queries
remain.

## Exact terminal query

To check a potential bad pair, the left word pair must have no set bit
in common with the right word pair in either orientation. A projection
to *any* set of 16 Boolean coordinates gives a necessary condition:
the left signature must be a subset of the complement of the right
signature. Store both raw words in every entry and index 12 fixed
16-coordinate projections. Using exact zeta counts, select one index
with smallest candidate total, then enumerate **all** buckets
indexed by submasks of its complement. Different chosen indexes do
not change coverage. Each candidate is still checked on all 512 real
bits, with no hashing or statistical assumption in the test. The
complete shortlist sum across all residual queries is 140,703, at
most 369 per query, and none yields a pair disjoint in both
orientations. This excludes the overlap-one case even under the
weaker necessary cap screen, without inferring viability from a cap.

## Replay and scope

Run `./replay.sh /path/to/verified/profiles.txt` with GNU C++20,
Python 3 and Lean 4.27. The verified catalogue checksum is
`93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3`.
Stages regenerate all temporary data. The ordinary Lean files verify
the palette algebra and monotonicity of the cap/profile reduction, not
the catalogue or the entire C++ proof. An independent literal Python
control compares the 256-code pairing formula to full six-mark forks
on 1,800 fixtures, including 1,353 matches and 447 misses.

Disjoint omitted pairs are not addressed here, nor longer common
subtrees, nor the general six-mark problem.
