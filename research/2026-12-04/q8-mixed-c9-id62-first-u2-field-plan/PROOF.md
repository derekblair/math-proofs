# ID62 first-u2 fixed repair index 1: odd-square star bounds and bounded field sizing

Only the first u2 state and its fixed nine-edge repair index 1
(immutable input SHA256
d420b10b3bb534809e4e0dc086795d5691bbd755356c90ec0cd8acff30287099)
are used. The candidate graph, if it existed, would give an
odd-square edge signing H by symmetric-differencing this repair.
All odd-square signings differ from the reference signing by a
cube cut. Any further flip on a vertex subset preserves that
class: a square crosses a cut evenly. Thus each admissible
comparison signing is square-free and, by the existing
**odd-square-class** bound used by the audited terminal pipeline,
has at most 682 edges. This is not an upper bound assumed for
the unrestricted candidate graph with the given nonodd parity.
Prior exact-model scope: ID82 terminal archive
9c7d895fdeaffda040a2fe4f2ea8f8941c4a12ed795f752ad284dd041d2fe753.

After a fixed visible flip U, use transformed weight m, degrees
d and retained edge bit a. Choose any center w, and set J a
subset of the opposite cube bipartition. Flipping w and S⊆J
gains 8−2d(w) plus, for every v∈S,
8−2d(v)+2(2a(w,v)−1)·1_{wv ambient}.
This is the exact cut formula: there are no edges internal
to S, and if wv exists the edge counted twice by the singleton
gains actually flips zero times, giving the signed correction.
Optimizing S independently therefore uses the positive part
of each neighbor score, including nonneighbors with zero correction.
The resulting sum must be ≤682−m. Any known opposite-side set
is sound; ignoring unknown vertices simply omits these possible
further improvements, not an assumed assignment. For visible
center its known contributions are constants, and each halo
contribution is a coefficient on one option choice. For future
halo center rows one can condition on its spin via two rows and
slack 1024, which is safe since each gain is at most 10 and
there are at most 128 opposite vertices generally; **for the
current known-visible-plus-halo set there are at most 56** so
slack 1024 dominates. Halo-center conditioning is not added in
this pilot. A planted literal check verifies all base/visible-cut
and maximizing partial-star signings against 1,792 square parities
and the flip arithmetic against all its 34,424 literal competing
subset cuts. All compared flips preserve odd squares mathematically.
It includes 346 cases with strict gain above all singleton extensions.

Inherited visible sizing uses one million recursion cap. Actual
559,385 recursion nodes, 256 gauges, 7,858 complete degree
checks yield 2,689 local and 545 exact full visible fields.
By the 512-profile planning limit we do not generate the full
545-case halo roster here. The only bounded paired-generator
pilot is exact IDs [0,16), both before and after adding the
visible-center star rows at the four highest-weight cuts
(ties by subset index), at most 40 new rows per model.
Both retain 15 of 16; every previously emitted row is unchanged
and only valid new rows are appended. This pilot measures model
size, not feasibility or an exclusion. Existing shape-equivalent
ID4/ID58 generation took roughly 35–65 seconds for 323–511
profiles; a serial ID62 full 545-profile construction is
plausibly on that order, not certified. Use 16-case deterministic
shards [0,16), …, [544,545) with individual and aggregate bounds
and preserve unresolved or dropped profiles exactly. No model
was solved, and no other repair or parity mask entered this work.
