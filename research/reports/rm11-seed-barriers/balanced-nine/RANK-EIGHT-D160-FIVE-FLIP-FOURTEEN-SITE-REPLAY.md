# A covering replay for the five-flip fourteen-site branch

> **Coverage audit: examination in progress.** The original opposite-side replay for sizes 14–16 used a positive-site orbit key that did not fix all extra sites. It could omit inequivalent cases. Any size 14–16 exclusion below is withdrawn until the strengthened key has been replayed over the full manifest. The independent affine-code counts, unsigned covers, scalar/radical filters, and results through size 13 are unchanged. The overall cap of 160 is unchanged.

Checkpoint for [Lou–Xu–Wang, Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). The [preceding reduction](RANK-EIGHT-D160-FIVE-FLIP-FOURTEEN-SITE-DIRECTIONS.md) forces at least 70 unpaired fourteen-site directions if the rank-eight, five-flip, half-distance-160 branch is feasible. This replay is still running. It does not close the branch, change the global bound or establish a Lean result.

A fourteen-point full-rank side contains an affine basis of eight points. Delete a point outside that basis. The other thirteen points still span the whole seven-dimensional affine space. Normalize their signed affine class using the thirteen-point bank. The omitted point is some unused point in the resulting coordinate system and may have either sign under the same affine sign change. Adding every such point with each sign is therefore a cover. This avoids enumerating all normalized relation bases at size fourteen. The cover contains 779,831 distinct signed coordinate rows, not necessarily distinct orbits.

An optional exact deduplication works after the necessary local and radical screens. For a normalized signed list of points, form the complete binary kernel of the homogeneously lifted point columns, and record on every kernel word the parity of its negative signs. Under a permutation of point columns, equality of both records is sufficient: equality of the kernels induces an isomorphism of the two full-rank lifted images, preserving the affine coordinate because every lifted column has that coordinate one. Equality of the negative-sign parities means the sign difference annihilates the kernel, hence lies in the row space of the lifted point matrix. It is exactly an affine sign change. The checker refines invariant point colors and compares actual colored kernel words, not a hash or a refinement signature. If it skips a large color class it retains the row. As a control, the known nonredundant thirteen-site manifest retains all 1,640 rows.

The C++ zero-pair scalar/moment screen matches the two complete thirteen-site Python streams (2,080 and 4,727 rows) and the first 10,000 ordered fourteen-site output records. The C++ radical-capacity replay matches the Python output on those same thirteen-site streams and on 256 fourteen-site scalar-screen rows. These comparisons are exact output checks, not a running-time or complexity claim.

```bash
set -euo pipefail
cd exploratory
export LC_ALL=C
g++ -O3 -std=c++20 rank-eight-d160-few-zero-pair-fast.cpp -o /tmp/rm9-few-zero-fast
g++ -O3 -std=c++20 rank-eight-d160-few-larger-radical-fast.cpp -o /tmp/rm9-larger-radical-fast
g++ -O3 -std=c++20 rank-eight-d160-signed-kernel-dedup.cpp -o /tmp/rm9-kernel-dedup
g++ -O3 -std=c++20 rank-eight-d160-few-flip-size14-full.cpp -o /tmp/rm9-few-s14
python3 rank-eight-d160-basis-only-relation-bank.py 13 7 |
  python3 rank-eight-d160-one-site-augment.py 7 |
  /tmp/rm9-few-zero-fast 14 5 |
  /tmp/rm9-larger-radical-fast 5 |
  awk '$NF>=0{print 5,$2,$4,$5,$10,$11,0,$6,$12,$7,$13,$8,$14,$9,$15,$3}' |
  sort -k2,2n -k16,16n | uniq |
  /tmp/rm9-kernel-dedup 14 >/tmp/rm9-five-s14.manifest
while read -r t k a b sa sb cap c sc d sd e se f sf w; do
  /tmp/rm9-few-s14 "$t" "$k" "$a" "$b" "$sa" "$sb" "$cap" "$c" "$sc" "$d" "$sd" "$e" "$se" "$f" "$sf"
done </tmp/rm9-five-s14.manifest
```

## Compact audited replay, in progress

The unsigned augmentation and exact kernel matcher give an independent cover with **839** unsigned fourteen-site representatives. Assigning every one of the 64 sign masks on the six nonbasis points yields 53,696 signed placements. The compact scalar checker emits 36,844 rows, radical capacity and coordinate deduplication leave 28,908, and exact signed-kernel matching leaves **12,664**. That matcher hit no search cap. The unsigned bank SHA-256 is `70e3e59f85326928b1c93cdf9e26221d3020130f51359e32a49dca3a8da1de3d`. The exact representative manifest SHA-256 is `50171e72053f92a1245d230964de269697661a291595d1188059873967f8b9bf`. The unsigned cover and signed expansion follow the [direct one-flip covering construction](RANK-EIGHT-D160-ONE-FLIP-SIXTEEN-SITE-REPLAY.md), stopping after unsigned size fourteen and using `rank-eight-d160-sign-full-basis.py 14` to assign all signs. Replay candidates with the [strengthened orbit key](exploratory/rank-eight-d160-fix-extended-orbits.py). The opposite checks are not yet complete.

The [experimental coupled-moment checker](exploratory/rank-eight-d160-audited-joint-moments.cpp) adds a necessary rejection test. For a pair of opposite normalized palette values, let `o` count the occupied spectral sites and let `h` be the scaled energy increment in the existing replay. The 16 ordered palette pairs give `o+h=j=(6−mean)/4`. Thus the known occupancy and energy constrain the sum of the `j`'s. The [six-cube mean-energy identity](RANK-EIGHT-D160-OPPOSITE-MEAN-ENERGY.md), together with `mean²=36−48j+16j²`, also fixes the sum of their squares for each possible ordinary correction count. Sum lower and upper bounds for `j²−c*j` across the 64 cuts for c in 3, 6 and 9. Failure of any such bound rules out that correction count. At a leaf, exact bitset reachability of the occupation count replaces the interval relaxation; with the fixed sum of `j`, this also checks simultaneous feasibility of the scaled energy. All 16 palette cases were checked exactly. No speed, closure, or Lean verification of the combined checker is claimed.
