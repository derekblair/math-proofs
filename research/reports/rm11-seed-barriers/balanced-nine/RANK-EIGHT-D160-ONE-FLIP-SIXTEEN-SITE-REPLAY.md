# One flip is excluded at half-distance 160 after coverage audit

> **Coverage audit completed for one flip.** The original sizes 14–16 checker omitted extra sites from its positive-orbit key. The corrected full replay below restores the one-flip exclusion. No three-flip or five-flip result is restored here.

The completed replay excludes the one-flip branch. The [reduction through fourteen sites](RANK-EIGHT-D160-ONE-THREE-FLIP-FOURTEEN-SITE-MINIMUM.md) requires an unpaired sixteen-site side if the one-flip branch survives. The global cap stays 160. Nothing here is a Lean verification.

## Cover

A full-rank sixteen-site side has a basis of eight points. Delete one nonbasis point to obtain a full-rank fifteen-site parent. Repeating unsigned augmentation starting from the complete thirteen-site bank covers the unsigned parents. For a chosen unsigned normal form, try every sign on the seven extra parent points: multiplying by a unique affine character and global sign normalizes the eight basis signs to positive. When adding the missing point, try both of its signs. This covers every signed sixteen-site side without carrying signed equivalence classes forward through every intermediate stage.

The signed-kernel matcher removes a row only after it finds an actual coordinate bijection. It compares, at each partial assignment, multisets of relation-word data: weight, sign parity, and bits on assigned coordinates. Agreement at full assignment is exact equality of the colored relation kernels. This gives the affine equivalence and permissible sign change as in the [fourteen-site proof](RANK-EIGHT-D160-FIVE-FLIP-FOURTEEN-SITE-REPLAY.md). A search cap conservatively retains cases it cannot match, never discards them.

The thirteen-site control retains all 1,640 distinct tested rows. At fourteen sites a previous exact unsigned cover of 5,807 rows reduces to 839. The same matcher reduces the three-flip zero-pair replay from 5,524 to 2,745 rows. Those counts concern the cover and do not imply the latter replay is finished.

## One-flip local filter

Write `a` for the centered inverse ternary row. The necessary parity condition gives the local correction count `k = |supp(a)| mod 2` and fixes the XOR of the correction locations to the XOR of `supp(a)`. When `k=0`, that XOR must be zero. When `k=1`, it pins the single location. At zero collapsed pairs the site must be occupied and the correction sign is the sign of `a` at that site. Check the scalar Walsh palette, reconstruct its quadratic sign, and require polar rank six and the local signed pin. This is only a necessary local test; surviving rows still need exact opposite checks.

The optimized extension updates positive and negative ternary occupancy masks by a one-step cyclic rotation on each character half. Against direct centering, the two extension modes match on 233,472 placements; sampled occupancy masks are also checked before any filtering. In the complete 779,831-coordinate size-fourteen control, the local filter keeps all 25 exact representative rows that passed the ordinary local signed-pin stage. The sixteen-site replay results are given below.

## Run the direct front end

From the report directory:

```bash
set -euo pipefail
cd exploratory
export LC_ALL=C
g++ -O3 -std=c++20 rank-eight-d160-signed-kernel-match.cpp -o /tmp/rm9-kernel-match
g++ -O3 -std=c++20 rank-eight-d160-one-flip-direct.cpp -o /tmp/rm9-one-flip-direct
python3 rank-eight-d160-basis-only-relation-bank.py 13 7 >/tmp/rm9-unsigned-13
for s in 14 15; do
  python3 rank-eight-d160-unsigned-parent-bank.py "$((s-9))" </tmp/rm9-unsigned-$((s-1)) |
    /tmp/rm9-kernel-match "$s" |
    awk -v d="$((s-8))" '{printf "%s %s",$3,$4;for(i=2;i<d;i++)printf " %s",$(8+2*(i-2));for(i=0;i<d;i++)printf " 1";printf "\n"}' \
      >/tmp/rm9-unsigned-$s
done
/tmp/rm9-one-flip-direct 16 extend </tmp/rm9-unsigned-15
```

The final checker in `rank-eight-d160-small-flip-size16-full.cpp` takes total count, local count, extras one and two, their signs, cap zero, and the remaining six (extra, sign) pairs. Any survivor must pass that check at its actual opposite support size. The final opposite-side replay is recorded below.

## Complete local placement screen

The unsigned covering route finished: 839 fourteen-site parents give 90,837 distinct coordinate augmentations, of which exact relation-kernel matching keeps **3,029** unsigned fifteen-site representatives. No matching search exhausted its cap in that reduction.

The sixteen-site front end tested all **87,622,912** signed placements from these representatives (`3029 * 128 * 113 * 2`). It found 2,464 rank-six rows at local count zero and 59,463 at local count one. All 2,464 of the first group pass the local pins; 44,430 of the second group pass. These are placement counts and can include equivalent rows. After radical capacity and exact coordinate deduplication, 35,797 rows from the combined stream await the relation-kernel reduction and opposite checks. No branch exclusion is claimed.

The fifteen-site bank in this run has SHA-256 `9670b25eacadee2dbbcb6695445c8cefe5d7b7606424c8eb862e7aa02bd7efbf`. The 46,894-line direct output has SHA-256 `597ddb4c61bf14572ef1aa2a1ad7efec850f9a467b725423710303be5a4ff030`. An equivalent choice of normal forms can change the coordinate stream and its digest.


## Complete one-flip exclusion

Exact signed relation-kernel matching reduces the 35,797 radical-admissible coordinate rows to **843**. The matcher exhausted no search cap. At the actual opposite support size of 23 the replay gives:

| Local correction count | Representatives | Local signed pins | Opposite mean checks | Survivors |
|---:|---:|---:|---:|---:|
| 0 | 52 | 36 | 36 | 0 |
| 1 | 791 | 430 | 430 | 0 |

The representative manifest in numeric tuple order has SHA-256 `bc200eebd48e992848ae4584fea605716c9548a6e4812893abcff3f12b80fd88`. Every one of its 843 rows has a completed output with zero opposite mean survivors.

Since the one-flip branch forces at least 21 unpaired sixteen-site directions, zero is a contradiction. This excludes the **one-flip branch at half-distance 160** in the two remaining rank-eight profiles. The overall bound stays 160 because other flip counts remain. The exhaustive screen and its geometric hypotheses are not yet verified in Lean.

To finish the replay, pass the direct output from the command above through `rank-eight-d160-few-larger-radical-fast.cpp` with its admitted size range extended from `s<=14` to `s<=16` (argument `1`). Keep nonnegative pair capacities. Write each row as `1,k,e1,e2,s1,s2,0,e3,s3,...,e8,s8,w` with spaces instead of commas, sort and deduplicate exact rows, apply `/tmp/rm9-kernel-match 16`, then run every representative through the full checker using all fields except the last weight (assertions enabled).

## Corrected orbit key

The [patch generator](exploratory/rank-eight-d160-fix-extended-orbits.py) refines the coordinate color by the bits of **all** extra points and of the chosen peak. For a given ordering of the positive sites, record the sorted multiset of complete coordinate patterns: each pattern contains the fixed color and membership bits in those sites. Equality witnesses a coordinate permutation fixing every extra and the peak, and taking one ordered positive list to the other. Taking the canonical minimum over positive-site orderings covers unordered lists. Thus the orbit reduction is legitimate; it is not sufficient to include only the first five extra points. The colored relation-kernel reduction of signed support shapes is separate and unchanged.

Generate the audited solver before running the commands above:

```bash
python3 rank-eight-d160-fix-extended-orbits.py rank-eight-d160-small-flip-size16-mean-prefix.cpp /tmp/rm9-audited.cpp
g++ -O3 -std=c++20 /tmp/rm9-audited.cpp -o /tmp/rm9-audited
```

Use `/tmp/rm9-audited` for the whole-manifest replay at its original argument layout. Recompute orbit counts before using any shard count from an older run. The one-flip audited output is recorded below.

## Audited replay: one-flip exclusion restored

The corrected checker rejects all **94** size-fourteen representatives (17 and 8 opposite checks at local counts zero and one). It rejects 842 size-sixteen representatives with the stronger key. For the sole remaining manifest row, extras `3:+,21:+,42:+,70:+,88:−,93:+,107:+,117:−`, centered weight 65 and local count one, the old and corrected drivers both list exactly one positive-site case: the empty list. No positive-site orbit identification occurs for that row, so its original exact opposite rejection is unaffected and can be used. Total size-sixteen counts are still 52 and 791 representatives, with 36 and 430 checks and no survivors. Both representative manifests are unchanged.

Thus the exclusion of **one flip at half-distance 160** is restored, using corrected or independently unaffected exact checks. The three-flip results are a separate coverage audit. The overall cap is unchanged, and the whole branch replay is not verified in Lean.
