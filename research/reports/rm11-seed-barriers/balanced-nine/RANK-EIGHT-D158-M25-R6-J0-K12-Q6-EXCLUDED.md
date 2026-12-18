# Rank-six class-zero count twelve: exact quota-six exclusion

No short-side correction in the half-distance-158, weight-136,
minimum-cut-eight 25-point chart has rank six, class zero, count
twelve, and six occupied sites where the centered base vanishes.
This does not resolve the full balanced-nine problem and has not been
certified in Lean. Quotas zero, one and two were excluded separately.
Quotas three through five are not excluded by this report.

## Coverage and exact search

The existing atlas has 167,727 signed zero-site supports up to the
centered-base group. A second canonicalization computes the least
representative using explicit masks for all 128 shears rather
than Gaussian pivot choices. All keys are distinct and the count
equals the independent Burnside value. Therefore no orbit is
missing from this atlas. The static-bank pass processed all 167,727
representatives, including charts ruled out by the earlier moment
screen. The final exclusion does not depend on that screen or its
state limits.

After fixing six signed zero sites, the other six signs are fixed
by the nonzero centered base. Enumerate the six sorted positions
as their first and last triples. The left bank is grouped by
triple XOR, and cutoff tables enforce that its last position is
strictly before the first right position. The modulo-four palette
condition fixes the full XOR: each signed palette entry is 2 mod 4.
All other bucket and posting tests are exact necessary conditions.

The expensive posting structure is built once for the centered
base. For each frequency, it indexes all unions of the four
possible left-triple disagreement counts. A fixed zero support
only changes which union to query at each right disagreement
count. Thus the lookup tables do not need to be rebuilt per
conditional problem. The exact sign, rank-six phase, oriented
half-capacity, and alignment tests are repeated after the join.

| Stage | Total |
|---|---:|
| Signed zero patterns, 82 sealed chunks | 167,727 |
| Triple joins after 24 palette positions | 330,578 |
| Pass the radical and half-capacity test | 47,784 |
| Pass the full 128-frequency palette | 3,696 |
| Aligned signed pins | 0 |

A separate character-sum and direct ANF program checked all 3,696
full-palette candidates from the 49 nonempty cases. They all have
the required quadratic phase and half-capacity, but fail sign
alignment. In 1,744 cases at least one offending site is a fixed
centered zero; the other 1,952 fail at a nonzero-base site.
No opposite-side calculation is needed. A standalone capped
support control also compared both implementations on 148,512
literal six-site choices across eight conditional patterns.

## Replay

1. Use the base, signed zero atlas and independently audited phase
   table from the [higher-quota report](M25-K12-HIGHER-QUOTA-ATLAS-AND-SIX-MOMENT-SCREEN.md).
   Strip the attached source prefixes. Compile
   `K12QuotaSixStaticBanks.cpp` and `AuditK12CanonicalAtlas.cpp`
   as C++20 with `-O3 -mpopcnt`.
2. Run `bash run-k12-q6-static.sh` to regenerate the 82 chunks.
   The attached ledger records all exact terminal totals.
3. Run the executable a second time with `PRINT_PREALIGN=1`,
   passing the sorted case IDs in the pre-alignment ledger,
   and run the attached independent Python audit on its output
   (arguments: base, atlas, pre-alignment text, ledger).
   The attached xz text bank already contains that output.

The pre-alignment bank compressed SHA-256 is
`e40372cabea630bc2fc728e18e10bf8605f1965410d5e59abe75b039e62fe796`;
its decoded text SHA-256 is
`7e0cccbee47102c45db865aca8807a92837a9291daee6be82692c7843d87e9fb`.
