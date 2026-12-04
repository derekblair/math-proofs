# Direct one-flip search at size sixteen

This is a checkpoint, not a branch exclusion. The [reduction through fourteen sites](RANK-EIGHT-D160-ONE-THREE-FLIP-FOURTEEN-SITE-MINIMUM.md) requires an unpaired sixteen-site side if the one-flip branch survives. The global cap stays 160. Nothing here is a Lean verification.

## Cover

A full-rank sixteen-site side has a basis of eight points. Delete one nonbasis point to obtain a full-rank fifteen-site parent. Repeating unsigned augmentation starting from the complete thirteen-site bank covers the unsigned parents. For a chosen unsigned normal form, try every sign on the seven extra parent points: multiplying by a unique affine character and global sign normalizes the eight basis signs to positive. When adding the missing point, try both of its signs. This covers every signed sixteen-site side without carrying signed equivalence classes forward through every intermediate stage.

The signed-kernel matcher removes a row only after it finds an actual coordinate bijection. It compares, at each partial assignment, multisets of relation-word data: weight, sign parity, and bits on assigned coordinates. Agreement at full assignment is exact equality of the colored relation kernels. This gives the affine equivalence and permissible sign change as in the [fourteen-site proof](RANK-EIGHT-D160-FIVE-FLIP-FOURTEEN-SITE-REPLAY.md). A search cap conservatively retains cases it cannot match, never discards them.

The thirteen-site control retains all 1,640 distinct tested rows. At fourteen sites a previous exact unsigned cover of 5,807 rows reduces to 839. The same matcher reduces the three-flip zero-pair replay from 5,524 to 2,745 rows. Those counts concern the cover and do not imply the latter replay is finished.

## One-flip local filter

Write `a` for the centered inverse ternary row. The necessary parity condition gives local correction count (k=|\mathrm{supp}`a`|\bmod 2) and fixes the XOR of the correction locations to the XOR of `supp`a``. When (k=0), that XOR must be zero. When (k=1), it pins the single location. At zero collapsed pairs the site must be occupied and the correction sign is the sign of `a` at that site. Check the scalar Walsh palette, reconstruct its quadratic sign, and require polar rank six and the local signed pin. This is only a necessary local test; surviving rows still need exact opposite checks.

The optimized extension updates positive and negative ternary occupancy masks by a one-step cyclic rotation on each character half. Against direct centering, the two extension modes match on 233,472 placements; sampled occupancy masks are also checked before any filtering. In the complete 779,831-coordinate size-fourteen control, the local filter keeps all 25 exact representative rows that passed the ordinary local signed-pin stage. The new sixteen-site replay is in progress.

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
    awk -v d="$((s-8))" '{printf "%s %s",$3,$4;for(i=2;i<d;i++)printf " %s",$(8+2*(i-2));for(i=0;i<d;i++)printf " 1";printf "\\n"}' \
      >/tmp/rm9-unsigned-$s
done
/tmp/rm9-one-flip-direct 16 extend </tmp/rm9-unsigned-15
```

The final checker in `rank-eight-d160-small-flip-size16-full.cpp` takes total count, local count, extras one and two, their signs, cap zero, and the remaining six (extra, sign) pairs. Any survivor must pass that check at its actual opposite support size. No unconditional result about that side is claimed here.
