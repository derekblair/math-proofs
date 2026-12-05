# Three flips are excluded at half-distance 160 after the coverage audit

> **Coverage audit completed for three flips.** Earlier size-14 and size-15 outputs were not accepted at face value. The corrected replay and exact proof of coverage reuse below restore the branch exclusion. The former opposite-count table is retained as historical evidence; the audited counts supersede it.

This is an exact exclusion of the three-flip branch in the two remaining rank-eight profiles of [Lou–Xu–Wang, Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). The global cap stays 160. The conjecture and the six other remaining flip counts are open. The branch enumeration is not Lean-verified.

The [fourteen-site reduction](RANK-EIGHT-D160-ONE-THREE-FLIP-FOURTEEN-SITE-MINIMUM.md) forces at least 77 unpaired fifteen-site directions. Such a side must have full affine rank. Use the 3,029 unsigned rank-seven fifteen-site representatives from the [one-flip covering construction](RANK-EIGHT-D160-ONE-FLIP-SIXTEEN-SITE-REPLAY.md). In this application, keep the fifteen-site parent itself and give each of its seven nonbasis points either sign; the basis signs can be normalized to positive. This covers every signed fifteen-site side.

The resulting 387,712 signed coordinate rows give 51,753 scalar-screened entries. There are 32,586 after radical capacity and exact coordinate deduplication, and **17,486** after exact signed relation-kernel matching. No cap was exhausted in that matching. The replay uses the actual opposite side of size 22.

| Local corrections | Representatives | Opposite mean checks | Survivors |
|---:|---:|---:|---:|
| 0 | 11 | 1 | 0 |
| 1 | 238 | 42 | 0 |
| 2 | 4,460 | 1,069 | 0 |
| 3 | 12,777 | 10,938 | 0 |

At count two, the last row has centered weight 66 and seven positive extra points 11, 21, 38, 58, 78, 88 and 107. It has 24 positive-site residues and none at either other positive count. The disjoint strengthened replay checks eight opposite means, with zero survivors. Its last residue (22) also rejects in each of the sixteen independent opposite prefixes with the [Lean-verified mean-energy identity](RANK-EIGHT-D160-OPPOSITE-MEAN-ENERGY.md) as an extra necessary filter. The prefix controls are not added to the counts in the table.

No unpaired fifteen-site side remains, contradicting the required 77. Together with the [one-flip exclusion](RANK-EIGHT-D160-ONE-FLIP-SIXTEEN-SITE-REPLAY.md), this leaves flip counts 5, 7, 9, 11, 13 and 15 at half-distance 160.

## Replay

Generate the unsigned fifteen-site parent bank using the covering construction linked above. Compile the scalar and radical screeners with maximum size increased from 14 to 16 as shown. The ordinary checker expects the total, local count, the first two extras and their signs, the pair cap, and then five (point, sign) pairs. The last value in the manifest is the centered weight and is not a solver argument.

```bash
set -euo pipefail
cd exploratory
export LC_ALL=C
sed 's/s<=14/s<=16/' rank-eight-d160-few-zero-pair-fast.cpp >/tmp/rm9-few-zero-fast16.cpp
sed 's/s<=14/s<=16/' rank-eight-d160-few-larger-radical-fast.cpp >/tmp/rm9-larger-radical-fast16.cpp
g++ -O3 -std=c++20 /tmp/rm9-few-zero-fast16.cpp -o /tmp/rm9-few-zero-fast16
g++ -O3 -std=c++20 /tmp/rm9-larger-radical-fast16.cpp -o /tmp/rm9-larger-radical-fast16
g++ -O3 -std=c++20 rank-eight-d160-small-flip-size16-full.cpp -o /tmp/rm9-small-s16
g++ -O3 -std=c++20 rank-eight-d160-small-flip-size16-pair-cuts.cpp -o /tmp/rm9-small-s16-paircuts
g++ -O3 -std=c++20 rank-eight-d160-signed-kernel-match.cpp -o /tmp/rm9-kernel-match
python3 rank-eight-d160-sign-full-basis.py 15 </tmp/rm9-unsigned-15 |
  /tmp/rm9-few-zero-fast16 15 3 |
  /tmp/rm9-larger-radical-fast16 3 >/tmp/rm9-three-s15.rad
python3 - <<'PY' >/tmp/rm9-three-s15-coordinate.manifest
rows=set()
for line in open('/tmp/rm9-three-s15.rad'):
    z=line.split();s,k,w=map(int,z[:3]);assert s==15
    if int(z[-1])<0:continue
    E=list(map(int,z[3:10]));S=list(map(int,z[10:17]))
    rows.add((3,k,E[0],E[1],S[0],S[1],0,*[v for p in zip(E[2:],S[2:]) for v in p],w))
for row in sorted(rows): print(*row)
PY
/tmp/rm9-kernel-match 15 </tmp/rm9-three-s15-coordinate.manifest >/tmp/rm9-three-s15.manifest
while read -r -a a; do
  if [ "${a[*]}" = "3 2 11 21 1 1 0 38 1 58 1 78 1 88 1 107 1 66" ]; then
    for i in {0..23}; do
      R7_POS_QTY=1 R7_POS_TOTAL=24 R7_POS_INDEX="$i" /tmp/rm9-small-s16-paircuts "${a[@]:0:17}"
    done
  else
    /tmp/rm9-small-s16 "${a[@]:0:17}"
  fi
done </tmp/rm9-three-s15.manifest
```

The 17,486 representative rows in the recorded numeric tuple order have SHA-256 `d35b912478f01e2d5b5604eeb45910c5c12fcb6018077bab7c5415321ed18241`. The particular unsigned normal-form bank used in that run has SHA-256 `9670b25eacadee2dbbcb6695445c8cefe5d7b7606424c8eb862e7aa02bd7efbf`. Alternate choices of equivalent normal forms can change the stream and its digest.

## Corrected orbit key

The [patch generator](exploratory/rank-eight-d160-fix-extended-orbits.py) refines the coordinate color by the bits of **all** extra points and of the chosen peak. For a given ordering of the positive sites, record the sorted multiset of complete coordinate patterns: each pattern contains the fixed color and membership bits in those sites. Equality witnesses a coordinate permutation fixing every extra and the peak, and taking one ordered positive list to the other. Taking the canonical minimum over positive-site orderings covers unordered lists. Thus the orbit reduction is legitimate; it is not sufficient to include only the first five extra points. The colored relation-kernel reduction of signed support shapes is separate and unchanged.

Generate the audited solver before running the commands above:

```bash
python3 rank-eight-d160-fix-extended-orbits.py rank-eight-d160-small-flip-size16-mean-prefix.cpp /tmp/rm9-audited.cpp
g++ -O3 -std=c++20 /tmp/rm9-audited.cpp -o /tmp/rm9-audited
```

Use `/tmp/rm9-audited` for the whole-manifest replay at its original argument layout. Recompute orbit counts before using any shard count from an older run. The audited replay is recorded below.

Concrete control: at total 3, local count 3, cap 0, signed extras `63:+,70:−,74:−,88:−,94:+,104:+,110:+` and centered weight 75, the former key generated 25 positive-site representatives. The strengthened key generates 27, restoring one list whose sole positive site is 34. This confirms that the omitted axis colors changed actual coverage, not just a theoretical possibility.

## Audited exclusion restored

The [corrected fourteen-site replay](RANK-EIGHT-D160-ONE-THREE-FLIP-FOURTEEN-SITE-MINIMUM.md) restores the necessary 77 unpaired fifteen-site directions. For the fifteen-site manifest, there are three independently determined coverage outcomes:

* In **16,218** rows, both omitted extras are constant on the old coordinate-color classes. Any permutation allowed by the old key therefore fixes them automatically. The old and corrected orbit relations coincide.
* In **1,082** further rows, the two compiled drivers emit exactly the same ordered positive-site representative list. Both drivers run the same negative-site and opposite checks for each fixed positive selection. Old exact outputs for these rows are safe to use.
* In the remaining **186** rows, the lists differ. All these rows were rerun with every extra included in the key. No surviving opposite case was found.

The [coverage auditor](exploratory/rank-eight-d160-audit-orbit-reuse.py) records one of these verdicts for each manifest row without changing the scalar/radical cover. The sole earlier row recorded in disjoint shards is in the static-safe category. All 24 original shards were checked again in the audit and give zero survivors. The independent 16-prefix control is not counted twice.

| Local corrections | Representatives | Audited opposite mean checks | Survivors |
|---:|---:|---:|---:|
|0|11|1|0|
|1|238|42|0|
|2|4,460|1,075|0|
|3|12,777|10,966|0|

The ordered coverage classification has SHA-256 `a78452ed2ad9f9fe4afbb28026686e387aaa099ccef4633ac6dc12489ffd5f94`; the 186-row changed manifest has SHA-256 `d61a96c8838ca2ff36e0f9069efb39cf782aeac7182046cbd3602e32b738ce5d`. Audited replays still exclude **three flips at half-distance 160**. The global bound remains 160, and this is not a Lean proof of the whole branch.

To reproduce the classification, compile the original ordinary driver and a second copy generated by the orbit patch, then run `python3 rank-eight-d160-audit-orbit-reuse.py /tmp/rm9-small-s16 /tmp/rm9-audited-full /tmp/rm9-three-s15.manifest`. The `rerun` lines must use the latter driver. Running the complete manifest with the audited checker requires no reuse argument and is also valid.
