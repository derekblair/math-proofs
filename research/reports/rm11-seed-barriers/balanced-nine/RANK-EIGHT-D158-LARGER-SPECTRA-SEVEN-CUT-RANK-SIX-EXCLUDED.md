# At distance 158, seven-point minimum cuts are impossible from 29 spectral points onward

In the weight-136, rank-eight residue of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), the distance-158 relation is m+w=43. Here m is the spectral size and w is the total correction budget. For m≥29, every cut has size at least eight. More generally, for every m≥25, a minimum cut of size seven cannot have affine rank three or six. No eight-cut or larger case is excluded by this result. This is a written reduction and exact integer replay, not a Lean proof or a solution of the conjecture.

## The deficient shapes

For a seven-point side of rank three, four, or five, normalize a signed affine basis and enumerate the remaining short sites and signs. The signed phase palette gives the exact possible pairs of Fourier squared mass and phase-weighted signed mass. These must equal 128k and 16B, respectively, where k is the local correction count and B is the support-half count. The rank-three shapes all fail the test with the ordinary phase bound. For rank four and five, the favorable term in the opposite capacity inequality is now

`m + 20 + 4w - 7 - u = 56 + 3w - u,`

where u is the centered short weight. Thus the inequality is strongest at smaller w. At w≤14 the joint signed-moment and radical-capacity census excludes all ranks four and five. At w=16 or 18 only centered weights 56 (rank four) and 68 or 80 (rank five) remain. The [two-support peak obstruction](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-AT-LEAST-FOURTEEN.md) also discards B=2 at weight 68; it is independent of the ambient opposite-side size.

## The affine-basis shape

For rank six the normalized short peak has magnitude 54 and the centered weight is 86. Its residue gives even k≥12. The budget w≤18 leaves k=12,14,16,18. Using the actual signed short chart and each possible phase radical, the new peak-and-capacity rule is

`upper ≥ 2k − 2w + 20 + 4p.`

Here p is the number of collapsed pairs and upper counts the centered zeros left on the opposite phase half after accounting for the short ordinary corrections. The exact necessary peak ledger covers both peak signs, all normalized radical weights, both halves when needed, and all collapsed-pair counts compatible with the budget.

The previously regenerated local signed pin charts at k=12, 14, 16 and 18 remain a superset: the hundreds of local scope checks and signed palette conditions are unchanged, and every smaller-budget capacity restriction is stronger. This transfer does **not** reuse any opposite-mean outcome. In particular the opposite size has changed. The [k12](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-AT-LEAST-FOURTEEN.md), [k14](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-CUT-AT-LEAST-SIXTEEN.md), [k16](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-AT-LEAST-EIGHTEEN.md), and [k18](RANK-EIGHT-D158-TWENTY-THREE-POINT-SEVEN-BASIS-EXCLUDED.md) reports give the local source and case partitions. In the broader distance-158 k16 transfer, the separate all-negative and two-positive reports linked by the k16 report both supply pin banks.

At w=12 or 14 no rank-six pin gets past the new capacity test. At w=16 or 18 all compatible opposite means fail the exact spectrum-size and minimum-seven checks. For example, the k=16 banks give 1,972 tests at w=16 and 21,938 at w=18 before duplicate rows are removed; the k=18 banks give 2,942 tests at w=18. The fresh standalone replay agrees on all 27,482 tests across 40 exact shards. No sampled or timed-out case is used. As all local counts are at least twelve at this rank, smaller w require no new computation.

Decode the concatenated base64 parts of the exact replay, in order: [0](w136-large-d158-min7-r6-0126-part0.b64), [1](w136-large-d158-min7-r6-0126-part1.b64), [2](w136-large-d158-min7-r6-0126-part2.b64), [3](w136-large-d158-min7-r6-0126-part3.b64), [4](w136-large-d158-min7-r6-0126-part4.b64), then run `bash replay.sh` with Python 3, Node.js and C++20. The replay includes the signed moment census, peak ledger, capacity-screened local pin banks with a regenerating filter and source manifest, and the new exact opposite tests. The local banks themselves can be regenerated from the earlier linked source replays.
