# Thirteen flips: nine-site directions need at least eleven local corrections

This is a partial exact result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It assumes at most one collapsed pair in the direction. It does not close the branch or provide Lean verification.

**Audit correction (Dec 4):** The earlier full-rank replay used the wrong opposite centered weight. The correct sum of the two centered weights is `128 + totalFlips − 3p`. The weight-84 opposite predictions below come from new replays using that identity and 18 opposite spectral sites. No counts are carried forward from the affected run.

The [deficient-rank replay](RANK-EIGHT-D160-NINE-SITE-TEN-DEFICIENT.md) excludes ten corrections without the energy filter. Full rank has three signed templates. Weight 72 has no scalar placements. Weight 90 has no local correlation pass even at the weaker fifteen-flip threshold, and the thirteen-flip threshold is four higher. For weight 84 the signed palette at the peak allows only zero or two positive correction terms. With zero positive terms exhaust the sixteen four-bit prefixes of the negative set. With two positive terms exhaust sixteen disjoint residues of the signed positive-set orbit index. The coordinate-permutation action preserves the template and the peak.

The 32 corrected weight-84 groups give 23,259,564 scalar placements, 5,951,831 rank-six phases, and 224,724 signed pins. Of these, 226,740 opposite budget checks (some local placements need two) all fail the mean test. Together with the [lower counts](RANK-EIGHT-D160-THIRTEEN-FLIP-NINE-TEN-SHAPES.md), this excludes local counts through ten in the required cap.

```bash
set -euo pipefail
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-full-nine-ten-phase-w11.cpp -o /tmp/rm9-nine
/tmp/rm9-nine 13 10 63 -1 -1 0 1
/tmp/rm9-nine 13 10 15 -1 -1 0 1
for i in {0..15}; do
  R7_POS_QTY=0 R7_NPRE=4 R7_BPRE="$i" /tmp/rm9-nine 13 10 3 -1 -1 0 1
  R7_POS_QTY=2 R7_POS_TOTAL=16 R7_POS_INDEX="$i" /tmp/rm9-nine 13 10 3 -1 -1 0 1
done
```
