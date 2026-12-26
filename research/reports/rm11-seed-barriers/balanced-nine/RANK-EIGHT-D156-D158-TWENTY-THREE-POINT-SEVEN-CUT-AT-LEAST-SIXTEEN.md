# A minimum seven-cut needs at least sixteen corrections

In the 23-point branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), a seven-site short side needs at least sixteen local corrections at either remaining distance. The [previous result](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-AT-LEAST-FOURTEEN.md) gave this floor at ranks four and five and ruled out twelve at rank six. This note closes fourteen at rank six. Rank three is impossible by the attached signed-moment replay over its 32 normalized charts. The case of sixteen or more corrections and the original conjecture remain open. These are exact finite replays, not Lean verification.

## The remaining fourteen-correction cases

The [peak and phase reduction](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-FOURTEEN-TRANSVERSE-EXCLUDED.md) forces one positive correction after centering the −54 peak, excludes a transverse radical, and excludes two sites on the support half for an interior radical. To bound the remaining support count B, fix the low Hamming weight of the positive and the weight populations of the thirteen negatives. Their exact Walsh sums on each frequency layer are given by the corresponding Krawtchouk coefficients. Enumerate the possible squared and signed masses in each layer and impose Parseval, the phase mass 16B, and the peak-mate palette. The low period fibers have capacity two, so the difference between same-sign and mixed-sign doubled fibers also gives a necessary integer bound on the sum of squares on the hull.

The exact signed-moment replay leaves the following interior cases, with the same possible parameters at both budgets. The radical weights are weights in the six-bit short frequency hull.

| B | Positive on support? | Support bit h | Radical weights |
|---:|---|---:|---|
| 4 | no | 0 | 1–6 |
| 4 | yes | 1 | 3, 4 |
| 6 | no | 1 | 1–6 |
| 6 | yes | 0 | 1–6 |
| 8 | no | 0 | 3, 4 |
| 8 | yes | 1 | 1–6 |
| 10 | no | 1 | 1, 2 |
| 10 | yes | 0 | 3, 4 |

The [four-support proof](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-FOURTEEN-FOUR-INTERIOR-EXCLUDED.md) handles both B=4 rows.

## Six sites on the support half

For B=6 normalize the radical by the full seven-coordinate symmetry, using weights 1, 3 and 5 as representatives. The support-half XOR is e when h=0 and zero when h=1. In low coordinates there are three possible multiplicity patterns: three doubled cosets, one doubled coset plus an affine plane of singles, or six distinct sites in an affine circuit. The first is possible only when the support-half XOR is e. In the latter two options the high-bit parity on singles is fixed by the total XOR and the doubled sites. Affine high-bit shears realize all even patterns on the plane or circuit, with independently chosen swap at the double if present. This normalizes the high choices while preserving all signs. When the positive is ordinary, retain both of its possible high bits.

The exact enumeration gives 8,380 normalized charts. Paired scalar checks and the required total XOR equal to the period vector leave 224,120 scalar rows, 100,444 rank-six phases and 17,016 signed pin rows. Budget filtering and the verified stabilizers of the signed support and positive, including high-bit shears, leave 1,530 rows. All 833 w=20 and 3,498 w=23 opposite means fail.

## Eight or ten sites on the support half

Use the same normal forms in reverse: there are only six or four ordinary corrections. Their projected XOR is zero; their high-bit parity is fixed by whether their half is bit one or zero. For six ordinary sites the distinct-point case is the six-site circuit, with just one even dependence. For four ordinary sites the projections are an affine plane or two doubled cosets. Thus an affine high-bit shear again normalizes the singles exactly. Enumerate the possible positive and negative ordinary positions with their centered signs. If the positive is on support, keep both high bits after reducing its low position by the exact ordinary stabilizer.

There are 1,794 normalized signed input charts. Exhaustively check the support completion using the allowed count intervals from both entries of each radical pair. The replay checks 2,156,240 scalar rows and 958,912 phases of rank six, with zero solutions matching the signed pins and support half. This rules out B=8 and B=10 without any opposite-side search.

Use the [combined interior replay](w136-m23-min7-r6-k14-interior-complete-2156.tar.gz.b64) together with the linked four-support proof. The code regenerates the signed moments, chart banks and exact checks. It uses Python 3, Node.js and a C++20 compiler.

One short type improves further at distance 158: a rank-five short side of centered weight 92 needs at least eighteen corrections. At k=16 its +60 peak forces T=14 and hence exactly one negatively aligned correction; the signed-moment and two-pin checks leave B=4 or 6. For a transverse radical there are only 18 zero sites on the opposite half, giving upper≤18−16+B≤8. The opposite budget at w=20 requires at least 16, impossible. For an interior radical, test the exact scalar palette at the peak mate, using the two possibilities for the location of the single negative. Count the actual zero sites on the appropriate opposite half of each normalized chart. The [twenty-chart check](w136-m23-min7-r5-k16-peak-all-2158.py) finds no combination passing the same budget. This extra bound does not apply at distance 156.
