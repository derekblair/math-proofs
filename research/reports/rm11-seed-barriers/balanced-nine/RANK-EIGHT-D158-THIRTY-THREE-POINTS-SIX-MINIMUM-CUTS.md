# At least six minimum cuts at an unsigned 33-point extremizer

If a 33-point binary affine set has minimum cut twelve, it has at least six distinct directions whose smaller side has size twelve. This sharpens the unsigned structure within the weight-136, rank-eight distance-158 case of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). It does not exclude minimum cut twelve, impose a signing, or solve the original problem. No claim is made that six is attained.

## Global moment restrictions

Translate the XOR of all 33 points to zero. The even affine evaluations in the 256 tangent directions then have weights 0 at the constant and 12, 14, 16, 18, 20 elsewhere. Let a count weights 12, let g count weights with half-weight odd, and let z indicate whether the normalized set contains zero. Writing W=33−2e for the centered transform at even weight e, orthogonality gives ΣW=256z and ΣW²=256·33. The counts at weights 14, 16, 18 and 20 respectively are

    −2a + g/4 + 24z + 84,
    −3g/4 + 8z + 135,
     2a + 3g/4 − 24z − 84,
    −a − g/4 − 8z + 120.

The same expressions give ΣW³/256=3a+3g/8+25z+30. This is the ordered additive triple count. The repeated-point triples contribute 97z, and the distinct-point triples occur in multiples of six. Thus a≡g/8 modulo two. The eight-variable even half-weight digit is a quadratic function; its possible weights are 0, 64, 96, 112, 120, 128, 136, 144, 160, 192 by the quadratic rank classification and its value zero at the origin.

## Local quadratic and exact spectrum census

Split the set along one twelve-cut. The short support S has full seven-dimensional tangent rank because its Walsh magnitudes |U| are at most eight. The short even relation code has dimension four and minimum distance at least four. The exact column classifier gives 80 shapes; 30 immediately violate |U|≤8. Independently translate the opposite support T of size 21 to XOR zero. If A(y) and B(y) count the dot products equal to one on the two halves, the opposite digit Q(y)=B(y)/2 modulo two is quadratic, and the signed value V(y)=21−2B(y) is normally −3 for Q=0 or 1 for Q=1. The other allowed options are 5 for Q=0, and −7 or 9 for Q=1, subject to |U|+|V|≤9. In each |U|=8 direction Q must be one.

The opposite quadratic also determines g. When A(y) is odd, exactly one of the two ambient even evaluations over y has odd half-weight. When A(y) is even, both have the same half-weight digit, namely A(y)/2 + Q(y) modulo two. This follows by writing the ambient even form with constant bit A(y) mod 2 XOR the layer bit; switching the layer bit complements only the short-side evaluation. The valid interval and parity for a follow directly from g and the four global counts above, allowing both values of z.

For each possible Q, start at V=−3 or 1. Direction y contributes one extra twelve-cut when |U|+|V|=9, except that U=0 contributes two. Parseval fixes the required energy increment in units of 16. Changes with no extra cut are −3→5 at |U|≤2 (one energy unit) and 1→−7 at U=0 (three units). The additional choices cost one cut for a gain of three units at |U|=2, one for a gain of one at |U|=4, or two for a marginal gain of two at U=0. The directions |U|=8, and |U|=6 with Q=0, already contribute one cut each. The lower bound first uses all free gains, then the best available gain per added cut, and intersects with the global interval and parity. Only 248 shape/quadratic cases allow fewer than six cuts, all with lower bound four and even allowed cut count. Thus only a=4 needs reconstruction.

For those cases enumerate the permitted counts of each type of Walsh change with exactly four cuts and the exact energy. Discard an allocation if the inverse at the origin cannot be 0 or 128. The remaining 3,147,990 spectra all have a nonindicator inverse entry. A separate exact interval check already rejects every allocation: in each direction, at a fixed number of changes, count the available positive and negative Walsh signs to bound the inverse value and determine its residue modulo 16. Independent bounds for the two disjoint uses of one menu only widen the intervals. No feasible assignment is discarded by that relaxation. The two reconstruction checks agree that four cuts are impossible.

The [terminal audit](w136-m33-min12-six-cuts-0716-terminal.log) and [source archive](w136-m33-min12-six-cuts-0716.tar.gz.b64) reproduce the classifier, quadratic count and both terminal checks. Decode base64, unpack the gzip archive (SHA-256 `af4e9629f74ebc83a319b827f26b2184d1cecc9c925269cccc8659ca3099d1f8`), and run `bash replay.sh`. This is written reasoning plus exact computational verification, not Lean.

A fresh source-only replay regenerated the classifier and reproduced all three [terminal counts](w136-m33-min12-six-cuts-0723-fresh.log), including the 3,147,990 exact inverse checks.
