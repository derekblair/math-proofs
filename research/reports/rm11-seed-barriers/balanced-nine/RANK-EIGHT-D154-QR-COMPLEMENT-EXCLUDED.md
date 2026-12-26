# The quadratic-residue eighteen-zero half has no complementary signing

For [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), [half-distance 154 in the weight-136 profile now requires eighteen singular zeros](RANK-EIGHT-D154-EIGHTEEN-ZEROS-NECESSARY.md). This note rules out all such candidates whose seventeen nonzero singular zeros give a binary evaluation code of minimum distance at least six. The rest of the eighteen-zero case, half-distances 156 and 158, and the original open problem are not settled. This is a written obstruction and exact finite replay, not Lean verification.

## Recenter a candidate support before bounding flips

Let (u,v:mathbb F_2^8	o{0,pm1}) be complementary rows, with (U=Hu), (V=Hv), and (S=operatorname{supp}u) of size (z). The Walsh transform (H) is unnormalized. The quadratic (Q) is recovered from (Uequiv4Qpmod8). In particular the XOR of (S) and of its complement vanish: comparing (U(0)) and (U(e_i)) modulo four gives each XOR bit. Translate the support by any (c), translating both rows with it. This keeps (Q) unchanged since the values (0,4mod8) are unchanged by a sign.

If a complement has (|V|le14), its coefficients share one residue modulo four because its support XOR is zero. The residue cannot be zero: then its peak is at most 12 but its average square is (256-z), which is greater than 144 for all three remaining half-distances. Thus (Vequiv 2pmod4). Its residue modulo eight is (2(-1)^{Q'}) for a Boolean quadratic (Q') with the same polar form as (Q). To see this, expand the Walsh characters as multilinear polynomials modulo eight: the quadratic coefficients are four times the binary second moments of the support. Complementary supports have the same second moments modulo two because the corresponding moments of the full eight-cube are even. Modulating (v) by a character translates its frequency coordinates, removing the linear difference between (Q') and (Q) because the polar form is nonsingular. A global sign removes the constant difference. These changes preserve its support and Walsh peak.

With (sigma=(-1)^Q) and (epsilon=Hsigma/16), write (v=-epsilon) on the complement except for (w) sign flips. The signed Walsh row (Y=sigma V) then lies in ({-14,-6,2,10}). Let (m) count its entries in ({-6,2}). The values of (Y^2+4Y) are 12 on those entries and 140 elsewhere. Parseval, together with (sum Y=16sumepsilon v), gives
[
 w+m=(3z-208)/2.
]
In particular (wle(3z-208)/2) without using a lower bound on (m). At frequency zero the unflipped value is (-16+sum_{xin S+c}epsilon(x)), since (sumepsilon=16). Each flip can increase it by at most two, and the palette requires it to be at least (-14). Therefore a necessary condition on the half-sum support, for every (c), is
[
 sum_{xin S+c}epsilon(x) ge 210-3z.
]

## Apply the bound to the QR half

The seventeen nonzero points of the singular zero set span (mathbb F_2^8), and their evaluation code is even. A distance of at least six forces a ([17,8,6]) binary code by the Griesmer bound and evenness. The [published uniqueness classification](https://www.mdpi.com/2227-7390/13/15/2491) reduces this case to the cyclic [quadratic-residue construction](https://www.codetables.de/BKLC/BKLC.php?k=8&n=17&q=2). Reconstruct its columns from the generator polynomial, take a linear basis among them, invert the moment matrix, and check the singular-zero and sign-congruence conditions literally. The exact sign integrality solver from the preceding zero-count exclusion gives eighteen initial singular degrees of freedom, nine after the linear equations of the third layer, and exactly one normalized half. The affine sign normalization changes its spatial support only by a translation; this is already allowed in the recentering bound.

For that literal half, (z=102) and translating by 46 places all 102 occupied positions at (epsilon=-1). Thus the unflipped zero coefficient is (-118). Even allowing all 49 flips, it reaches at most (-20), below the allowed minimum (-14). This rules out **every** complementary signing, not just signings invariant under the cyclic symmetry.

Decode and unpack [the replay](w136-d154-qr-obstruction-1804.tar.gz.b64) and run `bash replay.sh` with Python 3 and C++20. It reconstructs the code, exhausts the normalized half signs, and checks all translated overlaps using exact XOR convolution. The uniqueness theorem is an external mathematical dependency; the replay does not assert that every eighteen-zero evaluation code has minimum six.
