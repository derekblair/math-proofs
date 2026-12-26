# In the two-positive sixteen-correction case, a transverse half uses at least seven sites

In the 23-point branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), an affine-basis seven-cut with sixteen corrections now requires two positive signs at its centered peak. For a transverse radical, the Walsh-support half cannot contain three or five corrections, at either remaining distance. The larger support counts and interior radical remain open. This is an exact finite exclusion, not Lean verification.

Write B for the number of sites in the support half and t for its number of positive signs. At the centered −54 peak, T=−12 and the phase sign is positive. Move the transverse radical to the high axis and the support half to high bit zero. The mate outside the short-frequency hull has signed value −36+6(B−2t) in the palette, so B−2t is 3 or 7. In particular B=3 forces t=0 and B=5 forces t=1.

Each support-half low XOR is zero. For B=3, the three negative sites are a two-plane minus its zero, and both positive sites are in the ordinary half. For B=5, the positive support location is the XOR of the four negative support locations, and the other positive site is in the ordinary half. There are 21 centered zeros on the ordinary half before subtracting its correction count. Thus the opposite capacities are 8 and 10, ruling out budget 20 and allowing at most one collapsed pair at budget 23.

Enumerate the signed low support shapes with at most one collapsed site, quotient by the exact seven-coordinate permutations, then place the remaining positive ordinary positions up to the stabilizer of the support shape. Complete the negative ordinary positions under the full XOR, paired scalar, rank and signed pin conditions. For B=3 the 14 input charts leave 1,514 pins; all 2,762 opposite means fail. For B=5 the 178 input charts leave 6,978 pins; all 9,532 opposite means fail.

Decode and unpack [the exact replay](w136-m23-min7-r6-k16-twopos-trans-low-2228.tar.gz.b64), then run `bash replay.sh`.
