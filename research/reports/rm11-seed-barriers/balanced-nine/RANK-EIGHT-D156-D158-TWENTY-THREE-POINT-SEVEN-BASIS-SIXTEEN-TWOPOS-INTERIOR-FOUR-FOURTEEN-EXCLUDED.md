# Four and fourteen sites are excluded in the interior two-positive case

In the 23-point branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), consider an affine-basis seven-cut with sixteen corrections and an interior phase radical. The support half cannot contain four or fourteen corrections. With the earlier exclusions this leaves interior counts six, eight, ten and twelve, all with exactly two positive corrections at the centered peak. The original conjecture is open. This is a written reduction with exact finite replay, not Lean.

Let h be the support bit, B the number of support corrections and t the positive support count. The short peak has T=−12 and positive phase sign. At the interior mate z the signed value is

    (−1)^h A(z) − 36 + 6(B−2t).

The palette restricts B=4 to (z,h,t) = (1,0,0), (1,0,2), (7,0,0), or (7,1,1) after permuting the seven coordinates. The complementary capacity implies that at budget 23 these four rows permit at most 1, 1, 2, and 0 collapsed pairs respectively. Only (7,0,0) can occur at budget 20, with zero collapsed pairs.

At h=0 the support XOR is the high vector, so the projected four sites form a plane and its high column has odd parity. Normalize to a single high one by a shear. At h=1 the support XOR is zero, with a single positive among the four sites; if the projection has two double fibers, one fiber must carry both signs. Both sites of that fiber would lie on centered zeros, violating the zero-pair limit. Thus also use a plane, now with high column normalized to zero. The exact orbit generator uses the seven-coordinate symmetries preserving z and high affine shears fixing the signed support. It enumerates the ordinary positive positions up to the remaining stabilizer.

The four scoped runs leave respectively 12, 11, 50 and 10 signed input charts after the initial paired scalar screen. The exact local completion leaves 26,224 pins. All 400 budget-20 and 32,720 budget-23 opposite checks fail.

For B=14 the same mate equation forces (z,h,t)=(1,1,2). The two ordinary corrections are both negative and their XOR is the high vector, so they have the same low label x of weight three or four. Choose a unit frequency y away from z where x vanishes. We have A(y)=A(y+z)=18 and the ordinary transform V(y)=−2. The two raw scalar entries sum to 48, independent of the support transform. But h=1 gives opposite phase signs; the sum must be a difference of two palette values, of absolute value at most 24. This excludes fourteen directly.

Decode and unpack [the replay](w136-m23-min7-r6-k16-twopos-int-b4-2236.tar.gz.b64), then run `bash replay.sh` with Python 3 and a C++20 compiler.
