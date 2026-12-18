# Weight 128: the last deviation-two profile is impossible

In the rank-six weight-128 residue of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/abs/2610.17897),
deviation two is impossible. At deviation four the two-flip
profile is likewise impossible, so only four deletions remain
at that deviation. These are local restrictions, not an
exclusion of weight 128 or a Lean result.

The rank-six formulas of the [zero-root analysis](RANK-SIX-ZERO-ROOT.md)
hold here after shifting the distinguished radical row:
d=172-(t+m)/2 and h0+2h2+2(t+m)=80. Since h0>=2 and d is
even, t+m<=36. When t=2, one flip alone needs 64 lows.
With two deletions, the signed change of the root table has
two terms of magnitude one. Its real Walsh transform has
magnitude two on one affine hyperplane of the six active
frequencies and zero on the complementary affine hyperplane.
The normalized Y means on the first hyperplane are -6 or
-10, requiring a low at each of the 32 frequencies. The
unchanged hyperplane has mean -8. Thus m can only be 34:
the two excess lows can affect at most two non-origin rows
there. Indeed the possible local low counts at mean -8 are
0, 2 and 3, and the number of non-origin magnitudes differing
from six equals that count.

This is impossible, because each non-origin row needs a
change on the unchanged hyperplane. For a six-variable
ternary row v, the projection of H_6(v) onto an affine
hyperplane is the five-variable Walsh transform of the
pairwise sum or difference table of v in the dual
translation direction, up to a sign convention. The pair
table entries lie in [-2,2]. If the projected spectrum were
entirely divisible by three, invertibility of the
five-variable transform modulo three would make every pair
entry zero modulo three, hence zero over the integers.
The entire projected spectrum would vanish. In particular
it cannot have all 32 magnitudes equal to six. There are
three non-origin rows and only two possible changes.

For deviation four with two flips, the same signed change
has two terms of magnitude two and Walsh magnitude four
on one hyperplane. Now the changed mean values are -4 and
-12, again requiring one low at every changed direction.
This time t+m<=36 forces exactly 32 lows and leaves none on
the unchanged hyperplane. The same pair-table contradiction
applies. One flip and two deletions already require at least
48 lows by the [small-root census](RANK-SIX-ZERO-ROOT.md).
