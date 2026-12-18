# Twelve flips are impossible at half-distance 162

This closes the twelve-flip case in both remaining rank-eight
profiles of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
It combines the exact local replays with a published coding
theorem. It is not an end-to-end Lean verification and does
not settle the other even flip counts.

The [short-side](RANK-EIGHT-D162-TWELVE-FLIP-SHORT-REDUCTION.md)
and [eight-site](RANK-EIGHT-D162-TWELVE-FLIP-EIGHT-SITE-EXCLUSION.md)
exclusions show that every nonconstant affine direction on
the 25 ternary spectral sites has at least nine sites on
each side. Consequently the affine evaluation code C is a
binary linear length-25 code of dimension nine and minimum
nonzero weight at least nine. The dimension follows from
the full affine rank eight of the spectral support. The
all-one word is the evaluation of the constant-one function.

Parity of Hamming weight is a linear functional on C, and
is nonzero because the all-one word has odd length 25.
Its kernel is therefore a binary linear code of length
25 and dimension eight, whose nonzero weights are even
and at least ten. This contradicts Øyvind Ytrehus and Tor
Helleseth, [*There is no binary [25,8,10] code*](https://doi.org/10.1109/18.54894),
IEEE Transactions on Information Theory 36(3), 695–696 (1990).
The opening page of the [original article](https://ir.lib.nycu.edu.tw/server/api/core/bitstreams/c0a1cb70-dc1e-474d-8c6e-2fca69d8a8ef/content#page=4)
states the nonexistence result, and the
[exact code table](https://www.codetables.de/BKLC/BKLC.php?k=8&n=25&q=2)
records the corresponding upper bound nine. Equivalently,
distance at least twelve is itself impossible by the
binary Griesmer bound (12+6+3+2+1+1+1+1=27>25),
so in the even subcode the disputed distance would be
exactly ten.

Thus the earlier [residual-code narrowing](RANK-EIGHT-D162-TWELVE-FLIP-RESIDUAL-CODE.md)
is superseded for closing this case; no classification of
the nine-site directions is needed. At half-distance 162
only the even flip counts zero through ten remain.
