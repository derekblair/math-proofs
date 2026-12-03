# Balanced nine-variable NL 242: the anisotropic rank-two case is impossible

This closes the rank-two, weight-192 quadratic residue case of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/abs/2610.17897).
It does not decide the other surviving residue cases or settle the
open problem. The proof is computer-assisted with exact integers,
not Lean-verified or independently reviewed.

By the preceding reductions the only remaining profile is
`(t,m,d)=(0,16,140)`, and its centered ternary inverse has one of
[two signed-affine templates](RANK-TWO-SIXTEEN-DEFECT-ORBITS.md).
Write the half difference as `v=h+e` with `h=0` on the active
spatial plane `L`, and `e` the two-variable bent sign table on
that plane, extended by zero. The half sum has `|Hu| >= 4` on
each of the three nonzero active frequency sectors. Since the
9-variable cap gives `|Hu|+|Hv| <= 14`, any frequency with
`|Hv|=14` belongs to the single zero active sector, a coset of
the annihilator of the plane direction.

Translation/linear maps of the signed defect frequencies,
together with an affine sign character, transport `Hh` by the
same signed permutation and transport `h` by a dual affine
spatial map and sign character. This follows from the Walsh
translation and modulation identities, and the centered ternary
lift commutes with spatial signed permutations. Thus they also
transport `e` to a signed table on a zero plane of the template,
preserving every magnitude of its Walsh transform. The original
zero active sector can map to **any** of the four cosets, not
necessarily the one containing zero.

For a candidate plane `P=a+D`, the transform of its bent table
has magnitude 2 and has sign `(-1)^(a dot x)` times a constant
on each coset of the annihilator of `D`. At a frequency where
`|Hh(x)|=12`, equality of the two signs yields `|Hv(x)|=14`.
Hence if both signs occur among the high coefficients of
`(-1)^(a dot x) Hh(x)` in a coset, that coset is forced to
contain a frequency with magnitude 14, regardless of the signs
chosen for the bent table.

The exact replay computes both transforms from the templates by
direct character sums, lists every zero plane (its fourth sorted
point is the XOR of its first three), and checks the sets of
high signs in all four cosets. For **each** of 32,946 and 32,850
zero planes in the respective templates, **all four cosets**
contain both high signs. This contradicts the one-coset
condition. No search over the complementary half sum is needed.

Replay: `python3 radical-rank-two-final.py`. The linked prior
reductions and their separate exact certificates are needed for
the full rank-two exclusion.
