# Relation-code symmetry reduces the nine-site signed shape bank

This is a partial structural result and exact census for the 15-flip branch of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It does not change the distance cap or provide Lean verification.

## Signed affine equivalence through a small relation code

Let (s) distinct spectral sites (u_i) affinely span dimension (r), and write (epsilon_i=(-1)^{a_i}) for their signs. Let (Dsubseteq\mathbb F_2^s) be the nullspace of the matrix with columns ((1,u_i)), and let (d=s-r-1). Choose any row basis of (D), put its basis vectors into a (d\times s) matrix (B), and retain:
- the multiplicity of each of the (2^d) column types of (B);
- the vector (Ba), i.e. the signs evaluated along the basis relations.

These data, up to one simultaneous linear change of coordinates in (mathrm{GL}(d,2)), classify the signed shape under affine recoding, choice of site order, and multiplication of signs by affine characters.

Indeed, each of those transformations preserves the data up to relation basis. Conversely, match the columns under a linear map attaining equality of the data, and use any bijection within each type. The relabelled relation codes agree, so the two augmented point matrices have the same row space. Their full row rank gives an invertible row transformation carrying one to the other, and the common constant row makes this an affine point map. Equality of (Ba) says that any remaining sign discrepancy is orthogonal to (D), hence is an affine character on the sites.

The exact checker does more than compare invariants: for every raw signed shape it explicitly reconstructs the affine map and sign factor to its class representative, verifies the linear part is invertible and checks every marked point and coefficient. The signed Walsh transform transports the phase/palette conditions and the signed corrections under these same changes of coordinates.

| Affine rank | Normalized signed nine-site forms | Affine signed classes |
|---:|---:|---:|
|5|20800|22|
|6|6384|17|
|7|240|6|

At eight local corrections, the scalar and phase screens leave no rank-five class; the three rank-six cases are ((w,E_1,E_2,s_1,s_2)=(66,3,60,-,+),(72,15,51,+,+),(78,3,12,-,-)). The first and last use the half-XOR mode, and the weight-72 case uses constant flag one. At full rank there are two classes, with extra point 3 or 15 negative and respective centered weights 84 and 90. This is a shape screen, not yet an exclusion of eight local corrections.

The same relation argument for eight sites of affine rank six has (d=1). For the relevant two kinds, the positive extra 3 and positive extra 7 give the same signed four-point relation, and the negative extra 15 and negative extra 31 give the same signed six-point relation. One member of each pair suffices for future full phase replays.

## The weight-82 case at twelve corrections, on eight sites

Independently of the new reduction, replay both normalized weight-82 half-XOR shapes at (k=12) and every (0\le j\le3), setting the total flips to 15 and the opposite site count to 17. The eight exact groups give 7,639,960 projected rows, 41,630,198 scalar lifts, 35,192,236 rank-six phases and 951,378 signed pins. All 523,650 opposite mean checks fail. For rank-six eight-site sides, the count-12 branch now leaves only weight 76.

## Replay

From `exploratory/`:
```bash
set -euo pipefail
for r in 5 6 7; do python3 rank-eight-d160-w15-size9-signed-relation-orbits.py "$r" 8; done
g++ -O3 -std=c++20 rank-eight-d160-w15-r6-means.cpp -o /tmp/rm9-eight
for e in 2 3; do
  for j in {0..3}; do R6_TOTAL=15 /tmp/rm9-eight 12 "$j" "$e" 82 1; done
done
```
