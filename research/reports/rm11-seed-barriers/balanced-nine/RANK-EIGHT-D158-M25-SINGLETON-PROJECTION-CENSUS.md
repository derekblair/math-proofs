# Exact normalized singleton projection counts

For the 25-point minimum-eight branch, the [singleton fibre sieve](RANK-EIGHT-D158-TWENTY-FIVE-POINT-EIGHT-CUT-SINGLETON-FIBRES.md)
has been verified in Lean 4.34.1 at its scalar integer interface:
the normalized palette, the two- and four-fibre amplitude menus, and
the two-fibre absolute-sum bound. Only standard axioms are reported.
The geometric reduction and the following census remain outside Lean.

The attached ten short-support rows come from previously constructed
eight-cut charts at ranks five and six. They are controls for this
census, not a complete signed intake for the 25-point case. For each
short chart the singleton characters are linearly independent. Project
an opposite fibre of size k to their d coordinate bits. Each image
cell has capacity 2^(r-d). Enumerate count vectors in the cells with
sum k; weight each by the product of binomial choices in its cells.
This counts actual labelled point sets, not just amplitude signatures.
Join exact amplitude signatures across the two or four opposite
fibres using the normalized local menu at each singleton character.

To keep the baseline comparable, impose zero full tangent XOR on both
counts. In the unrestricted labelled occupancy universe a simultaneous
translation by any tangent vector z changes the total XOR by z, since
there are 17 points. Hence the zero-XOR count is the universe divided by
2^r. The filtered tuples already have zero projected XOR. Translation by
any vector in the common kernel preserves the singleton amplitudes and
uniformly shifts the remaining XOR coordinates. Divide the filtered
count by 2^(r-d). The exceptional quotient cell stays fixed in both
arguments because the translation lies in the short tangent span.

The sampled rank-six charts with four singleton characters retain about
5.32% of the normalized occupancy sets; the rank-five chart with two
retains about 4.72%. Four short-support rows have no singleton cuts and
receive no reduction from this filter. No row is excluded. The census
does not impose the other tangent directions or the signed mean,
and it does not count configurations modulo affine symmetry.

Run `python3 M25SingletonProjection.py m25-singleton-short-charts.txt`.
The histogram computation is checked against direct subsets on 75
small instances. The projected counts are supplied alongside the
source.
