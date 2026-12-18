# Coupling both spectral halves narrows the thirteen-correction endpoint

In [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), if the thirteen-correction endpoint has **no nine-site side**, it must have at least **60 ten-site directions**, rather than 52. At least **29** have at most one collapsed pair. Every ten-site shape then has one of just two affine-relation profiles, (4,8,8) or (6,6,8). For the other branch, with at least one nine-site side, three full spectral profiles are excluded and several other profiles lose one or two possible nine-site relation types. This is an exact necessary-condition calculation, not a Lean proof or full endpoint exclusion.

## Coupled extension counts

Fix one cut and consider a nonconstant form on its hyperplane. If the numbers of negative evaluations on the two halves are q and j (each folded separately), the two extensions contribute the folded sizes of q+j and q+s−j, where s is the size of the smaller half. Replacing q or j by its complementary weight only permutes the two folded outputs. The magnitude constraint is the sum of the absolute imbalances from the two halves.

Both sides of the selected full-rank short cut span their seven-dimensional hyperplane: for the large side this follows at once from the imbalance bound. Their squared-imbalance totals and integer Krawtchouk transforms therefore give exact finite lists of possible folded distributions. For each pair of half distributions and each full even-code profile, require a common nonnegative integer column allocation. The row and column marginals are the two halves; the extension-pair marginal is the full profile with the distinguished direction removed. The replay uses exact row reduction and enumerates the remaining free integer variables, checking each accepted witness in the original equations.

## No nine-site cut

A coloop of a ten-site side can be separated from the other nine. Its local imbalance would be eight, impossible when every ambient imbalance has magnitude at most seven. So there are no coloops. The two-dimensional affine relation code on ten labels then covers all ten labels, and has nonzero weight triples (4,6,10), (4,8,8), or (6,6,8). Their exact four-bin folded counts are in the certificate. The opposite 17-site side has minimum smaller cut five and 17 possible residual profiles. Only eight of the previous 13 full profiles survive; the (4,6,10) shape is impossible. All eight require at least 60 ten-site directions. The [correction-pair census](RANK-EIGHT-D160-W13-RANKED-PAIR-SHELF.md) leaves at most 31 repeated-pair directions, giving the 29-direction guarantee.

The exact existing scalar bank at size ten has 29 signed rows of the two possible relation types. Eighteen of these already have direct terminal zero results. Eleven remaining rows have been prioritized. No uncompleted run is an exclusion.

## A full-rank nine-site cut

Its unique affine circuit has length 4, 6, or 8. The opposite 18-site side has 81 admissible residual profiles. Among 273 full candidate profiles with c9>0, the exact allocation admits the three circuit lengths in 265, 259, and 260 profiles respectively. Three profiles admit none. In two, the spectral XOR is in the support, which forbids any deficient cut as well. The third has 12 nine-site directions and no twelve-site directions. It cannot have a deficient line either: the earlier [deficient-line extension count](RANK-EIGHT-D160-W13-DEFICIENT-LINE.md) requires at least 24 twelve-site directions. Thus all three are excluded regardless of the nine-site rank.

The controls check 800 exact synthetic allocation instances and compare the short-side marginals with direct character counts for all 120 normalized nine-site supports and 812 normalized no-coloop ten-site supports. All replay arithmetic is integral or rational. No external optimizer is used.

```bash
python3 rank-eight-d160-w13-coupled-nine-residual.py
python3 rank-eight-d160-w13-no-nine-ten-residual.py
python3 rank-eight-d160-w13-coupled-residual-controls.py
```
