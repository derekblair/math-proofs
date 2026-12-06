# Couple cubic opposite parity to the selected correction sites

In the zero-pair replay for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), the [prefix parity screen](RANK-EIGHT-D160-PREFIX-PARITY.md) discards the degree-three equations when the selected opposite sites are not all fixed. Those equations can instead be enforced as exact linear constraints on the pending selections. The current replay is not a closure or a Lean result.

Let the unknown affine bit be l(y). As in the earlier screen, the mod-four Möbius coefficient of the actual orientation parity equals that of eta+l-2 eta l, where eta is a fixed binary quadratic. For any degree-three mask t, the coefficient of the linear term l vanishes modulo four. The contribution from eta l after division by two is the degree-three binary coefficient of eta l. It depends linearly on the coefficients of l, not on its constant term. If b is one of the six cube coordinates, its contribution is the degree-three Möbius coefficient of eta(y)y_b modulo two.

The linear part of l is exactly the xor of the projected opposite sites selected by the loss subset. Thus for each cubic mask there is a known row of selection bits; xor that row with the corresponding row of orientation-high-bit variables to recover the needed equation. For higher degrees the row of selection bits is zero. Unavailable orientation bits are fixed at zero. Already selected correction sites move their contribution to the right hand side. The resulting binary system also includes the parity of the remaining subset cardinality and the parity of any cut whose feasible negative-count mask contains only even or only odd counts. Inconsistency rejects a subtree. Row reduction can also force individual selection bits. The full leaf verifier remains in place; no nonzero-pair replay is affected.

The cubic identity passed 512 exact variable-reference controls and 256 Fourier-positive complete assignments. The earlier eight-leaf candidate is rejected with its three local budget passes preserved. Priority replays and disjoint positive-orbit shards are in progress. No speed or whole-branch result is claimed.

```bash
set -euo pipefail
cd exploratory
python3 rank-eight-d160-linked-parity-control.py
python3 rank-eight-d160-prefix-parity-patch.py \
  rank-eight-d160-audited-joint-moments.cpp >/tmp/rm9-prefix.cpp
python3 rank-eight-d160-linked-parity-patch.py /tmp/rm9-prefix.cpp >/tmp/rm9-linked.cpp
g++ -O3 -std=c++20 /tmp/rm9-linked.cpp -o /tmp/rm9-linked
/tmp/rm9-linked 5 2 31 35 1 -1 0 47 -1 76 -1 116 1 124 -1
```
