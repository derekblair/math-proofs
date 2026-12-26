# Rank-six class-zero count fourteen, quota zero excluded

There is no count-fourteen rank-six class-zero short-side correction
with no occupied centered-zero sites in the minimum-cut-eight,
25-point, weight-136, half-distance-158 chart. Quotas one through
four at count fourteen remain open. This is not a Lean certificate
or a resolution of the full balanced-nine problem.

The capacity, paired palettes, and separate moment intervals reduce
3,427 oriented count/split possibilities to 1,176. The signed-base
linear symmetries and affine layer shears partition these into
91 directional and split cases: 86 interior and five transverse.
The orientation and active population are retained under
relabelling. The same generic mode screen retains the modes of
all 33,220 independently checked orbit representatives from the
earlier count-twelve calculation.

## Interior search

Use the exact indexed quotient join and the sheet-lift test from
the count-eighteen archive. The new XOR gate computes the parity
of each allowed disagreement count on the projected side. Given
a partial signed selection, a seven-bit state records the XOR of
the projected positions and the parity of negative signs.
A suffix table, indexed by remaining cardinality and zero quota,
combines the exact parity transitions. If no suffix can reach
the projected parity conditions, that node is safely discarded.
The original scalar join, exact moments, and literal lifted
Walsh checks are retained. Three controls compare all accepted
seed rows with and without the new gate.

The 86 interior modes yield 287,144 matched seeds, 31,232,768
gauge-fixed lifts and 334,192 signed pins. The per-mode
opposite tests were all negative.

## Transverse search and final audit

Normalize the layer-normal direction to `z=64,h=0`. For each
active size p in `{3,5,7,9,11}`, enumerate the smaller signed half
directly, keep its coordinate-wise palette feasibility, then
quotient by the linear base stabilizer. Independent re-expansion
checks the complete fixed-side bank in all five cases. Constrained
cardinality search on the other half checks all 468 representatives.
It yields 58,230 additional signed pins.

An independent integer-character replay checked all 392,422
signed pins, and independent signed orbit re-expansion assigns
each to exactly one of 33,825 retained representatives. Both
opposite solvers reject all 63,414 quota calls. The plain opposite
solver shares the mathematical reduction and omits the optional
pruning flags; the relevant raw-pin and signed-orbit audits are
separate implementations.

## Replay

Use the prior count-eighteen archive for the base and shared
lift, orbit and opposite solvers. Regenerate the 144 quotient maps
as for count twelve. Compile the attached C++20 sources (with
`-O3 -mpopcnt`), stripping the filename prefixes. Compile the
earlier transverse quotient tool as `TransverseVOrbits-clean`.
Keep the dependency utility paths as in the earlier replays.
The frozen oriented-mode ledger is supplied. Run the scripts:

1. `bash run-k14-q0-projected.sh 91`
2. `bash run-k14-q0-interior-audit.sh`
3. `bash run-k14-transverse-banks.sh`
4. `bash run-k14-transverse.sh`
5. `bash run-k14-q0-final.sh`

The signed orbit bank is also supplied in a lossless compact
format. Decode the numbered base64 parts separately and concatenate
them in order, then `xz -dc`. The resulting binary table stores
the 14 positions column-wise and the decoder recovers the signs
from the centered base. Run `python3 k14-q0-bank-codec.py decode
<base> <binary-table> <orbit.pins>`.

Compressed SHA-256:
`e671f7496e7d24867b28d42bb57c801073d078ef9b58e25ad7259d40e55d0951`.
Decoded text SHA-256:
`07f2a27a49c31ab85e7badf13356ed59340839e59bf5cbbc42880de51905dde4`.
