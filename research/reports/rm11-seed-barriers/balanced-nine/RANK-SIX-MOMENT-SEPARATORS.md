# Integer certificates for paired moment modes

A mode fixes the size, zero quota, direction, phase and active
split. For each of 64 paired frequencies consider all allowed
tuples (c,d,s) of active coefficient, inactive coefficient and
shared palette sign. Map each tuple to its five-moment vector
(c^2,d^2,sc,A0*c,A1*d). A real candidate must choose one point
from each row, summing to (64*p,64*n,8*p,64*(p-a),64*(n-b)).

Two conservative certificates exclude modes without selecting
supports. For an integer direction w:

* The sum of row minima and the sum of row maxima bound the
  target's dot product with w. A violation is an integer
  separating inequality. A small-coefficient scan found the
  same energy-minus-alignment inequality for K14, z61, h0,
  p14 and each of quotas 1 through 4.
* If all values in each row agree modulo m, their sum must have
  the sum of those row residues. A mismatch excludes the mode.
  Modulus 0 in the certificate means equality over the integers.

The C++ scan is entirely integer. The Python LP in search mode
only proposes directions, and the lattice search proposes a
congruence from a Hermite normal form. Standalone check and
check-lattice modes reconstruct the base and all row options
and replay the resulting integer certificates independently,
without SciPy or SymPy. They do not claim remaining modes
are feasible.

| Size | Quota | Canonical modes | Linear | Lattice | Distinct excluded |
|---|---:|---:|---:|---:|---:|
| 14 | 1 | 145 | 12 | 2 | 14 |
| 14 | 2 | 150 | 19 | 4 | 22 |
| 14 | 3 | 96 | 17 | 4 | 20 |
| 16 | 0 | 81 | 0 | 1 | 1 |
| 16 | 1 | 97 | 4 | 2 | 6 |
| 16 | 2 | 79 | 7 | 4 | 11 |

For rows with a nonempty ledger, run the attached checker with
arguments SIZE BASE JOBS check LINEAR_LEDGER or SIZE BASE JOBS
check-lattice LATTICE_LEDGER. Use the same class-zero base as
for K14 quota four. Only exact reconstructed certificates are
counted. These are local exclusions, not a Lean certificate or
an answer to the balanced-nine open problem.
