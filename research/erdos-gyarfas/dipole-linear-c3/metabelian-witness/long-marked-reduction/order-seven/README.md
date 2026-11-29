# Heawood marked quotient

See [PROOF.md](PROOF.md). The checked finite certificates and written
coordinate transfer show that every finite affine lift in the given
metabelian dipole Schreier model over the order-seven Heawood marking has
a simple power-of-two cycle. The bound is 32 for odd fibers and 32 times
the size of the 2-primary subgroup otherwise.

Run `python3 verify.py` with Python 3 and SymPy 1.14.0. The verifier does
not use the search program or any unresolved branch. It checks 35 local
weighted-patch nodes, all 128 support masks, flat fallback, and 230 wrapped
lattice certificate nodes. This package is not an end-to-end Lean proof.
