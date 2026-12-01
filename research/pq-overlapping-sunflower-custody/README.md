# Shared-core custody across overlapping recovery domains

[Proof and exact certificate](PROOF.md) for custody domains with a common core and disjoint petals. A literal byte-field instance uses 12 rather than 14 stored data symbols compared with independent domain copies. Twelve is optimal for that instance's exact declared privacy and recovery family, even for nonlinear storage. This ideal fixed-edition model assumes isolated outputs and trusted physical erasure by honest signers. It does not provide a new encryption or KEM primitive, cryptographic proof of deletion, or production guarantees.

Run `sh run-cold-check.sh` with Python 3.
