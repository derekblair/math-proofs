# Effective higher-class metabelian control for Erdős #1160

This packet handles nonsoluble groups of order 15·2^a or 21·2^a. Its preceding all-a proof already includes low-class, cyclic-third metabelian and arbitrary small-derived normal 2-cores.

- [All-height onto-displacement tranche](onto/addendum.md): add higher-class metabelian kernels where a single displacement map surjects onto the third lower-central subgroup, even when that subgroup is noncyclic.
- [All-metabelian effective tail](tail/addendum.md): a sequential commuting-module and exact subgroup-complement encoding counts every metabelian normal 2-core, together with arbitrary small-derived ones, at less than one quarter of the respective dyadic comparator when its larger-branch kernel exponent is at least 167. The same aggregate holds in the smaller finite prefixes stated there; the new intermediate finite windows are **not** closed. Nonmetabelian larger-derived kernels outside earlier cases remain open.

See the [prior scope](https://github.com/derekblair/math-proofs/tree/be78a0bc12ba35336d2adac54bcf4e0057ef2b2c). These are group-isotype upper bounds, not a classification or enumeration of every such group. There is no end-to-end Lean proof, no full 15/21 comparison, and no resolution of #1160. Run `sh replay.sh` from this directory to replay the exact arithmetic and small literal controls.
