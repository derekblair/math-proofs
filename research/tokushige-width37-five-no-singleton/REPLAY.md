# Replay and scope

This packet certifies length 37, first six ranks, for exactly five early relative column types when all five multiplicities are at least two. Combine it with the [singleton tranche](https://github.com/derekblair/math-proofs/blob/19b95f2ae634eb5d04385f6a29e26e48318d9dfc/research/tokushige-width37-five-singleton/PROOF.md) and the [smaller-type certificate](https://github.com/derekblair/math-proofs/blob/4b30aca0b6936ee1c33e7efc98eec3cbdb666a17/research/tokushige-width37-four-types-complete/PROOF.md) to obtain the at-most-five statement. The two disjoint five-type tranches cover 7,422,030 labelled multiplicity profiles. This does not certify any arbitrary six-or-more-type case, higher ranks, or Lean.

Replay with Node.js and Python 3:
- `node prefix.js | cmp - PREFIX.log`
- `node minmax.js | cmp - MINMAX.log`
- `node fold.js | cmp - <(cat FOLD-1.log FOLD-2.log)`
- `python3 audit.py | cmp - AUDIT.log`

The fold can also be split into two disjoint 130-row ranges by slicing only the final streamed target loop; leave the preprocessing and exact controls unchanged. Both approaches have exactly the same combined output order.
