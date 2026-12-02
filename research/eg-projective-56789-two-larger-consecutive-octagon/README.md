# Projective 5–9: consecutive larger contacts with an octagon

Let a polyhedrally embedded cubic projective-plane core have face sizes 5–9. Replace any subset of vertices by triangles. A simple cycle of length 8, 16, or 32 is guaranteed if **each** nonagon meets one of these conditions:

1. It has at most one neighboring face of size 7 or larger, of any size.
2. It has exactly two such neighbors, and at least one is a heptagon.
3. It has exactly two such neighbors at consecutive positions around its boundary, and at least one is an octagon.

The third case includes both consecutive octagon/octagon and octagon/nonagon contacts. The options can be mixed across nonagons. No marking or width restriction is needed.

## Why the third case permits either kind of other neighbor

The [finite local proof](CHECKPOINT.md) eliminates **every** octagon contact with a homogeneous-low nonagon, allowing either kind of second large neighbor covered above (including the octagon/nonagon extension). In option 3 the seven small neighbors form one consecutive run, all the same color by the low/high pair exclusions. This nonagon cannot be low because it sees an octagon, so it is proxy-high. On any nonagon–nonagon edge the two actual third faces are distinct and at least one is small: either endpoint uses the other nonagon as one of its at most two larger neighbors. That common small flank forces equal colors at the endpoints. Any two-large nonagon with a heptagon is handled by the [earlier theorem](https://github.com/derekblair/math-proofs/tree/e31204b65ea55fb313b6f8c19a02aef0df430c6e/research/eg-projective-56789-two-larger-heptagon/). Thus the same proxy-high octagon argument and isolated-nonagon conclusion apply: the new allowed nonagons add no low octagon flanks and no low–high complement edge.

The exact checks separately constrain every input with at most two larger neighbors per nonagon, including 56 mixed octagon-contact and 32 mixed nonagon-contact necessary rows. They do not prove the unrestricted at-most-two case. With the manifest verified, run `bash check.sh` and compare to REPLAY.log. The written geometric argument is not Lean-certified; no priority claim is made.
