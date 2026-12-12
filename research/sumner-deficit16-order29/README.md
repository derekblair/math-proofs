# Finite order 29 for the deficit-sixteen leaf-parent theorem

Every oriented tree on 29 vertices with a leaf whose parent has at least thirteen incident arcs opposite to the leaf edge embeds in every 55-vertex tournament. The [pinned n≥30 theorem](https://github.com/derekblair/math-proofs/blob/cb283731ee69f5641568ab69691755d4485a41cb/research/sumner-deficit16-all-zero-excess/README.md) then gives the full stated cutoff (n≥29), in hosts of size (2n−3). This is a restricted computer-assisted theorem, not the unrestricted Sumner conjecture, an end-to-end Lean proof, or a priority claim. No claim is made at order 28.

## Order-29 accounting

The former lower bound 4,888,405,760 is the exact census 5,536,584,033 minus a conservative upper bound on separately withheld raw words. The following disjoint scopes cover everything withheld:

| Scope | Previously withheld raw words certified |
|---|---:|
| [One-seat inward argument](INWARD/PROOF.md), using the internally sealed order-15 host-28 and order-14 host-26 bounds | 645,637,524 |
| [Pinned actual host-55 multi-branch certificate](https://github.com/derekblair/math-proofs/blob/cb283731ee69f5641568ab69691755d4485a41cb/research/sumner-deficit16-all-zero-excess/TEXT/multi29/DESCENT.md) | 2,019,975 |
| [Actual host-55 sole order-14 branch](TEXT/single29/PROOF.md) | 320,560 |
| [Actual host-55 positive low excess](TEXT/low29/PROOF.md) | 200,214 |

These join arithmetically to 5,536,584,033. That equality exhausts the earlier *upper bound on withheld raw words*; it does not assert that distinct raw words are automatically distinct unmarked reversal classes. The original canonical census and normalization govern that last count. All newly certified words lie in the indicated non-overlapping shape or incoming-excess scopes.

The high-inward reduction treats regular and nonregular hosts (including sinks) directly and does not infer a 27-seat universal theorem from a 28-seat one. The two new literal lanes use actual host 55, not inherited host 57 or host 59 witnesses. They record 1,459,459 and 419,915 model/tree checks respectively, with no open literal. No external order-16 tournament theorem was used.

## Replay
Run `sh replay.sh` for this supplement (or `sh replay.sh inward`, `sh replay.sh single29` or `sh replay.sh low29` individually). Source and exact archive hashes are checked before replay. The earlier pinned multi-branch packet is replayable separately from its own wrapper. The full single-branch and positive-low replays are computationally substantial and require temporary disk space. The precise verification scope of each is in its packet readme.
