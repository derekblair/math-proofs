# Projective 5–9 with only pentagons and hexagons bordering nonagons

[Written proof and replay recipe](CHECKPOINT.md). If each nonagon borders only pentagons or hexagons, every arbitrary partial triangle truncation of the specified cubic projective core contains an 8-, 16-, or 32-cycle. This permits arbitrarily many nonagons and all other face adjacencies. Without the extra neighbor condition, this packet independently excludes eight and nine marks on any nonagon. Neither statement resolves the whole projective 5–9 problem.

This builds on the [complete projective 5–8 result](https://github.com/derekblair/math-proofs/tree/2e147bd5bddb15cbc71bbf6a897a529553c28d32/research/eg-projective-all-partial-truncations-5678/) and its pinned earlier stages. Run `bash check.sh | diff -u REPLAY.log -` in a shell with pipefail established. The geometry and transferred arguments are written, not Lean-certified. No priority claim.
