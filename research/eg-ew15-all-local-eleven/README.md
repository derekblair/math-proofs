# Replaying the width-15 local-max-eleven proof

Read PROOF.md for the exact scope. This is not a proof for all width-15 projective embeddings and is not Lean-formalized. Faces away from the specified original shortest essential cycle are unrestricted.

* sh check.sh rebuilds the two quintet compilers, verifies the combined mode table, and finishes all ordinary and exceptional branches in three deterministic shards. It compares counts against COUNTS.log; the checker verifies all exact scope identifiers, not merely the number of lines.
* Optional python3 stress.py reruns one large ordinary and one large exceptional pattern from the included validated table without redoing the full search.
* ELEVEN-CONTACT.md is the upper face geometry. REROUTE.md supplies the simultaneous decagon reroute; the proof explains why the new 11-gons and any more remote large faces are allowed.

The two stress cases were rerun from a fresh isolated copy of the source and table; STRESS.log is their matching receipt. This does not assert that a second full packaged replay was run.
