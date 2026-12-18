# Oriented tree equivariant dissymmetry (reconstructed proof checkpoint)

The center construction gives an actual equivalence from plain-or-external-
dart marks to vertex-or-unordered-edge marks. At a two-vertex center, the
endpoint vertex marks correspond to the two opposite central darts, and
the unordered central edge corresponds to plain. The equivalence is
natural under underlying graph isomorphisms, passes to directed-isomorphism
classes, and commutes with reversal of only the actual arc relation.
The package proves the additive numerical identities on all classes and
on the four separate reversal-fixed subfamilies. It also packages the
previous actual rooted parity, fixed marked-edge conjugacy and half-order
injection, and unique center steps.

This source was reconstructed after an executor reset. The corresponding
seven original source modules all passed Lean before the reset. The
first four were also part of successful earlier cold runs. The combined
reconstructed sources have not been cold-replayed; the replacement
executor lacks Lean and its pinned Mathlib objects. PRE-RESET-AXIOMS.log
transcribes the successful tool outputs in replay order; it is not a new
run log. SOURCE.sha256 identifies the restored source bytes, not an
unrecorded lost pre-reset digest.

With the pinned Lean 4.27 and Mathlib search path, run
`./replay.sh /path/to/math-proofs`. The checkout must contain immutable
commit 9eb3c11294583b8e213e8186358bd165584cec68, from which the script
extracts only the required baseline sources under
research/sumner-streaming-roster-lean/. BASELINE.sha256 is a rebased copy
of the relevant exact path digests fetched from that commit. The replay
does not access the network. It verifies hashes and compares rebuilt
output with the pre-reset audit.

The final order-14 ceiling is still open in Lean. It requires the
rooted multiset count theorem, ordinary edge / external dart rooted
product identification, and the finite reversal orbit-count step.
