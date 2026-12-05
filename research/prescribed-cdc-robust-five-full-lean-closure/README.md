# Full compiled Lean closure replay for five marks

The prior zero-demand terminal checker takes a finite catalogue
as input. This separate check tests closure of that actual catalogue
under every thin–thin fork, a different part of the ordinary
five-mark computer-assisted proof. The same catalogue has 3,796
thin representatives and 48,011 rich-birth representatives.
Its 5,318,266 labeled rows are checked for consistent clipped
cut signatures, and all five leaf seeds are checked.

For one representative of the first input and all relative
transports of the other input, the verifier skips the provably
full large-size case, explicitly computes the fork, then requires
either a full profile, a pure two-marker translation period,
or a dictionary row with a dominating cut signature at every
coordinate. For each bound it tests every represented pair of
child cut costs. Completeness of the global reduction uses the
mathematical lemmas from the base proof and the prior terminal
test; this executable is not a formal proof that its packed bits
agree with all those semantic interfaces.

The independent compiled executable and the literal Lean theorem
both passed the full left index range [0,3796). Each took roughly
67 minutes here. The literal theorem is
`TripodClosurePure.literalClosureCertificate`. It uses
`native_decide` and discloses `Lean.ofReduceBool` and
`Lean.trustCompiler` (as well as standard Lean axioms). The audit
imports the built theorem and separately checks its exact statement
and axiom list. This is not a kernel-only computation or the
yet-unproved link between the packed checker and all abstract
five-mark states. The two independent C++ checks in the parent
proof are separate evidence.

From this directory run `./replay.sh`. To avoid regenerating the
catalogue when replaying more than once, pass the absolute path to
the previously generated `profiles.txt`. The expected SHA-256 is
checked before trusting it in the executable. To test only the
package build, use `BUILD_ONLY=1 ./replay.sh /absolute/profiles.txt`.
Use `MODE=native ./replay.sh` for the literal Lean proof and import
audit rather than another compiled executable replay.
No binaries or generated catalogue are committed here.
