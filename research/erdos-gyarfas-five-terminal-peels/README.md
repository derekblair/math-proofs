# At most one terminal peel in the exactly-five cut-side case

[Two-step exclusion](PROOF_TWO.md) and [earlier three-step proof](PROOF.md).
Consider an exactly-five, dyadic-free, half-size two-pole whose terminal
lengths shifted by two still avoid powers of two. This includes each
exactly-five side of a balanced cut vertex in a least Erdős–Gyárfás
counterexample. A peel deletes a terminal with one cubic and one
higher-degree internal neighbor, designating the cubic neighbor as
the new terminal. At most one peel can occur in any order. In a
balanced cut side at least one original terminal already has two
cubic internal neighbors, and both current terminals do after that
one possible step. The mixed trim/full four-offset lemma in the
earlier proof is separate and not needed for the two-peel result.

The exactly-two-peel chamber gives 5,575 arithmetic profiles, 419
span survivors, then 223 exact weighted cover inputs; all fail,
with 44,692 states. The older three-, four- and five-peel domains
are available as cross-kernel checks. This excludes a structural
case only. It does not exclude all exactly-five spectra or settle
Erdős–Gyárfás and is not verified end to end in Lean.

```sh
sha256sum -c SOURCE.sha256
bash replay2.sh  # includes the native weighted-path backend
bash replay.sh   # earlier scopes; the longest pure Python control can be slow
```
