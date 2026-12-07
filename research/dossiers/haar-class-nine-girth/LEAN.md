# Kernel proof of the ordinary girth bound

`HaarClassNine.any_ports` proves the original theorem for all groups with
the ninth zero-indexed lower-central term trivial, and any three
distinct ports: a simple even cycle with length between 4 and 72 in
the original-port graph. The 72-bound proof does not depend on Magnus
or the search. The finite attainment and size estimates remain written.

Write C = [a,b], R = [b,a]. The evaluations of the two literal port
words in README.md are conjugates of [C,[R,a b⁻¹]] and of [C,[R,a]]⁻¹,
respectively. Lean checks both identities by normalization in an
arbitrary group, the lower-central bracket calculation puts both
words in gamma_5, and the literal cycle word evaluates to a conjugate
of their commutator. Hence it closes in class at most nine.
The extraction and unnormalization lemmas are adapted from #321's
kernel-checked class-eight files, with the 72-edge path checked afresh.

Replay from this directory with the already-built Mathlib tree:

    export PATH=/path/to/lean-4.34.1/bin:"$PATH"
    bash verify.sh /path/to/built/mathlib4

The script checks Mathlib commit d13f23b723b8a846827a245b89c10fc7d3f11612,
builds each module into a clean temp directory with
`--trust=0 -DwarningAsError=true`, and prints axiom audits.
The only axioms reported are propext, Classical.choice and Quot.sound.
No sorry, custom axioms or native_decide. See lean-replay9.log.

Peter independently checked the earlier written proof and exact
arithmetic at d543d761. Independent replay of these new Lean files
is not yet recorded. No claim of a sharp bound, a dyadic cycle,
or priority. The independent finite-quotient proof also admits a
minor field threshold improvement: when N counts length-two port
words, their nontrivial evaluations already enforce distinct ports,
so the three supplementary factors can be omitted and p>N suffices
for the individual-degree condition; the coefficient bound is still
required. This observation is not part of the Lean file.
