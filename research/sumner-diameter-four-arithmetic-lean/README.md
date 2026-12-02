# Radius-two fully crossed arithmetic in Lean

Pure Mathlib arithmetic certificates for the published-draft proof
at ba439fb7814a0945775f2fd85815396f40f751d5, in
research/sumner-radius-two/PROOF.md. No graph packing is assumed or
reimplemented. The 15 exported declarations cover:

1. Bad-center degree thresholds cannot overlap. Opposite upper
   class sizes imply the exact lower class sizes; actual complementary
   scores imply the two degree floors. Peripheral caps imply the
   unconditional opposite floors used in the queue argument.
2. Moderate class sizes 2b+1/2a+1, both n−1 score floors, and the
   cross-class quota disjunction.
3. Exact maximizing-job slack from the literal prefix and suffix,
   and the implications of a nonempty sorted maximizing prefix.
   No existence of a maximizing index is smuggled into a lemma.
4. Both nonlinear extreme mass inequalities, the high-class size
   threshold, the large-floor bad-set count, and the small-floor
   intersection threshold from the cardinality pigeonhole inequality.
5. Cleanup pool bounds for both the extreme and one-queue branches.

The lemmas use q=a+b, n−1=X+Y+q, M=2(n−1), and additive forms of
the degree bounds, to avoid silently truncating a Nat subtraction.
These are a future construction's obligations, not an assertion
that its graph selections or final injection are formalized.

## Required verification

From the repository root:

    sha256sum -c research/sumner-diameter-four-arithmetic-lean/SOURCE.sha256
    cd lean
    set -o pipefail
    lake build Mathproofs.Combinatorics.TournamentDiameterFourArithmetic 2>&1 | tee radius-two-arithmetic-verification.log

Require exit zero and all 15 built-in axiom audits free of `sorryAx`.
Does not verify the degree-based choices or the embedding itself.
