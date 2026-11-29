# Exact composition of a single noisy quantum parity readout

This is an ideal additive sharing model, not a cryptosystem, security
claim for a deployed protocol, or proposed attack. For a uniformly
random persistent secret S in F₂^d, consider T independent fresh
refresh epochs. In each epoch independent uniform A and R are
sampled, Y=S+A+R is public, and the pad emits a register in state
ρ_(L(R)) for one fixed nonzero linear bit L. Conditional on the pads,
the emitted registers are product states. The observer can retain
quantum memory, steer one classical Boolean query to the old share A
per epoch using any accessible outcomes, and finally guess S.

Write Δ(ρ,τ)=‖ρ−τ‖₁/2. With b=L(S), put

    σ_b = 1/2 ∑_{u=0,1} |u⟩⟨u| ⊗ ρ_(u xor b).

The exact probability of guessing the whole secret, divided by its
blind probability 2^(−d), is

    1 + Δ(σ_0^⊗T, σ_1^⊗T).

In particular, the one-epoch gain is 1+Δ(ρ_0,ρ_1). The same
expression also holds if each whole A rather than one Boolean
answer is supplied in this restricted model.

## Reduction and attainability

Grant Z=L(A) as a classical output in place of the old Boolean query.
For fixed S,Y,Z, the independent uniform pad is uniformly distributed
in a parity coset determined by Z and L(S+Y). Hence A is uniformly
distributed on the affine hyperplane L(A)=Z, and, conditional on the
displayed Y,Z and secret, its remaining coordinates are independent of
the quantum register. This conditional distribution of A does not
depend on S. The epochs factor given S and all displayed values.
Thus a simulator with Y,Z and the supplied quantum registers samples
the other old coordinates with fresh coins and answers any instrument-
selected Boolean query, keeping exactly the actual joint law. This argument
simulates the whole old share too. Conversely the allowed single old
query can directly obtain Z.

The public Y is independently uniform. The bit u=Z xor L(Y) is
uniform and equals L(S) xor L(R). Thus given b, the relevant
one-epoch classical-quantum state is exactly σ_b. The other d−1
secret coordinates remain uniform and independent of the transcript
and quantum states even under a joint measurement. The optimal exact
parity decision is binary discrimination between σ_0^⊗T and σ_1^⊗T
with equal priors. By [Helstrom's binary decision theorem](https://emu.tind.io/record/345784?ln=en)
its success is (1+Δ)/2. Multiplying by 2^(1−d) gives the claimed
whole-secret success. This also explains why post-selection or a
joint instrument cannot beat the formula: the full granted state
already supports every allowed query simulation and optimal measurement.

## Same one-epoch distance, different accumulation

For pure states ρ_j=|ψ_j⟩⟨ψ_j| let
c=|⟨ψ_0|ψ_1⟩| and δ=√(1−c²). Conditional on the entire classical
u-string, the two hypotheses have pure product overlap c^T, regardless
of that string. The exact excess gain is √(1−c^(2T)), or
√(1−(1−δ²)^T), of order √T·δ when Tδ² is small.

For commuting erasure states with a common erasure symbol of
probability 1−δ and otherwise a permitted exact parity tag, the
excess gain is 1−(1−δ)^T: any nonerased observation settles the parity;
the all-erased branch gives no information. This is of order Tδ when
Tδ is small. Already at T=2 the difference of the squared excesses
is exactly 2δ²(1−δ)². Consequently a one-epoch trace-distance bound
does not justify square-root accumulation for arbitrary noisy readouts.
The standard finite-copy state-testing setting is discussed by
[Audenaert et al.](https://arxiv.org/abs/1204.0711); the modeling
reduction above states which binary state-testing problem represents
this particular refresh interface.

The argument does not allow a chained old share, a quantum register
depending on further pad coordinates, or hidden cross-epoch
register correlations. The exact replay checks parity-coset sizes,
rational tensor overlaps, and finite erasure cases. Lean verifies the
erasure recurrence and the exact scalar two-epoch comparison; it does
not formalize quantum states or Helstrom's theorem. Indexed primary
sources were examined; direct Google was unavailable and no priority
claim is made.
