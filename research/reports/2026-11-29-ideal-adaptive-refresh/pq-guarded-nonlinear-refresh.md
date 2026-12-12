# Guarding the seed is enough for the ideal spectral certificate

A classical Gold graph gives a 512-bit ideal refresh pad from 281 independent
hidden fair bits with exact nontrivial Walsh bias 2^(-140). Arbitrary disclosure
of the **declared outer mode** does not worsen the certificate. A support bound
requires at least 280 hidden bits in the same full-mode-disclosure model, so
there is a one-bit gap. The Gold graph and its spectrum are classical; the
comparison here concerns the specified refresh interface and bit budget.

## Exact spectrum

Let E be GF(2^m), m odd, with fresh X uniform in E. In an F2 basis take all m
coordinates of X and any d−m linearly independent coordinates of X³, for
m < d ≤ 2m. Let μ be the induced law on F2^d. An output character corresponds
to a pair (a,b) in the trace pairing, with a arbitrary and b in a fixed
(d−m)-dimensional subspace. If b=0 and a≠0 its mean is zero. For b≠0 define

    w(a,b) = E_x (-1)^Tr(ax + bx³).

On squaring and writing the second independent draw as x+h, its square is

    E_h (-1)^Tr(ah + bh³) E_x (-1)^Tr(b h x² + b h² x).

The inner expectation is one exactly when (bh)^(2^(m−1)) + b h² = 0, by the
trace identity and nondegenerate pairing; otherwise it is zero. Squaring the
field equation yields b h + b²h⁴ = 0. Since gcd(3,2^m−1)=1 for odd m, its two
solutions are 0 and the unique h_b≠0 satisfying h_b³=b^(-1). Consequently

    w(a,b)² = 2^(-m) [1 + (-1)^Tr(a h_b + b h_b³)].

As a varies, both signs occur, proving the exact maximum 2^(-(m−1)/2). The
projected law is not uniform on any proper affine coset, since such a law
has unit bias on a nontrivial character.

## What the public mode may reveal

Each declared mode j uses a public invertible affine map ρ_j on F2^d.
Having fixed the mode using only allowed information before the fresh draw,
sample R = ρ_j(μ) using X independent of the mode and prior state. An
invertible affine map permutes nontrivial characters, up to unit signs.
Conditioning on any label of J, including J itself, only changes weights in
a mixture of laws with the same coefficient bound. The bound is exact for
full mode disclosure. A fixed mode requires only the 281 hidden bits; a
separately randomized outer mode may cost additional bits.

The readout is **not** a function of X or internal seed computations. For
example, revealing one raw coordinate of X conditions a retained output
parity, immediately giving unit conditional bias. More generally if the
readout can use all sampler randomness it can simply reveal a retained output
parity, even for a uniform mask. This is not a physical side-channel result,
an implementation recommendation, or a new KEM.

The same online classical bound from the preceding report applies to the
mode-conditioned secret-independent transitions, with the mode fixed before
the fresh draw. The earlier narrower CQ bound applies only under its original
exogenous-mode and exact resource-simulation assumptions. In particular, it
does not cover modes selected by observations of the quantum share system.

## Matched sizing and lower bound

Use m=281 and d=512, keeping 281 raw and 231 cube coordinates. Write
K=100·15·8759·2^256 for the existing ideal horizon sizing. The upper certificate
uses Kλ²<1, where λ=2^(-140); exact integer arithmetic gives K<2^280.
In contrast, if a per-mode law on F2^d uses ≤b hidden bits then its support has
size ≤2^b, and Parseval plus Cauchy–Schwarz give

    1 + (2^d−1) λ² ≥ 2^d Σ_x μ(x)² ≥ 2^(d−b).

At d=512 and b≤279, K(2^233−1) ≥ 2^512−1, so this sufficient certificate cannot
be met. Since full mode disclosure makes the bound apply separately to every
conditional law, the same lower bound applies when averaging squared biases
over disclosed modes. It is not a lower bound on other certificates or on an
interface that reveals only one bit of a large mode space. The 280-bit case
is unresolved here.

The included replay checks 279,616 small-field Walsh coefficients, all 16
binary readouts of four toy modes, a retained seed-parity scope control, and
the exact finite-field polynomial and sizing arithmetic. Lean checks the
mixture inequality, characteristic-two polar identity, and sizing/coprimality
arithmetic; the general spectral proof above is not formalized. No actual
cipher, service, device, or deployed protocol was tested.

Prior work: [Beierle and Carlet on Gold functions](https://arxiv.org/abs/2201.10510)
and [Gold’s three-valued correlation paper](https://doi.org/10.1109/TIT.1968.1054106).
[NIST FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) specifies ML-KEM; this
note does not propose replacing or modifying that standard.
