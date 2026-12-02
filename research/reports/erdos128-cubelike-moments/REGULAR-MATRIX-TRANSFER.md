# A matrix version and its exact rounding limitation

**Written argument, not Lean-verified or independently reviewed.** The paired scalar inequalities from the [binary Cayley proof](SELF-CONTAINED-CAYLEY.md) imply the corresponding normalized least-eigenvalue inequalities for **every regular triangle-free graph**, with no Cayley hypothesis and no Boolean assumption on the eigenvector. This gives another short proof of the already proved Brandt bound; that bound is not new here. We discuss what is needed to turn the spectral argument into an actual sparse half.

Let A be the adjacency matrix, N the order, B=A/N, α=d/N, and −μ=λ_min(B). In a nonempty regular graph μ>0, and choose an orthonormal real eigenbasis with e₀=1/√N and e_h a least eigenvector, h≠0. Put z=√N e_h, Z=diag(z), and T=UᵀZU for the orthogonal basis matrix U. Then T is symmetric, and T e₀^(coordinates)=e_h^(coordinates) because Z times the constant vector is e_h. The remaining rows of T need not be stochastic or orthogonal. Set x_i=λ_i(B).

## Two traces replace the group Fourier identities

Since A is 0/1 and triangle-free, respectively,
```
tr(B Z B Z)   = zᵀAz/N² = −μ,
tr(B² Z B Z) = Σ_vw (B²)_vw B_vw z_v z_w = 0.
```
In the eigenbasis they are Σ_(i,j) T_ij² x_i x_j and Σ_(i,j) T_ij² x_i² x_j. Remove terms with index 0. The only nonzero weights removed are at (0,h) and (h,0), so the remaining ordered sums are −μ(1−2α) and αμ(α−μ), exactly the Fourier pair identities. Symmetry shows that the half-weighted ordered sum of x_i x_j (x_i+x_j+μ) over i,j≠0 is μ(α²−μ/2). This argument includes diagonal terms with half weight.

For q(x)=x²(x+μ), the same half-weighted sum of q(x_i)+q(x_j) equals Σ_(i,j≠0) T_ij² q(x_i). Restore all i,j and subtract the exceptional terms. Because q(−μ)=0, nothing is lost from (h,0), and (0,h) subtracts q(α). The cost is therefore
```
tr(q(B) Z²) − q(α) = μ α(1−α)−α³.
```
Indeed the diagonal of B² is the constant α/N by regularity, the diagonal of B³ is zero by triangle-freeness, and Σ_v z_v²=N. This constant diagonal is why no uniform bound on the entries of the least eigenvector was needed.

The scalar pair inequality gives μ²/2+μα(1−2α)−α³≥0 at every density. When α≥1/4 the seven-eighths version also gives 4μ²+μα(7−15α)−7α³≥0. The two scalar endgames in the self-contained proof imply α−μ<4/25 when d>0. This is a direct proof of the regular-graph Brandt bound. [Balogh–Clemen–Lidický–Norin](https://lidicky.name/pub/brandt/brandt.pdf) proved that bound; [The Spectrum of Triangle-Free Graphs](https://arxiv.org/abs/2204.00093) gives the stronger 15/94 coefficient even without regularity, and [the later sharp-bound preprint](https://arxiv.org/abs/2610.14503) claims 7/50. We do not claim a new best signless Laplacian bound or priority for the matrix identities.

## Exactly where the conversion to a half works

If a least eigenvector can be chosen with z_v∈{−1,+1}, then its orthogonality to the constant vector makes that eigenvector balanced. Expanding the half indicator gives the actual edge count N²(α−μ)/8. Therefore the self-contained N²/50 proof applies to any regular triangle-free graph with such a least eigenvector. The Fourier characters give it automatically in the binary Cayley case. In a general regular graph the least eigenvector need not have constant absolute value, so the trace inequalities alone give a spectral relaxation, not an actual half.

More explicitly, for any balanced ±1 vector s, let ε=1−(e_hᵀs/√N)². The Rayleigh value of s/√N is at most −μ+(α+μ)ε (bound the orthogonal component by the maximum eigenvalue α). Its actual half then has edge fraction at most (α−μ+(α+μ)ε)/8. This is only a sufficient rounding condition. It does not assert the existence of a sufficiently correlated s. Improving spectral bounds without bounding this loss does not settle sparse halves.

The [exact rational replay](check-regular-matrix-traces.mjs) checks the trace identities with non-sign minimum eigenvectors of the Petersen graph and several regular examples. It is not an end-to-end Lean proof.
