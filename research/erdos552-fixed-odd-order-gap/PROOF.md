# An additive improvement at fixed odd-order offsets

Fix r≥1. For sufficiently large odd integers q, write n=q²+q+1−r and M=q(q+1)²/2. Then
```
ex(n,C4) ≤ M − ((2r−1)q+r−1)/2 − Ω_r(q^(1/8)).
```
In particular, at r=1 the loss below M is at least q/2 plus a positive constant times q^(1/8). This does not match the standard odd-prime-power polarity lower bound M−rq or close its linear gap. The proof does not use even-q matching parity or the even-q tight-partner lemma.

## Signed charge and recognition

Let z_v=q+1−d(v), Δ=Σz_v. Write W,L,R for vertices with z zero, positive, negative; h=|W|, p=|R|, P=Σ_R(−z_v), Q=Δ+P, and σ=Q−|L|. Write a_v=Σ_(w∼v) z_w and r_v=d_L(v). The off-diagonal zero-codegree graph D has row degree d_D(v)=qz_v+a_v−r, since distinct pairs have at most one common neighbor.

Suppose Δ≤rq+C, with C≥0 and C≤c_r q^(1/8) for a small constant chosen below. The [unrestricted fixed-offset estimates](../erdos552-unrestricted-fixed-offset-extremal/PROOF.md) with u=r−1 and k=q+1 even give their first Frobenius bound Q=O_r(q), since Δ≤2r(q+1) here. Those estimates also yield Δ≥rq−O_r(1), though the proof below uses only the upper side of this window. For v∈W we have a_v≥r simply from d_D(v)≥0, and for v∈R we have a_v=d_D(v)+q(−z_v)+r.

Let η=Σ_W(a_v−r), ρ=Σ_R d_D(v), and
```
V = Σ_L z_v(z_v−1) + Σ_L z_v r_v + Σ_R (−z_v)d_(W∪R)(v).
```
These quantities are nonnegative. Summing a_v over W∪R by source columns gives qQ−V, whereas the local row sum there is r(h+p)+qP+η+ρ. Thus
```
V+η+ρ = qΔ − r(h+p).
```
As h+p=n−Δ−P+σ, this gives V≤O_r((C+1)q)+rP. Every surplus H=−z_v is O_r(1), because qH+r≤a_v≤Q. Surplus vertices of degree at least q/2 into W∪R contribute at most 2V/q to P. Every other surplus vertex has at least q/2 neighbors in L, and its unordered pairs of L neighbors are disjoint from the pairs of any other such vertex. As |L|≤Q=O_r(q), there are O_r(1) such vertices and their total surplus is O_r(1). Absorbing 2rP/q gives P=O_r(C+1). Consequently
```
h = n−Δ−P+σ−p ≥ q²−(r−1)q−O_r(C+1).
```

Apply [Sun B.3](https://hexagonmath.org/pdf/2611.00176v1) directly with s=r and t=O_r(C+1) chosen to meet its full-degree threshold. B.3 has no parity or maximum-degree hypothesis. The [uniform A.2/B.2 threshold check](../erdos552-uniform-growing-deletion-stability/PROOF.md) uses q≥C_* (s+t+1)^8, independent of parity. Choosing c_r small enough and q large enough satisfies this condition. Thus G is contained in a polarity graph of order q with r points removed. Its ambient graph has n+r=q²+q+1 vertices and is C4-free, so [Füredi’s full-order bound](https://doi.org/10.1006/jctb.1996.0052) gives at most M edges for all q in this large regime. Every ambient polarity vertex has degree at least q. The remaining graph then has at most M−rq+binom(r,2) edges. Substitution into Δ=(q+1)n−2e(G) gives Δ≥(r+1)q−O_r(1), contrary to Δ≤rq+c_r q^(1/8). Therefore no graph in the optimistic window exists, proving the stated bound.

[Ma–Yang](https://arxiv.org/abs/2107.11601) give bounds in a different regime with the missing order sufficiently large relative to approximation parameters. This argument fixes r first, permits all odd q in its asymptotic range, and does not claim a world-best bound across all regimes. Replay checks local path counts and the signed budget on literal odd-order restrictions and surplus examples, not existence of a near-boundary graph or an end-to-end Lean proof.
