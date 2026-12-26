# A finite-size refinement of pure-chain prefix decay

December 8, 2026. Scoped consequence of the published binomial factor in [Eriksson, AIRR v1, Lemma 2.1 and Theorem 3.1](https://airr.science/papers/ARR-2026-4FQQYZNT938TNSXG/versions/v1/). This note is not a proof of the manuscript's case taxonomy or the 1/3–2/3 conjecture.

In the pure-b setting of Theorem 3.1, let Q have minimal elements a,b,c. Every element that may occur before c on an extension with c before a, other than c itself, lies in the pure-b chain b=b_0<...<b_(m−1). Its prefixes I_k are down-sets disjoint from a and from the other initial heads of Q minus c. Write γ_k for the probability of the exact prefix I_k followed by c, z=γ_0, and R=γ_1/z. Put Q'=Q minus c and N=|Q'|. The manuscript's decomposition gives Pr_Q(c before a)=Σ_{k=0}^m γ_k.

## Retain the binomial factor

Conditioning a Q' extension on the pure-chain prefix I_k leaves a uniform extension of Q' minus I_k. For any initial head h of Q' different from b, {h} is a down-set disjoint from I_k. The full factor in Lemma 2.1, with a=k and b=1, gives
```
p_{Q' minus I_k}(h) >= N/(N−k) · p_{Q'}(h).
```
The other initial heads are still available and their original total mass is 1−R. Therefore the probability of continuing with b_k satisfies
```
γ_(k+1) / γ_k <= 1 − [N/(N−k)](1−R) = (NR−k)/(N−k),    0<=k<m.
```
The first step is equality at k=0. The ratios on the right are all strictly positive for actual pure prefixes, so m−1<NR, equivalently m≤ceil(NR). By multiplying the ratios,
```
γ_k <= z · product_{j=0}^{k-1} (NR−j)/(N−j).
```
This is a falling-factorial tail bound, not just a fixed geometric ratio. In Q equal to three disjoint chains, the inequalities at existing prefix steps are equalities (Q' chooses the next chain with probability proportional to its remaining length).

For a simpler closed form when m≥2, apply the strengthened ratio at k=1 and bound later ratios by R. Then sum the geometric majorant:
```
Σγ_k < z + γ_1 + γ_1[(NR−1)/(N−1)]/(1−R)
     = z/(1−R) − γ_1/(N−1).
```
Strictness here follows from the omitted positive infinite tail. In the case m=1 there is no longer tail: the exact sum is z+γ_1. The improvement is finite-size and shrinks as N grows; it does not remove the asymptotic S5 obstruction.

## Exact controls

Replay `node check.cjs > /tmp/width3-finite.log && diff -u check.log /tmp/width3-finite.log`.

The deterministic fixtures are 1,200 triples of chains with seeded forward cross-relations that keep the three initial heads minimal, plus disjoint-chain controls. A BigInt ideal-mask recurrence obtains suffix counts. A separate ideal-mask recurrence delays a until c is selected, checking all 1,200 prefix sums against a direct pair count. There were 2,411 exact finite-ratio inequalities, 1,744 equalities, 707 multi-term closed bounds, and 493 one-term identities, all passing. These are authored diagnostics, not a census or independent formal replay.

Dated December 8 comparison: the starting FKG inequality and its exact binomial factor are already in the cited working paper; the written consequence retains that factor in this particular recursion. No priority claim, Lean certificate, full AIRR correctness verdict, or claim on the full width-three conjecture.
