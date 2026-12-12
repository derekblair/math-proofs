# A ten-state NFA whose minimum has a logarithmic stretched-exponential factor

There is a single-initial-state binary ε-free NFA without parallel transitions that accepts every length n≥2 and whose least positive accepting-run count F(n) obeys

    (log₂ F(n))² = (n/2)(log₂ n + log₂ log₂ n − 1 + o(1)).

In particular log₂ F(n) is asymptotic to sqrt(n log₂ n/2). Thus none of the pure-power asymptotics c n^α for the log of the minimum can describe this example. It concerns the minimum over accepted words, rather than the usual maximum ambiguity of the machine. This is a direct extension of the repertoire in [draft #206](https://github.com/derekblair/math-proofs/pull/206). For context see [Colcombet–Daviaud–Zuleger](https://www.irif.fr/~colcombe/Publications/MFCS14-colcombet-daviaud-zuleger.pdf) and [CONCUR 2026 ambiguity survey](https://drops.dagstuhl.de/storage/00lipics/lipics-vol391-concur2026/html/LIPIcs.CONCUR.2026.3/LIPIcs.CONCUR.2026.3.html). No priority claim.

## The exact run function

The accepted language is (0⁺1)⁺. For zero-block lengths ℓ₁,…,ℓ_m, each positive, the run count is

    P + Q = ∏ᵢ(ℓᵢ+1) + Σᵢ 2^ℓᵢ.

The first branch chooses no distinguished zero or one distinguished zero in each block. The second chooses exactly one block and branches two ways at each of its zeros. All other parsing in the second branch is deterministic. A one-block word shows every n≥2 is supported. Here is the literal transition list. A blank dash means no transition. S is initial, and P and R are final.

| State | 0 | 1 |
|---|---|---|
| S | P0, P1, Qpre, Qscore0, Qscore1 | – |
| P | P0, P1 | – |
| P0 | P0, P1 | P |
| P1 | P1 | P |
| Q | Qpre, Qscore0, Qscore1 | – |
| Qpre | Qpre | Q |
| Qscore0 | Qscore0, Qscore1 | R |
| Qscore1 | Qscore0, Qscore1 | R |
| R | Rpost | – |
| Rpost | Rpost | R |

## Lower and upper bounds to logarithmic additive accuracy

For sufficiently large n let t be the unique solution greater than 2 of t²=n log₂ t. The function t²/log₂ t is strictly increasing for t≥2. In a word of length n put L=max ℓᵢ. The Q branch gives log₂(P+Q)≥L. If L≥3, the ratio log₂ x/x for real x≥3 decreases, and its value at x=2 equals its value at x=4. Thus for all integers 2≤x≤L+1, it is at least log₂(L+1)/(L+1). Applying this to x=ℓᵢ+1 shows

    log₂ P ≥ n log₂(L+1)/(L+1).

If L+1≥t the Q bound gives t−1. If L+1<t then decreasingness and the displayed lower bound give t. For L≤2, the product gives n/2 because both possible ratios are at least 1/2. This is at least t for all sufficiently large n.

For the reverse bound choose L=ceil(t) and m=ceil(n/(L+1)). Divide n into m block lengths differing by at most one, counting each delimiter as part of its block. Every block length is at most L+1 and at least two for large n, since t→∞ and t=o(n). Then log₂ Q≤L+log₂ m. Also log₂ P≤m log₂(L+1)≤t+O(log n), by decreasingness of the ratio and the equation for t. Therefore log₂(P+Q)≤t+O(log n). Together log₂ F(n)=t+O(log n).

Finally log₂ t=(1/2)log₂ n+O(log log n), so log₂ log₂ t=log₂ log₂ n−1+o(1). Substitute back into t²=n log₂ t. Squaring the O(log n) error costs O(t log n+log² n)=o(n), which gives the stated expansion.

## Closure under a block transformation

More generally, suppose a fixed binary ε-free NFA has a positive minimum G(ℓ) at all large lengths and log₂ G(ℓ) ∼ c ℓ^α(log₂ ℓ)^β, with c,α>0. Use a fresh delimiter, valid inner words as blocks, and an unambiguous deterministic copy of the inner language for each unscored block. Keep the product branch ∏(ℓᵢ+1). For the sum branch, score exactly one chosen block by the original NFA, consuming the other blocks by the deterministic copy. For the product branch, run the deterministic language checker and the marked-position choice in parallel, so invalid block words have no product runs. The sum branch uses a separate control phase before, inside, and after its unique scored block; the marker ends each block and the other blocks are consumed by the checker. Both can use finite ε-acyclic fragments with a mandatory delimiter on each repeated block, then the same ε-elimination and target copying as in the earlier constructions. No empty block is needed.

For the lower envelope, let L be the largest block length and let t be the large solution of the balancing equation below. If L+1<t and L≥3, the product has log at least n log₂ t/t; bounded L gives a linear product log. If L+1≥t, the largest block has log-count at least (1−o(1))c t^α(log₂ t)^β: use the eventual increase of x^α(log₂ x)^β and the uniform asymptotic lower bound on G at all sufficiently large accepted lengths. This also covers L=t−O(1). For the upper envelope set L=ceil(t) and use lengths differing by at most one from n/m for m=ceil(n/(L+1)). They are asymptotic to L and all accepted, so take an inner word attaining the minimum at each block length. The log of the sum is at most the largest inner log plus log₂ m, and the latter is negligible compared with c t^α(log₂ t)^β. The product is bounded by (L+1)^m; its logarithm is at most n log₂(L+1)/(L+1)+log₂(L+1), which has the same upper envelope. The solution of the balancing equation c t^α(log₂ t)^β = n log₂ t/t tends to infinity and is o(n). Its log-growth asymptotic is

    c^(1/(1+α)) (1+α)^(-(α+β)/(1+α))
        n^(α/(1+α)) (log₂ n)^((α+β)/(1+α))

over the delimiter alphabet. Encode three symbols with binary codewords of length two and add one deterministic suffix bit when needed, in the separate tail construction from the [coefficient companion](LEADING-COEFFICIENTS.md). This gives every large binary length and multiplies the leading coefficient by 2^(-α/(1+α)). Iteration from α=1 and β=0 produces exponent pair (1/r,(r−1)/r) for every fixed r≥2, hence Θ((n(log n)^(r−1))^(1/r)) in the log minimum. This family includes genuine logarithmic corrections to each reciprocal stretched exponent. The transition table above is the smaller direct construction for r=2 and gives its sharper expansion.

The [independent replay](log-correction-replay.py) checks exact backward run counts on all 131,070 nonempty binary words through length 16 and computes the exact minima through 160 by a Pareto-frontier composition dynamic program. A separate replay checked 3,985 explicit exact-length upper witnesses up to 4,000; its additional 27,895 envelope probes were floating-point controls. The asymptotic result is written mathematics, not an end-to-end Lean proof.
