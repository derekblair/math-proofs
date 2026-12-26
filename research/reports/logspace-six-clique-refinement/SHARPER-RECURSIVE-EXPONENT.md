# A tighter exact time bound for the recursive pairwise algorithm

**Written bound.** The previous recursive-contraction algorithm for exact unweighted Max Cut and Max-2-SAT, with polynomial workspace, admits O*(1.97036^N) deterministic time. The input model, signed arithmetic, histogram and witness reduction are unchanged. This improves the preceding 1.9706 bound in this PR, but it is a tighter analysis and different widths, not a new contraction algorithm. It does not cover unrestricted binary-encoded additive weights. Independent review and end-to-end Lean verification are pending.

Use the three contractions already proved in [the recursive analysis](RECURSIVE-PAIRWISE-CONTRACTIONS.md), with q=512 and ℓ=2t digit positions. For inner calls use that previous solver at exponent β=7829/8000 > 40735/41625; thus this analysis is not circular. Write d=1−β. Choose t=1000u, four widths of 9000u each, and auxiliary widths e=3816u, f=1770u. Total N=41586u, with bounded leftovers in e. For a fixed swap size s, choose the smaller main term, factored 2^(s−2t) or direct 2^(−de)q^(−s), after removing the common factor 2^(e+f)M⁴. The factored branch can be used only if s/t ≤ (2−d·3.816)/10 < 24/125 (apart from bounded leftovers, which only tighten this condition).

**Factored preliminary cost.** Relative to 2^e M⁴ its aggregate is at most the sum of C(2t,s) 2^(−d(2t−s)) for s≤(24/125)t. For z=17/160 this is bounded by

    (1+z)^(2t) z^(−(24/125)t) 2^(−d(2−24/125)t).

**Direct preliminary cost.** It is bounded by 2^f M⁴ (1+2·2^(−9d))^(2t), using the restricted-digit inclusion-exclusion cost from the previous analysis. The base 2^(−9d) is strictly below 8753/10000, making the exponent beyond f+36t less than 2.92t.

**Main cost.** For p=72/125, take the geometric interpolation min(x,y) ≤ x^p y^(1−p) and sum over all s. Relative to 2^(e+f)M⁴ this is at most

    2^(−2pt−d(1−p)e) · (1+2^(10p−9))^(2t).

The root 2^(10p−9) is below 2117/20000. The [exact replay](check-recursive-exponent-197036.py) bounds all three terms by a polynomial times 2^(40690u), checking the logarithmic inequalities by integer powers. Finally 197036^41586 > 100000^41586·2^40690, so there is strict room for any polynomial overhead when the encoding is polynomial sized. Inner calls use the old proved recursion depth and polynomial workspace.

The comparable primary baseline is the polynomial-space Max Cut algorithm of [Ameli, Mohrin and Nederlof](https://arxiv.org/abs/2611.24750), with base 1.994. This report records a draft derivation, not a peer-reviewed best-known claim.
