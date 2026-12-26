# Explicit prescribed-Sylow constant: correction and proof

An earlier version of the working proof misread the thin-space thousands
separator in the constant printed by Blackburn–Neumann–Venkataraman (BNV)
as a decimal point. Their printed Theorem 15.5 uses **278,833**, not
278.833. The calculations in these drafts use the constant 279. That
constant is valid, but it follows from the sharper elementary estimate
given here, not merely by rounding the printed theorem.

Use [BNV Chapter 14, Theorem 14.1 and (14.1), pp. 129–130](https://doi.org/10.1017/CBO9780511542756.015)
and [Chapter 15, Lemma 15.3(ii), Corollary 15.4 and Theorem 15.5, pp. 134–138](https://doi.org/10.1017/CBO9780511542756.016).

## Re-estimate the displayed bound before rounding

Set P(x)=4x^4+4x^3+x^2+3x. In their proof of Theorem 14.1, for each
ordered partition d=d_1+…+d_k of positive parts, the logarithm in base 2
of its summand is bounded above by Σ_i P(log₂ d_i), before their final
coarse estimate of equation (14.1). The number of ordered partitions is
2^(d−1). For any integer x≥1, take n=floor(log₂ x), so
2^n≤x<2^(n+1). The polynomial P is increasing on nonnegative inputs.
The six values P(1),…,P(6) are 12,106,450,1308,3040,6102, each
strictly below 192·2^n at the corresponding n=0,…,5. For every t≥0,
the exact identity
```
2P(t+6)−P(t+7)=4t^4+84t^3+613t²+1713t+1158
```
is strictly positive. By induction P(n+1)<192·2^n for every n≥0.
Thus P(log₂ x)<192x. Each ordered partition contributes less than
2^(192d), and the complete sum is at most 2^(193d). This replaces
the constant 278833 in the proof of Theorem 14.1 by the valid 193.
Dimension zero has one trivial subgroup class and is harmless.

## Propagate through the prescribed-Sylow count

For |G|=n=∏p^e, let μ=max e and Ω(n)=Σe. In the prescribed-Sylow
argument the Fitting Sylow component at p has generator rank d_p≤e.
The number of choices for its automorphism group's maximal soluble
overgroup is at most p^(d_p²)·2^(193d_p), by BNV's Lemma 15.3(ii):
the number of conjugacy classes is now at most 2^(193d_p), and the
number of representatives per class is at most the size of GL(d_p,p).
Keep these factors separate in Corollary 15.4. Their product is at most
n^μ·2^(193Ω(n)), since d_p²≤μe.

The remaining four bounds in the proof of Theorem 15.5 are unchanged:
Fitting subgroup choices and reservoir choices contribute n^μ each;
Sylow-system subgroup choices inside the reservoirs at most n^(4μ);
and the extension count at most n^μ. Multiply to obtain
`n^(8μ)·2^(193Ω(n))`. This in particular is at most
`n^(8μ+193)` because 2^Ω(n)≤n. The odd-order applications therefore
may safely retain either coarse form with 279. Existing numerical
controls and their statements are unchanged.

This note corrects attribution, not a claim that the book's numerical
theorem is false. The argument reuses the book's structural results.
The arithmetic replay below proves the small table and polynomial
identity; it does not independently formalize BNV in Lean.
