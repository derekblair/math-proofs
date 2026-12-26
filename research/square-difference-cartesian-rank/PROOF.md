# Rank multiplication in a fixed composite square-difference alphabet

This is a barrier for a specified repeated alphabet and width rule, not a new lower bound for square-difference-free sets. Krachun's [arXiv:2608.01325v1, Theorem 1](https://arxiv.org/abs/2608.01325v1) gives exponent 0.752796455874514... for D(N), the largest square-difference-free subset of [N]. Naslund's [Hexagon:2610.00151v1, Theorem 1.1](https://hexagonmath.org/2610.00151v1) gives 0.7580758318008816 in the same model (reported Lean formalization PALOMAR-2026-09-19-000006 v2). The latter paper's §6.3 lists a 27-point low code S at primes (19,23), and §8 asks how to retain excess cardinality without rank cost under iteration. The finite code ultimately used in that paper includes exchanges and varying interval widths; the barrier below does not apply to that final code.

## A reusable reset criterion

Let S be a subset of F_p × F_q, for distinct odd primes p,q ≡ 3 mod 4. A coordinate x is allowed to go to y if y−x is a square, allowing 0. Write a→b if this holds in both coordinates and a≠b. In words of length e on S, apply this relation separately at each prime: at its first differing position the difference must be a nonzero square; if there is no difference that coordinate is allowed.

Suppose a path P=(s_1,...,s_k) in S has the following properties:
* every transition changes its p-coordinate;
* the q-coordinate of s_k is allowed to go back to that of s_1.

Then the full Cartesian word alphabet S^e contains a path of length k^e. Inductively, concatenate copies of the lower-layer path under the prefixes s_1,...,s_k. Within each copy the induction hypothesis applies. Between adjacent copies p is settled by the first position, while q is either settled by the first position or, if the q prefix agrees, by the backwards relation of the suffix endpoints. The q endpoints of the resulting path retain the backwards relation: if their leading q digits differ, the relation is settled by the leading pair; otherwise it reduces to that of the suffix. The path has distinct vertices since the prefixes are distinct and each child path has distinct vertices. More generally one may start the recursion with any path with the q endpoint reset property, whether or not its transitions all change p.

This is a directed path, not a claim that all earlier entries have an edge to all later entries. For ordered intervals, the path alone is enough to force pairwise disjoint interiors in path order. The same lower bound on path length applies when free odd digits are added between all low digits: set every odd digit to zero along the path. The first differing digit then occurs at an even place and the odd-prime square criterion is exactly the given first-difference test.

## Explicit equal-width barrier at (19,23)

The checker transcribes the §6.3 list in published order, zero-based. The reset path is
`[0,1,2,5,9,11,16,17,21,23,25]`.
All ten transitions change the 19-coordinate. The first 23-coordinate is 6, the last is 5, and 6−5=1 is a square mod 23. Thus there are paths of length 11^e in the full low code. With no extra digits, there is also a 14-vertex reset path usable for the innermost step, giving 14·11^(e−1) for e≥1. The checker confirms heights 14 and 190 at depths one and two; these finite values do not assert an asymptotic equality.

Suppose all the intervals assigned to the full low alphabet have the same width, or all the intervals in the full alphabet with free odd digits do. Every interval then has width at most 11^(−e). The low moment (full moment divided by the number of free odd-digit choices) at power f is at most (27/11^f)^e. At the exact alpha and the exact admissible (19,23) contribution f quoted in Naslund's paper,

```
alpha = 473797394875551 / 625000000000000
f = 0.0681150585658841330427119
```

the published criterion for this component needs a low moment strictly exceeding (437^e)^(2 alpha−1). The checker verifies the strict reverse comparison with rational log bounds. In fact the equal-width contribution in this model is bounded above by 0.065754 at this alpha, uniformly for e≥1.

A stronger reset path works on two low digits at a time: write the prefixes in increasing order, use the 11-index path above as the column list for prefixes 0,1,2,5,11,17,23,25; use `[0,1,2,5,9,11,16,17,24,26]` for prefixes 8,14,20; use the 11-index path with its first index removed for prefixes 9,16,21. Listing these 148 pairs row by row gives a valid directed path at depth two. Every transition changes the complete 19 word, and the final 23 word is allowed to go back to the first. These finite facts are checked directly, including a four-digit path of 21,904 vertices. Treat a pair of digits as one macro-letter for the reset argument (first-difference testing is unchanged within the macro-letter). At any even depth this forces height at least 148^(e/2); at odd depth, start with the 14-point innermost reset path, giving 14·148^((e−1)/2)≥148^(e/2). Consequently for the balanced pure Cartesian powers, the exact uniform-width contribution is bounded above by 0.063103 at the cited alpha. This is a strict ceiling, not a claimed optimal rate even within the equal-width model.

There is a slight extension that accommodates unbalanced depth while keeping the alphabet unchanged. Append k free choices of low digits from a fixed five-point 19-Paley chain and append l choices from a fixed five-point 23-Paley chain (with the respective odd digits free). Fix all the appended 23 digits to one choice along the path. An ordered path of length 5^k on the appended 19 chain has constant q-coordinate, so it is a valid starting path for the reset recursion. The total path length is at least 11^e 5^k. The low word count is 27^e 5^(k+l), and the square root of the ambient modulus is 437^e 19^k 23^l. The equal-width moment divided by the required test threshold is consequently at most

```
(27/11^f / 437^(2 alpha−1))^e
  · (5^(1−f) / 19^(2 alpha−1))^k
  · (5 / 23^(2 alpha−1))^l.
```

All three bases are strictly below one at the published alpha and f (rational checker). Thus arbitrary unequal depths of this specific form do not restore the published contribution.

Even allowing the ratio between largest and smallest widths to be exp(o(e)) on the full Cartesian lift cannot recover that contribution asymptotically: the path bounds the minimum width by 148^(−e/2), and hence bounds all widths by exp(o(e))·148^(−e/2). This is a statement about subexponential width imbalance, not arbitrary nonuniform intervals.

**Limits.** These arguments do not constrain correlated support thinning, width ratios exponential in depth, different prime supports, translated and twisted fibers in the claimed 11^e model, or the true optimum exponent. A separate both-coordinates-changing 8-vertex path forces height 8^e even under arbitrary translations of the suffix fibers that leave unchanged the local path heights (both coordinates are already settled at such transitions), but that weaker height does not give the same numerical obstruction. No novelty or Lean claim is made.
