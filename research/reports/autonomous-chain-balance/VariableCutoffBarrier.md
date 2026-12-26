# Variable cutoff obstruction: an infinite exact family where averaging restores CPC

December 7, 2026. This strengthens the fixed-middle-rank obstruction in ConditionalAnchorCPCFrontier.md by locating it in the variable-cutoff extension of FreelyAttachedUpperCPC.md. It is **not a counterexample to unrestricted CPC or the 1/3–2/3 conjecture**.

For m≥1, let Q have labels x,y,a,t₁,…,tₘ with only x<y and x<a. Add z above y and every tⱼ, with no other cross relations. Put q=m+3, n=q+1=m+4, and T={y,t₁,…,tₘ}. Thus the insertion cutoff b=max(rank_Q(T)) genuinely varies even when i=rank_Q(y) is fixed. Define u=rank(y)-rank(x), v=rank(z)-rank(y).

## Exact obstruction at the rank i=q−1

Condition on y penultimate in Q, equivalently rank_P(y)=q−1 (insertion is always after y). Let h=m!. For u=1,…,m+1:

* If a is last in Q, then b=q−1 and the remaining prefix contains x and all t labels. Fixing rank x=i−u leaves exactly h permutations. The singleton z may be inserted before or after a, producing v=1 or 2.
* If some t is last in Q, then b=q and z must be last (v=2). For each x slot i−u, there are u−1 places for a after x but before y; the m choices of last t times the (m−1)! orders of the remaining t labels give h possibilities per place.

Consequently K(i,u,b=q−1)=h, K(i,u,b=q)=h(u−1), and the exact conditional gap array is G(u,1)=h, G(u,2)=hu, zero elsewhere. For any U>u the reverse-TP2 determinant is h²(u−U)<0. In particular the adjacent conditional weak CPC ratio at u=1 is exactly 1/2 for every m, so even a poset-dependent positive improvement above 1/2 is impossible in a slice. For nonlocal minors the ratio u/U tends to zero. The cutoff K itself has strictly positive rather than reverse-TP2 minors at this i. Thus conditioning on b or treating each fixed-i mixture as satisfying CPC cannot prove the variable-cutoff generalization.

## Averaging over all ranks: exact unconditional CPC

Write s=u+v. The only possible final labels in P are a,z. If a is last then z is penultimate (it must follow y and all t), so y and x have fixed ranks n−1−v and n−1−s; the other positions can be filled in h ways. This case occurs exactly for s≤m+2. If z is last, y and x occupy n−v and n−s; a has exactly s−2 possible slots strictly after x other than y,z, and the t labels can fill other slots in h ways. This occurs for s≤m+3. Hence

    F(u,v) = h [(s−2) 1_{s≤m+3} + 1_{s≤m+2}],  u,v≥1.

The positive sequence in s is 1,2,…,m+1,m+1, followed by zeros. Consecutive ratios are nonincreasing, so for any u≤U and v≤V the full reverse-TP2 inequality holds (compare the increment U−u starting at s and at s+V−v; zero-support cases follow from the terminal interval). This is an explicit family in which the rank mixture is essential: every nontrivial minor of the indicated slice has the wrong sign, yet the full gap array has the desired sign.

At m=1 the conditional adjacent array is [[1,1],[1,2]], unconditional [[1,2],[2,2]]. The five labels and covers x<y, x<a, y<z, t<z give a smaller concrete counterexample to the fixed-rank premise than the previous seven-label witness.

## Every nontrivial middle-rank slice has the wrong sign

The same last-label argument gives an even stronger statement for any fixed rank r of y with 2≤r≤n−2. For 1≤u≤r−1 the only possible v are n−r−1 and n−r. The first count is h (a last, z penultimate); the second is h(n−r+u−2) (z last, a after x other than y). Therefore for U>u the cross determinant is h²(u−U)<0 for every r≥3 in this range. At r=2 there is only one possible u, and at r=n−1 only one v. At every nontrivial fixed-rank slice, **every** nontrivial minor is of the opposite sign; the unconditioned gap array nevertheless satisfies all nonlocal CPC minors. This is more than a single bad summand: there are no good nontrivial rank slices to rescue it by convexity. The global statement depends on how the supports shift with r.

## Verification and scope

VariableCutoffBarrier.lean kernel-checks the four conditional and four unconditional counts using literal enumeration for m=1, their determinant obstruction and the symbolic arithmetic h²u<h²(u+1). All four theorem axiom reports are empty in Lean 4.36.0. The general combinatorial counting bijections and unconditional nonlocal argument are written proofs, not yet end-to-end Lean. Literal independent implementation below enumerated m=1…6 and checked 271 (u,v) cells against both formulas and 1,989 rank-specific cells, no discrepancy. Gemini 4 Neon XHigh was authenticated and reasoning interactively, but exceeded its time bound and was interrupted before a final response; do not count it as a completed peer review. Existing general fixed-anchor counterexamples and the current CPC statement were checked; see Chan–Pak–Panova, https://arxiv.org/abs/2306.09240. This is a proof-route barrier, no priority claim, no solved-total increment.
