# Two copies of the Kavut–Yücel seed cannot beat 996 under any affine recoding

The peak set (P) of the nine-variable seed printed in
[Hou–Sabo–Slaughter §6](https://arxiv.org/abs/2611.00070), from
[Kavut–Yücel §3.1](https://doi.org/10.1016/j.ic.2009.12.002), has 210 points
where the Walsh magnitude is 28. The finite check here proves
(Pcap g(P)
earnothing) for **every** invertible affine map (g)
of (mathbb F_2^9), not just translations.

**Consequence.** Split an 11-bit truth table into its four nine-bit
restrictions on two specified bits. If any two restrictions are
extended-affine copies of that seed (arbitrary invertible input affine
change and arbitrary output affine addition, independently for each
restriction), the 11-bit Walsh maximum is at least 56, so its
nonlinearity is at most 996. The other two restrictions are unrestricted.
The conclusion also holds for two-dimensional quotient coordinates
chosen by an affine change of the full 11-dimensional input.

Indeed, substituting an invertible input-affine change into the Walsh
sum and adding an output-affine form change the frequency by an
invertible affine transformation and may change its sign. Thus the
two peak supports are affine images of (P). At a common peak, let
(v) be the vector of four slice Walsh coefficients and (z=H_2v)
the four full coefficients there. For any distinct (i,j), take the
signed sum of rows (i,j) of (H_2^{-1}) that computes
(|v_i|+|v_j|). Its four coefficients are two zeros and two entries
of magnitude (1/2), because the sign rows agree in two places and
disagree in two. Thus (|z|_{infty}ge |v_i|+|v_j|=56).

## Exact certificate for the peak-set statement

Fix the source affine 5-flat
[
F=73+operatorname{span}(5,27,40,195,320)
]
in binary coordinates. The span consists of all xor sums. The
flat has 30 points of (P), verified by direct Walsh sums. Choose
complementary directions ((1,2,8,64)) to index its 16 parallel
cosets. Set (Q=mathbb F_2^9setminus P). If (g(P)subseteq Q),
the target (F'=g(F)) must have at least 30 points of (Q).

1. Enumerate all directions of (F') via unique reduced binary row
   bases, using the highest set bit as pivot. Choose the five pivots;
   each row may contain lower nonpivot bits only. Take all 16 coset
   origins with pivot coordinates zero. This is exhaustive and counts
   (2^4 {9rack5}_2=52{,}955{,}952) affine 5-flats. The 679 possible
   targets have 18, 78, and 583 flats missing 0, 1, and 2 points of (Q),
   respectively.
2. With origins in (F) and (F'), (g) induces an invertible
   linear map (B) on the four quotient coordinates and a common
   invertible map (L) on internal five-dimensional directions.
   Inside the coset (q), the affine action is (ymapsto Ly+h_q);
   it may interchange the two halves for each internal normal.
   For every nonzero source normal (a), the corresponding target
   normal is (b=L^{-T}a), *the same for every coset*. In each matched
   pair (q,Bq), sort the two half-occupancies by size. Each source
   count in (P) must be no larger than its sorted counterpart in
   (Q). This is necessary even allowing the pair of halves to
   switch separately in every coset.
3. Enumerate (B) by assigning independent target images to a
   quotient basis and assigning their sums as soon as determined.
   For each (a), intersect its allowed target-normal sets over
   all assigned cosets and reject if one is empty. A preliminary
   sorted occupancy test rejects one target flat, and the stronger
   coset tests leave 29,988 pairs ((F',B)).
4. For each such pair, an invertible linear normal map has to send
   (a+b) to the xor of its images of (a,b). Propagating this
   condition across the unordered xor triples rejects 29,952 pairs.
   For the remaining 36, exhaust all independent image bases in
   five dimensions with the same normal domains. None works. A
   second replay uses standard coordinate basis orders and no xor
   propagation, checking all 29,988 survivors directly. Both reject
   every candidate, before needing to constrain the (h_q).

The checker recomputes the 512 Walsh coefficients by direct integer
character sums. Its positive controls admit the original support as
target, the universal target, and a nontrivial block-affine image
with different internal translations across cosets.

## Replay
```sh
g++ -std=c++20 -O3 check-full-affine-peak-overlap.cpp -o /tmp/affine-overlap
/tmp/affine-overlap
g++ -std=c++20 -O3 -DRECHECK_NO_ARC check-full-affine-peak-overlap.cpp -o /tmp/affine-audit
/tmp/affine-audit
```

This is a computer-assisted exclusion for one affine orbit, not a
Lean proof, a new bound for the unrestricted covering radius, a
classification of all optimal nine-variable functions, or a
cryptographic security claim. Neither replay claims independent
external review.
