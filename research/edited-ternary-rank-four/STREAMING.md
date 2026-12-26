# Stream correction masks to lower the rank-four working space

In the [exact rank-four algorithm](PROOF.md) one can stream k chosen coordinates rather than expanding every coordinate into four Fourier/product entries at once. For n input labels per side, the resulting time and space bounds (for d=O(log n)) are
```
time  : soft-O(n + 4^d + J_k)
space : soft-O(n + 3^k 4^(d−k))
J_k   = sum over c in C of 2^(number of actual 0 labels of c in the chosen k coordinates).
```
In particular, if d≤log_3 n+O(1) there is a choice with the same soft-O(n+4^d) time and soft-O(n^1.1132) working bits. This saves space relative to materializing all transformed counts at once, without an affine or rejected-hit promise. It returns counts for the requested labels, not a materialized 4^d-output array. The output itself and dictionary construction are counted.

## Exact streamed formula

For each subset S of the k chosen coordinates, retain only elements in A and B equal to zero throughout S, then suppress those fixed coordinates. On the chosen coordinates outside S use ordinary cyclic convolution over F_3. On all unchosen coordinates use the edited rank-four product. Call its output Q_S. For each requested c let E(c) be the positions labeled 3 within the chosen coordinates and Z(c) the additional positions labeled 0 there. Then its edited count is
```
sum over E(c) ⊆ S ⊆ E(c)∪Z(c)
    (−1)^(|S\E(c)|) Q_S(c restricted to the complement of S).
```
The local c=3 slice requires that both input letters are zero and hence forces membership in S; the c=0 slice removes the simultaneous zero via inclusion-exclusion. Output letters 1 and 2 are unaffected and cannot be in S. Multiplying these local equalities proves the formula even when the selected coordinates are not a prefix; the implementation permutes them to a prefix. This is the same linear correction as the rank-four transform, not a group-equality screen.

The Q_S array has 3^(k−|S|)4^(d−k) cells. The exact Fourier/edited transform takes soft-linear time in that size. The sum over S is exactly 4^d, while the largest single active array has size 3^k4^(d−k).

## Streaming without scanning every input list for every S

For each input a, enumerate admissible S in increasing bitmask order, as submasks of its zero positions in the chosen coordinates. Merge the per-item streams in a heap retaining one next entry per original input. Do likewise for B. A input item appears once per admissible S; over all 3^d possible input vectors there are 4^k3^(d−k) such appearances (the zero value supplies two choices of inclusion, the other two each one). Since A and B are sets, the bound applies to both actual lists; it is at most 4^d. For each c, a similar heap stream has mandatory mask E and optional submasks of Z, with their parity; this costs soft-O(n+J_k). The heaps and all requested counters are linear size in n up to bit factors. Consume the sorted streams for S in increasing order, process and discard each Q_S, and add its signed contributions to the requested counters. This proves the displayed time and space. One can find a witness by retaining a positive c and halving A as in the full-array algorithm, recomputing only the same selected coordinates and the restricted query. The overhead is logarithmic.

For a uniform choice needing only n,d, Hölder with exponent three gives J_k³≤n²·4^(d−k)11^k from the four local weights 2,1,1,1. Choose the largest integer k≤d satisfying n²·(11/4)^k≤16^d if possible. If n≥4^d, the plain algorithm needs only soft-O(n) space anyway. At d=log_3 n+O(1), taking k=2d ln(4/3)/ln(11/4)+O(1) keeps J_k≤4^d and yields the space exponent
```
log_3(4) − 2 ln(4/3)^2 / (ln(3) ln(11/4)) < 1.1132.
```
For smaller d the exponent is no worse. Selection can also be adapted to the actual query count if useful.

Run `python hybrid.py`. The reference verifies the signed formula against the full transform in 525 prefix-width cases, checks witnesses, and runs complete cube packings for all six widths through dimension five. It uses exact integer ring operations and small fixtures; no speed benchmark, Lean verification, or unrestricted logarithmic-dimension improvement is asserted.
