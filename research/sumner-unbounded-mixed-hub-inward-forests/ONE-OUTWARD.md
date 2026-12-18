# An all-orders, half-size lone-inward branch theorem

## Theorem

Let b≥3 and n≥2b+1. Start with any oriented b-vertex tree B with any chosen attachment vertex r. Add a hub p, the arc r→p, one outgoing leaf p→z, and n−b−2 inward leaves at p. Every (2n−3)-vertex tournament contains this n-vertex tree. By directional duality the same holds for its reverse.

This is a restricted, all-orders embedding theorem for a linear-size arbitrary branch, not arbitrary order-b/host-(2b−1) capacity or global Sumner. It does not assume the asymptotic Sumner theorem or use any finite atlas. The asymptotic Sumner theorem already implies this family for sufficiently large b by rootless placement inside a maximum-score neighborhood; our conclusion has the explicit cutoff b≥3. For fixed b and very large n the direct cap is also elementary. A targeted comparison found no primary source with this exact all-orders statement; historical priority remains unverified.

## Primary inputs

Write A(s)=ceil((18s−23)/7). [Ai–Lian, Theorem 1](https://arxiv.org/pdf/2608.11667#page=1) asserts that every oriented tree on s≥2 vertices embeds into every tournament on A(s) vertices. Its proof treats bi-arborescences as well (PDF p. 8). Use only this universal theorem, not any sharp finite class.

For s≥2 and k leaves, write F(s,k)=floor(3(s+k)/2)−2. This is the integral form of [Dross–Havet, Theorem 4](https://arxiv.org/pdf/1812.05167#page=8). Specifically the proof bounds the integer downward-forest quantity γ by (s+k)/2−1 and invokes Lemma 15, requiring s+k−1+γ vertices. Therefore the proof gives s+k−1+floor((s+k)/2−1)=F(s,k); this is not merely rounding down someone's ceiling bound. Both functions are monotone in their displayed integer arguments.

## Working host, pivot, and a reusable trim criterion

Let H be the host. If H has a terminal sink z, remove it to form the working tournament T, retaining z as the outgoing-leaf image. Otherwise let T=H. In both cases Q=|T| is either 2n−4 or 2n−3. Choose p of maximum indegree m in T and set S=N⁻_T(p). In the sinkless case reserve any successor z of p in H (one exists), so in both cases z∉S. We have m≥ceil((Q−1)/2)=n−2≥2b−1 and Q≥4b−2. If m≥min(A(b),F(b,ℓ)), where ℓ is the number of leaves of B, directly embed all of B in S and then add the n−b−2 hub-inleaves from its complement inside S. Assume henceforth m<A(b) and m<F(b,ℓ).

Call v∈T low if d⁻_T(v)≤b−1, and let K count such vertices. Put x=m−b+1, q=4b−2, and D=q m−binom(q,2). The total indegree deficit from m obeys

    Kx ≤ Qm−binom(Q,2) ≤ D.

The second inequality follows because Q≥q and each forward difference in Q is m−Q<0: m≤A(b)−1≤(18b−24)/7<q. Also outdegree in T is at least Q−1−m≥(10b+3)/7≥b+1 for b≥3.

Choose any t distinct original leaves of B other than its attachment r, with 1≤t≤ℓ−1 and b−t≥2. Their removal keeps B0 connected and never increases the number of leaves: deleting a leaf either drops one leaf or exchanges it for the newly exposed degree-one parent (while at least two vertices remain). None of the removed leaves are adjacent to one another, since B has order≥3, so every parent is retained. Let U be a verified rootless capacity for B0 with U≤m, and put E=m−U. Two sufficient conditions are

    K ≤ E,                         (discard all low vertices of S)
    K ≤ 2(E+1−t).                  (protect t incoming seats per retained low).

For the second condition, take a median order of the K'≤K low vertices in S, and exclude its first min(K',E) positions from the core embedding. If any low vertex remains, its index j≥E (zero based) has at least ceil(j/2) previous predecessors by median prefix feedback (moving it to the front cannot improve an optimal order). At most j−E previous vertices are not excluded, so it has at least E−floor(j/2) excluded predecessors. The second condition guarantees at least t such predecessors at every retained index. Either condition leaves at least m−E=U seats for B0 in S.

After embedding B0, reattach the t leaves greedily in any order in T, avoiding p and the reserved z (which need not be in T). For a low parent of an incoming leaf, the t excluded predecessors are disjoint from all core images, p and z, and at most t−1 earlier repairs can use them. A nonlow parent has at least b incoming arcs in T; at most (b−t−1)+(t−1)+1=b−1 predecessor seats have been used by the other core images, earlier repairs and z. Crucially p is NOT a predecessor of its parent image, since every core vertex lies in S=N⁻_T(p). For an outgoing leaf the parent has ≥b+1 successors; at most (b−t−1)+(t−1)+2=b are occupied by the other core positions, earlier repairs, p and z. Hence there is always an available seat. After completing B, at most b seats of S were used; m−b≥n−b−2 suffices to insert the hub-inleaves there, and then use z for the hub-outleaf. The preserved copy of r lies in S, so r→p is satisfied.

## Low-leaf regime

Set T0=floor(19b/40). If ℓ≤T0, choose t=ℓ−1. Then 1≤t≤b−2, and F(b−t,ℓ)=floor(3(b+1)/2)−2 is a valid capacity U for B0, with U≤3b/2−1/2≤m. Because m<F(b,ℓ) and m is integral,

    x=m−b+1 ≤ (97/80)b−2.

Using D=(4b−2)x−(2b−1)^2 and E≥x−b/2−1/2 gives

    xE−D ≥ P(x)
         := x²−((9/2)b−3/2)x+(2b−1)².

The derivative of P at v=(97/80)b−2 is −83b/40−5/2<0, so P is decreasing on x≤v. Direct exact expansion gives

    P(v)=89b²/6400+63b/32+2>0.

Thus xE>D≥Kx, implying K≤E and resolving this regime.

## High-leaf regime

If ℓ≥T0+1, choose t=T0. For b≥3, 1≤floor(19b/40)≤b−2, so both the deletion and universal bound apply. Take U=A(b−t). Integer ceiling gives A(s)≤(18s−17)/7, and t≥19b/40−1, so

    U+t−1 ≤ (18b−11t−24)/7 ≤ (73/40)b−13/7.

This also shows U≤m: since t≥1, U≤U+t−1<(2b−1)≤m. Consequently

    2x(E+1−t)−D
      ≥ 2x²−((113/20)b−26/7)x+(2b−1)².

The leading coefficient is positive. Its negative discriminant is

    8(2b−1)²−((113/20)b−26/7)²
      =31b²/400+349b/35−284/49>0.

Indeed already 349b/35−284/49>0 at b=3 and it increases thereafter. Thus this quadratic is positive for every real x. Since x≥b>0, K≤2(E+1−t), so protected repair applies.

This proves the theorem in both regimes. The cases m≥A(b) include all sufficiently large n for each b, but no upper bound on n or b is needed.

## Comparison and cold controls

[Mat's inward-decorated spine result](https://papex.org/id/PXP-MYGYTJE7CR9A/v/1) strengthens the host order for certain directed spines and exact terminal arborescences; it is not claimed to imply this arbitrary attached branch. [Benford–Montgomery](https://arxiv.org/abs/2207.06384) gives asymptotic leaf and small maximum-degree bounds, neither used here. [Kühn–Mycroft–Osthus](https://web.mat.bham.ac.uk/D.Kuehn/exacttrees4.pdf) already addresses sufficiently large orders; independent proof only is claimed, not novelty of its asymptotic slice.

The separate Python integer audit recomputes the assorted b=18..25 fixed smaller-atlas-cap checks, recovering minimum gaps 213,17,63,113,167,225,287,353. It then independently checks 25,635 low and 70,645 high integer guard instances in 3≤b≤500 and checks the exact rational polynomial identities. This finite audit is not a premise of the unbounded result. It reads no inputs or files and requires only standard Python. Cold exit 0 marker: SUMNER-LONE-INWARD-UNBOUNDED-PROTECTED-AUDIT-PASS.

## Forest corollary: arbitrarily many rooted inward branches

The proof in fact puts every internal vertex of B **and** its distinguished root in S. In the repair case only original nonroot leaves leave the protected embedding; in the high-degree direct case every vertex of B lies in S. Thus replace the single branch in the theorem by any oriented forest F of nontrivial rooted components with total order b≤(n−1)/2. For at least two components, add artificial arcs along a path through their marked roots in any order and any orientation. This gives an oriented tree B on the same b vertices. Each marked root gains an artificial neighbor and had at least one neighbor in its own nontrivial component, so each is an internal vertex of B. All marked roots therefore land in S; discard the artificial arcs and attach every component at its prescribed root to the hub. The remainder of the seat count uses only b, unchanged. Singleton components simply count as the ordinary p-inleaves. With one nontrivial order-2 branch, the direct universal cap 2 suffices; with none, the same maximum-indegree/sink choice seats the mixed star (provided n≥3). This corollary applies only when there is exactly one outgoing leaf at the hub and every other hub attachment is incoming (or by full reversal); it does not settle generic positive or all deficit cutoffs.
