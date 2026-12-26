# Weighted directed-path refinement of the Dross–Havet few-leaf bound

Let A be an oriented tree on n≥2 vertices with ℓ (underlying degree-one) leaves. Root A at r; an arc is up if it points away from r and down if it points toward r. The nontrivial components of the up/down arcs are out-/in-arborescences. Let f(r)=γ↓(r) and g(r)=γ↑(r) in [Dross–Havet, Lemma 15 and Theorem 4](https://arxiv.org/pdf/1812.05167#page=7). Equivalently, a down component contributes (#arcs)+(#sources)−1 and an up component contributes (#arcs)+(#sinks)−1. In particular, isolated vertices are not counted. Write S=n+ℓ−2, and

  J(r) = [r is a leaf] + [r has both incoming and outgoing arcs]
         + #{nonroot vertices with both an incoming child arc and an outgoing child arc}.

For each directed arc x→y give it down weight 1+[indeg_A(y)≥2] and up weight 1+[outdeg_A(x)≥2]. Let W be the largest among w_down(P)+J(end P) and w_up(P)+J(start P) over every directed path P, including single vertices. Then

  unvd(A) ≤ n+ℓ−1 + ⌊(S−W)/2⌋.                                    (1)

The minimum exact γ certificate used below is computable in linear time, as are W and its simpler structural lower bound. If η is the number of vertices having both indegree ≥2 and outdegree ≥2, and L is the longest directed path measured in edges, W≥L+η: each such vertex is counted in J(r) at any root (it loses at most one incident edge to its parent), and every arc has both weights at least one.

## Exact γ identities

1. For x→y, f(y)−f(x)=1+[indeg_A(y)≥2]. On changing the root from y to x the only altered arc is xy, removed from the down forest. At root y, y is a sink of its down component; its down-forest in-degree is exactly its full in-degree. For a down forest write γ=m+s−c, where m is its arc count, s is its number of active sources, and c is its number of nontrivial components. If y has no other predecessor, it becomes isolated; if x also becomes isolated then the sole component and its source disappear, otherwise neither source count nor number of nontrivial components changes. Both cases reduce γ by one. If y has another predecessor, y stays active. If x becomes isolated, the active source x disappears, while the number of components is unchanged. Otherwise the old component splits into two nontrivial components and the source count stays fixed. Both cases reduce γ by two. Reversing all arcs gives g(x)−g(y)=1+[outdeg_A(x)≥2].

2. At every root r, f(r)+g(r)=S−J(r). The edge terms of the two component sums contribute n−1. For v≠r call a child arc the same or opposite type as v's parent arc, where the type is up or down. The sources/sinks of the appropriate type count one at v precisely when there is no same-type child, whereas a new opposite-type component starts precisely when v has an opposite-type child. The net local contribution is therefore +1 at an original leaf, −1 where both types of child occur, and zero otherwise. At the root there is no parent arc and the contribution is minus the number of child types present (one or two). Summing these expressions proves the identity.

## Capacity and one-seat corollary

Set δ=min_r min(f(r),g(r)). The exact edge identity shows that a minimizer of f is a source, and a minimizer of g is a sink. Apply Dross–Havet Lemma 15 to A or its reversal to obtain unvd(A)≤n+ℓ−1+δ. Reversal is allowed because host reversal is a bijection of the set of all tournaments on a fixed order. For P:x→…→y, f(y)=f(x)+w_down(P), so S−J(y)=f(y)+g(y)≥2δ+w_down(P). Similarly S−J(x)≥2δ+w_up(P). Maximize and take the floor. One depth-first graph traversal computes all f,g values after the first root's two component sums; two acyclic longest-path dynamic programs compute W, using J(r) at ending or starting vertices. The runtime statements concern the certificate bound, not embedding in a supplied tournament.

If A has a directed path of length two, W≥2. In the remaining antidirected case, let s be the number of sinks and ℓ_s the number of original leaves among those sinks; all vertices are either sources or sinks. Root at any source. Every nontrivial down component is a star at a sink v, with t=deg(v)−1≥1 leaves and contribution 2t−1. The sum is f=2(n−1)−3s+ℓ_s. In the reversal the analogous value is 2(n−1)−3(n−s)+(ℓ−ℓ_s). These sum to n+ℓ−4, so δ≤⌊(S−2)/2⌋. Consequently in every case

  unvd(A) ≤ ⌊3(n+ℓ)/2⌋−3,

one seat below the integer bound directly obtained from Dross–Havet's proof, including n=2. For a larger W use (1). The threshold W≥3ℓ−n+1 suffices for the host 2n−3, by taking the integer floor in (1). Independently of W, the one-seat bound suffices when ℓ≤⌊(n+1)/3⌋.

If α=min_r f(r) and β=min_r g(r), the same path argument gives α+β+W≤S, since the endpoints separately satisfy f≥α and g≥β. In the antidirected case α+β=S−2 exactly by the reciprocal star calculation. Thus α+β≤S−2 without exception.

## Consequence for the universal finite bound

Use the [Ai–Lian preprint, Corollary 9, Lemma 10 and Corollary 11](https://arxiv.org/pdf/2608.11667#page=7). Let h be the order of its heart H, k_H its leaves, and s=n−h. When both leaf clusters are nonempty, that preprint bounds the capacity by 2s+3h−3 plus either Q_down at a heart source or Q_up at a heart sink. The two leaf-orientation corrections cancel when we choose the corresponding γ minimizers, so the sum of these two Q values is α(H)+β(H)≤h+k_H−4. One Q is therefore at most floor((h+k_H−4)/2). This strengthens their Corollary 11 to 2n+2h−6 for h≥3 (using k_H≤h−1), and 2n−1 for h=2 (k_H=2).

The few-leaf bound, using ℓ≤n−h, gives floor(3n−3h/2−3). For h≥3 and two clusters the real bounds meet at h=(2n+6)/7, height (18n−30)/7, so the smaller integer bound is at most floor((18n−30)/7). With exactly one cluster, their Lemma 12 is 2n+h−3; the crossing with the new few-leaf line is (12n−15)/5≤(18n−30)/7 for n≥8. The new h=2 bound 2n−1 is also at most (18n−30)/7 for n≥6. Bi-arborescences satisfy 2n−2. Thus f_universal(n)≤floor((18n−30)/7) for n≥8 without small cases, and also n=6,7 by the same bounds with the integer one-cluster maxima 11,13. For n=4,5 a star is a bi-arborescence and a path follows from the few-leaf bound. The only remaining shape at order 5 has branches of lengths 1,1,2 from a degree-three vertex; the exact control checks its 16 orientations and finds a directional gamma minimum of at most 1 in every case, hence capacity at most 8. This gives the stated bound for all n≥4; at n=2,3 use 2n−2.

For n≡6 mod 7, n≥13, write 2n+6=7q+4. At h=q the many-leaf line is A=2n+2q−6; at h=q+1 the integral few-leaf line is also A. Monotonicity bounds all other integer h, and the floored real height is A+1. The one-cluster floor and h=2 and bi-arborescence caps are at most A in this residue where n≥13. This saves one more seat.

## Verification and precedence

The separate exact-control script examines all orientations of one representative of every underlying tree of orders 2..10. It recomputes f,g directly from the components at each root, verifies both exact differences, J identity, W inequality, antidirected sum and one-seat corollary. It is an arithmetic/combinatorial control, not a Lean reconstruction of Lemma 15.

[Original Dross–Havet](https://arxiv.org/abs/1812.05167) explicitly supplies the γ construction, the root-minimum capacity in §7.1, and strict decrease upon moving to an incoming neighbor. §7.1 also states an antidirected equality that conflicts with its own definitions: for the four-vertex path 1→2←3→4 rooted at source 1, the only downward arc is 3→2, giving γ_down=2+1−2=1, not (4+2)/2−1=2. The other source 3 and the dual sources give the same exact minimum 1. This example avoids any half-integer convention. The present statement makes no novelty claim for that monotonicity or for the existing leaf asymptotic bounds. [Benford–Montgomery](https://arxiv.org/abs/2103.06229) gives stronger few-leaf asymptotic regimes and repeats the Dross–Havet linear finite bound; [Ai–Lian](https://arxiv.org/abs/2608.11667) improves the many-leaf side and states a different structural packing refinement. Targeted literature search found no prior statement of (1), the local exact identity, or the improved universal constant; this is not an exhaustive priority claim. The n27 positive application uses only n=17,ℓ=8,δ≤10, giving cap34.

### What was verified in Lean

Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612: fresh compile and separate import audits succeed for the exact local charge change, root/nonroot joint accounting, the integer two-edge improvement, and the finite crossing/correction arithmetic. Only standard propext and Quot.sound occur in these core statements. The translation from an arbitrary oriented tree to the charge equations, the two cited embedding constructions, and the derived theorem about all tournaments are mathematical proofs in this note, not end-to-end Lean declarations.

The uniform one-seat improvement is sharp for the literal root-gamma certificate: for a balanced antidirected double star with central arc x→y, a sink leaves on x, and a source leaves on y (a≥1), the reciprocal star formulas give both minima 2a−1. This is not a sharpness claim about the actual tournament capacity.
