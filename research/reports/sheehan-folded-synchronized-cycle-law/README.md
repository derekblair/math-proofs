# Exact subtour distribution for synchronized brick permutations

In the invariant-brick setup of the [preceding note](../sheehan-folded-brick-cycle-criterion/README.md), suppose the odd and even brick permutations agree: α=β on t bricks. Consider the fixed mask consisting of all t bricks. If α is uniform, the exact number of capped components has the same distribution as the number of cycles of a uniformly random **odd** permutation on t+2 points. In particular the number of synchronized α making this mask usable is zero for odd t and 2·t!/(t+2) for even t. It does not count alternates from other masks.

Write N=t+1 and regard the block labels as integers mod N. Let R be the full cyclic shift. The odd endpoint map O fixes t and acts on labels 0,…,t−1 by α (after reindexing). The even endpoint map E fixes 0 and satisfies E=R O R⁻¹ because it is the same permutation carried to labels 1,…,t. The contracted cap graph has as many cycles as
`Ψ=E⁻¹O=R (O⁻¹R⁻¹O)`.

As O ranges over all permutations fixing t, the conjugate C=O⁻¹R⁻¹O ranges bijectively over the N-cycles. For injectivity, if two such conjugates agree then O₂O₁⁻¹ commutes with R and fixes t. A permutation commuting with a full cycle is a power of it (the image of one point determines all other images), and only its identity power fixes a point. Both sets have (N−1)! members, so the map is onto. The products RC and CR are conjugate, so their cycle counts agree.

By [Zagier's cycle-count formula, as presented by Stanley, Corollary 3.4](https://math.mit.edu/~rstan/papers/cycles.pdf), the number of N-cycles C for which CR has `j` cycles is zero unless j has the parity of N, and otherwise it is
`c(N+1,j)/binom(N+1,2)`
where c is the unsigned Stirling number of the first kind. Normalizing by (N−1)! gives 2 c(N+1,j)/(N+1)!, conditioned on j having the opposite parity to N+1. This is exactly the cycle-count law of an odd permutation on N+1 points. For j=1 use c(N+1,1)=N! to obtain the stated count.

Writing m=t+2, the expected number of capped components is H_m−(−1)^m/[m(m−1)]. Indeed the probability generating polynomial of the odd-permutation count is [F(z)−(−1)^m F(−z)]/m! with F(z)=z(z+1)…(z+m−1). Its derivative at one has the displayed value: F'(1)=m!H_m, while F'(−1)=−(m−2)!.

A concrete usable example for every even t is α=β equal to brick-order reversal. Then Ψ follows 0,2,…,t,1,3,…,t−1,0 and is a single cycle. Each parity moves for t≥2. In the full synchronized even-length grid any nonidentity brick permutation also has an inversion, so two increasing consecutive image bonds are inverted and the four-rung construction gives an alternate even when the whole invariant mask fails. The theorem applies to a selected invariant synchronized brick subset as well, using its induced order.

This is an application of the classical Zagier–Stanley formula to the contracted matched-rail masks. The finite replay checks the full distribution for small t and explicit reversal for large even t. Lean checks the composition identity, an explicit reversal fixture, and the fixed-anchor/prescribed-arc bijection behind the preceding note's nonsynchronized count; it does not verify the classical Stirling formula or the full graph theorem. No general both-parities or Sheehan resolution, and no priority claim.
