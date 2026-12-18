# A short coprime proof of the index bound for the faithful coset action
Let N be a finite 2-group, σ an automorphism of order three, C=C_N(σ), A=[N,σ], and K=core_N(C). Write [N:C]=4^r and let t_A be the number of moving irreducible copies in A/Φ(A). By coprime action N=AC and [A,σ]=A, so A/Φ(A) has only moving copies and t_A≤r. Then
  log₂[N:K] ≤2r+(2r−2)t_A ≤2r²
for r≥1 (the r=0 case is trivial). This alternative proof applies to the actual coset quotient, not any arbitrary transitive permutation top chart; the block proof still covers the latter.

Indeed ℐ={g⁻¹σ(g):g∈N} has size [N:C] because the map has fibers precisely the cosets Cg. A member h of ℐ obeys hσ(h)σ²(h)=1, so if σ-fixed it has cube1 and equals1. A nontrivial h's C-conjugacy orbit lies in ℐ, and conjugation by C commutes with σ. If the orbit met its σ translate, it would be σ-stable with no σ fixedpoints, hence would have size divisible by three, impossible for a power of two. Thus its three σ-translates are disjoint, so its size is at most (4^r−1)/3 and therefore at most 2^(2r−2).

Select t_A representatives h_i from ℐ whose images form an F₄ basis of A/Φ(A), since ℐ generates A and multiplication by the σ eigenvalue is F₄ scalar there. Their σ-translates generate A by Burnside basis. The subgroup L=C∩C_N(A) is normal under C, and under A it is fixed by conjugation, so it is normal under N=AC; hence L≤K. Conversely any fixed normal K is centralized by A because each g and σ(g) induce the same conjugation on K, so L=K. Inside C, centralizing each h_i also centralizes all its σ-translates. Thus K is the intersection of their centralizers, and [C:K]≤∏|h_i^C|≤2^[(2r−2)t_A]. Multiply by [N:C].

Compare the qualitative boundedness of coprime commutator subgroups in Acciarri–Guralnick–Shumyatsky [Coprime automorphisms of finite groups](https://arxiv.org/abs/2108.00919). This is not a priority claim and is not a substitute for the sharper degree-64 chart estimates needed by the finite a42 receiver.
