# Explicit non-soluble mixed-cofactor counts: class three and metabelian cyclic-third kernels

Write g(m) for the number of finite groups of order m up to isomorphism. For c=15 and 21 write T_c(a) for the number of **non-soluble** groups G of order c·2^a whose largest normal 2-subgroup N=O₂(G) has nilpotency class at most three (including the trivial group and all abelian cases), or is metabelian with cyclic γ₃(N) of any order. The following count, not just an eventual estimate, is proved for all integers a≥0:

    4 T_15(a) < g(2^(a+4)),     4 T_21(a) < g(2^(a+5)).

No claim is made here for soluble groups, for class≥4 O₂ with nonabelian derived group or noncyclic third term, or for the full Erdős #1160 mixed-cofactor cases. The argument uses elementary presentation and marked-extension enumeration, plus an exact finite integer replay and a simple analytic tail. The sharp eventual results of [Li–Qiao, version 3, §15](https://arxiv.org/html/2610.14509v3) already give eventual comparisons in broader classes; our restricted all-a fraction does not depend on their unquantified constants.

## 1. Exactly four quotient types

Use [Herzog, J. Algebra 10 (1968), Theorem 1(A,B)](https://www.sciencedirect.com/science/article/pii/0021869368900884/pdf#page=1) on the nonabelian simple composition factors. Burnside's p^αq^β theorem implies they need all three available primes. Both available odd primes occur once in the entire order. Thus at least one of the two largest distinct Sylow orders of a candidate simple factor is an odd prime and cyclic. Herzog directly reduces to PSL₂(5), PSL₂(8), PSL₂(17) or PSL₂(7). The squarefree odd part and its prescribed primes leave only PSL₂(5)≅A5 at odd part 15 or PSL₂(7) at odd part 21, with multiplicity one. There is no normal 2-subgroup in H=G/N, since its inverse image would be another normal 2-group of G. The soluble radical of H has order a power of 2 (an odd prime in it would reuse a factor already consumed by the simple composition factor); hence it is trivial. A nonidentity minimal normal subgroup of H must therefore be a direct product of nonabelian simple groups and is this single simple factor S. The centralizer of S in H embeds in H/S since S is centerless, so it is a normal 2-subgroup and trivial. Hence Inn(S)≤H≤Aut(S).

For A5, action on its five Sylow 2-subgroups embeds Aut(A5) in S5; the restriction to inner automorphisms is faithful, and any automorphism in the permutation kernel then centralizes every inner automorphism and is the identity. Natural conjugation supplies S5. For PSL₂(7), the action on its eight Sylow 7-subgroups is the standard projective line action: translations are a Sylow 7-subgroup fixing ∞, its projective conjugates give one for each point (Sylow number 8). The same inner-faithfulness argument embeds the automorphism group in the normalizer of this action in S8. PGL₂(7) acts triply transitively (a fractional linear map sending any ordered distinct triple to ∞,0,1 is unique). Compose a normalizing permutation by one such projectivity to fix ∞,0,1. It normalizes the translations fixing ∞, so on F7 it is affine (a generator of translations is sent to another generator); fixing 0 and 1 makes it the identity. Thus the automorphism group is PGL₂(7). Consequently j=v₂(|H|) equals 2 or 3 at odd part 15, and 3 or 4 at 21.

Each of the four groups H has two marked generators x,y, first x of order p=5 or 7. For A5 use (0,1,2,3,4) and (0,1,2); for S5 use the same first cycle and (0,1). For PSL₂(7) and PGL₂(7) use the upper unitriangular matrix with upper right 1 and respectively the matrices [0,1;−1,0], [0,1;1,0] read projectively. The checker verifies the four generating pairs by literal finite multiplication, and supplies a Sylow 2-subgroup with presentation (rotation a, reflection b)

    a^(2^(j−1))=b²=1,     bab=a^(-1),

where j=2 gives the four-group. Generation of the required 2^j distinct subgroup elements, and the relators, are checked, so the displayed order and finite presentation suffice. This small replay does not classify simple groups.

## 2. Marked extension estimate

For a kernel N of order 2^n, let d=d(N) and z=log₂|Z(N)|. The map from Aut(N) to GL(N/Φ(N)) has a 2-group kernel J: choose one ordered generating tuple lifting a basis; an automorphism acting trivially on the Frattini quotient acts freely on the set of all ordered lifts (all generate, and a generator tuple determines an automorphism). Thus |J| divides 2^{d(n−d)}. In particular

    |Out(N)| ≤ |GL(d,2)| 2^{d(n−d)−n+z}.

Take an order-p lift of x in G; existence follows by Sylow or Schur–Zassenhaus in the inverse image of <x>, and it can be chosen to map exactly to x. Its conjugation automorphism α of N has order dividing p. For any prescribed matrix on N/Φ(N) there is at most one J-conjugacy class of such lifts. If the matrix is the identity, α is the identity (J is a 2-group). Otherwise <α> is a complement to J above the order-p cyclic image, and Schur–Zassenhaus conjugacy of complements gives the claim, preserving the prescribed generator because the conjugator lies in J. Choices up to Aut(N) induce no additional isomorphism count. Once α is normalized, the outer action of H on N is determined by the outer image of y, so there are at most |Out(N)| possibilities.

For one fixed outer action, compatible extensions, if any, are a torsor for H²(H,Z(N)) with its induced module action: fix representatives of the prescribed automorphisms, choose quotient lifts inducing them, and the ratio of two resulting factor systems is a central 2-cocycle; changing lifts by central elements changes by a coboundary. This standard extension proof also gives the upper bound without using freeness of the torsor. Restriction to a Sylow 2-subgroup P is injective (corestriction after restriction is multiplication by the odd index on the finite 2-primary group). For any action on Z(N), abelian-kernel extensions of P are determined, up to the fixed-kernel/quotient equivalence, by the three central-kernel values of the displayed dihedral relators on a pair of lifts. Indeed a presentation attaches the fixed module, these three relators and both conjugation actions; normalizing modulo the module bounds its order by |Z(N)||P|, so any actual extension with those data is isomorphic to that presentation. At most |Z(N)|³ choices. This yields the following per kernel with specified α matrix bound:

    |GL(d,2)| 2^{d(n−d)−n+4z}.

For a nonabelian N the central quotient cannot be cyclic, hence z≤n−2 and the exponent ends in +3n−8. For abelian N it ends in +3n. These are isotype upper bounds; multiple different presentations or outer markings of the same isotype are explicitly allowed. In comparison, Li–Qiao §15.2 count fixed-quotient factor systems and a general chosen generator tuple; this equality and the literal three-relator Sylow reduction give a tractable finite factor in our four cases.

## 3. Counting nilpotency class two, including all exponent profiles

Assume W=N′ is central, possibly not elementary, and write |W|=2^w. Put A=N/W. Choose a cyclic basis of this abelian group with n_e factors of order 2^e. Thus u=log₂|A|=n−w=Σ e n_e and d=Σ n_e. The Frattini quotient N/Φ(N)=A/2A. The action of Aut(A) on A/2A has image the parabolic preserving the flag given by images of A[2^e]: an entry from a source of order 2^e into a target of larger order 2^f>2^e is zero modulo 2, while every allowed block-triangular matrix lifts by choosing compatible 0/1 entries. If the mod-2 matrix is invertible its lift is surjective by finite abelian 2-group generation and hence an automorphism. The parabolic maps onto its block diagonal Levi group with unipotent 2-group kernel. Every order-dividing-p element can therefore be conjugated by first normalizing its actions on each block and then applying Schur–Zassenhaus to that kernel; when the block image is trivial the element is trivial. Lift the resulting basis change through Aut(A) and choose corresponding lifts in N. This does not assume the basis change is itself an automorphism of N; relator arrays are counted in every such normalized basis.

Over F₂, an element with p-th power one is semisimple. For p=5 the primitive roots are one Galois orbit of degree 4, so a block of size k allows t₅(k)=floor(k/4)+1 matrices up to conjugacy. For p=7 there are two primitive orbits of degree 3, so t₇(k)=binom(floor(k/3)+2,2). These counts include the identity. Therefore the generating coefficient

    A_p(u,d) = [X^u Y^d] product_{e≥1} (sum_{k≥0} t_p(k) X^(ek) Y^k)

counts the A isotypes with all their normalized α matrices. The coefficients are exact integers, not estimates for actions that necessarily extend. For given A and isotype W fix one realization of W and lifts of the marked cyclic basis of A. Each lift's appropriate power and each pair commutator lies in W, giving at most 2^{w d(d+1)/2} choices. The presentation determines N: it has normal center subgroup generated by the marked W, and lifts normalize into powers with bounded residues from A, so its order is at most 2^n and its image onto any corresponding actual N has order 2^n. In the abelian case w=0 there are no nontrivial relator choices. For w>0 necessarily n≥3 and d≥2. The center bound z≤n−2 is valid because W then records the true derived subgroup; allowing unrealizable arrays only increases the upper bound.

Let P(w) denote the partition count (number of abelian groups of order 2^w). Thus an explicit upper bound for fixed H and n is

    U_p(n)=Σ_(w,d) P(w) A_p(n−w,d) |GL(d,2)|
                      · 2^{d(n−d)+w d(d+1)/2+3n−8·1_{w>0}},

with 0≤w≤n, 0≤d≤n−w and impossible w>0 rows above omitted. For fixed a the total bound is U_p(n)+U_p(n−1) with n=a−j_min, omitting negative n terms and both if a<j_min. All weighting is in isotypes; there is no labelled-group denominator in this upper bound.

## 4. Class three with cyclic third lower central subgroup

Let N have class three and L=γ₃(N) cyclic of order 2^k (k≥1). Its derived subgroup W=γ₂(N) is abelian since [γ₂,γ₂]≤γ₄=1, and L is contained centrally in W. Use the same normalized cyclic basis and marking of A=N/W as above. The commutator with a chosen generator x_i defines an additive homomorphism f_i:W/L→L, defined by f_i(wL)=[w,x_i] with commutator convention [u,v]=u⁻¹v⁻¹uv. That f_i is a homomorphism follows because W is abelian and L is central; it vanishes on L. W may have arbitrary abelian exponent type, not just exponent two. The images f_i generate L: W commutes with itself and x_i together with W generate N, so the commutators [W,N] are generated by the [W,x_i]. Since L is a cyclic 2-group, all its proper subgroups lie in a single maximal subgroup. Thus some distinguished index t has f_t surjective. The condition w≥k+1 follows as f_t vanishes on L but has nontrivial image.

There are at most 2^{w−k+1} subgroups L of this order in the fixed marked W, since each such subgroup has exactly 2^{k−1} generators of order 2^k, no two subgroups share such a generator, and W contains at most 2^w elements. Each f_i can be specified by at most w−k images in L, so the total action arrays have at most 2^{kd(w−k)} choices. Record an index t in at most d ways. Then record the generator-power relators and all the commutators involving t. For each unordered pair i,j distinct from t, the Hall–Witt identity modulo γ₄ (the cyclic Jacobi identity of the lower central associated graded group) gives

    f_t([x_i,x_j] L) · f_i([x_j,x_t] L) · f_j([x_t,x_i] L) = 1.

The last two terms are determined by the recorded action arrays and spoke commutators, with signs handled by inversion in central L if the recorded order is opposite. Because f_t is surjective, this costs exactly k bits (at most 2^{w−k} values) for each unrecorded pair. The choice of these particular Hall–Witt constraints does not couple two unrecorded commutators. Additional relations are ignored since this is an upper bound. A power-commutator record plus the chosen conjugation actions again determines N: put the specified normal W first, then reduce the coset lifts modulo their chosen power relations and sort their order modulo W; at most |A||W| normal form words remain, and every actual N with this record is a quotient of that cardinality. The Frattini normalization and extension bound fall entirely within §2–3; they do not need W central in N. In class three, N/Z(N) is nonabelian, so z≤n−3 and the factor −8 becomes −12.

Thus for fixed H the additional integer upper bound V_p(n) sums over
2≤d≤n−w, 2≤w≤n−2, 1≤k<w the expression

    d P(w) A_p(n−w,d) |GL(d,2)| ·
      2^{d(n−d)+w d(d+1)/2+3n−12 + kd(w−k)−k binom(d−1,2)+w−k+1}.

No restriction on the sizes of the cyclic factors of A or W, nor on the order of the cyclic L, is hidden in this sum. The checker also tests signs on all six orders of three adjacent transvections in UT₄(Z/4), with nonzero triples of order four, rather than testing signs only in exponent two. For a fixed cofactor and a the total bound is now F_p(n)+F_p(n−1), where F_p=U_p+V_p and n=a−j_min. The previous class-two term is included in the same budget, not a separate quarter claim.

## 5. Removing the cyclic restriction: common quotient and image rank

Keep W=N′ abelian and let L=γ₃(N) be any nontrivial central subgroup of W, now not necessarily cyclic, with |L|=2^k. The same maps f_i:W/L→L are available. Put K=intersection_i ker f_i as a subgroup of W/L, Q=(W/L)/K, and ρ=log₂|Q|. Thus 1≤ρ and k+ρ≤w. Let λ=max_i log₂|im f_i|, so 1≤λ≤min(k,ρ). We do not assume any map onto L; the common quotient merely saves repeated storage of kernels, whereas image-rank counting charges the fact that all action maps may have small images.

For any finite abelian group A₀ of order 2^m, the number of its subgroups of order 2^b is at most the binary Gaussian coefficient G(m,b). This holds for arbitrary exponent. Induct on m, fixing an index-two subgroup H₀. Contained subgroups are counted by G(m−1,b). A noncontained subgroup intersects H₀ in a subgroup B of order 2^(b−1); for a fixed B the quotient A₀/B is defined because A₀ is abelian. Its required subgroup has order two and is generated by one of at most 2^(m−b) elements outside H₀/B. This gives exactly the Gaussian recurrence G(m,b)=G(m−1,b)+2^(m−b)G(m−1,b−1), with out-of-range terms zero. The product formula gives G(m,b)≤4·2^{b(m−b)}: the product of (1−2^(−i)) for i≥1 is at least 1/4, as the first factor is 1/2 and the remaining product is at least 1 minus the sum of 2^(−i) for i≥2.

Therefore the two subgroup markers cost at most G(w,k)G(w−k,ρ) choices: L is a subgroup in W, K an index-2^ρ subgroup of W/L (Gaussian symmetry). For fixed markers each f_i is specified by a homomorphism Q→L of image size at most 2^λ. There are at most

    B(k,ρ,λ) = min( 2^{kρ}, Σ_{b=0}^λ G(k,b)·2^{bρ} )

such homomorphisms. Use the number of possible order-2^b images and at most ρ generators of Q to prove the second bound; the first forgets the image restriction. Given the full action-map array, select deterministically the first t of maximal image order (no separate choice needed). Record its spoke commutators before the other pairs. Hall–Witt fixes f_t([x_i,x_j]L) through the same two already recorded other terms for all i,j different from t, regardless of whether f_t maps onto L. Every fibre of f_t over an admissible image has exactly 2^{w−λ} elements **in W**. This saves λ·binom(d−1,2) bits in the commutator array; the save does not require simultaneous incompatible arbitrary equations.

The resulting extra exponent factor before extending by H is precisely bounded by the product of G(w,k)G(w−k,ρ), B(k,ρ,λ)^d, and the original relator factor with a saving of λ·binom(d−1,2). Include the same nonabelian center saving −12 as in §4. For smaller n the checker directly sums these integers over k≥2, ρ≥1, k+ρ≤w, 1≤λ≤min(k,ρ), along with the cyclic count of §4; a few cyclic subgroup shapes can be overcounted, never omitted. For n≥35 in the finite prefix one may group the subgroup markers by w,λ and use B(k,ρ,λ)≤2^{λ(w−λ)+3}: each exponent b(k+ρ−b) rises by at least one until b=λ, so the Gaussian 4 factor times the geometric sum factor 2 suffices, and k+ρ≤w. This removes dependence on k,ρ in the hom term while retaining exact Gaussian marker weights. The exact replay tests both in the receiver comparison.

This bound applies to all class-three kernels (including cyclic L by taking k≥1) for the analytic tail, so the tail pays one class-three contribution, not both a cyclic term and a general term. Choosing action matrix normalization on the abelianization and counting the actual W-action as arbitrary Q→L homomorphisms, not arbitrary automorphisms of N, are different independent parts of the count.

## 6. Metabelian cyclic third term in arbitrary higher class

Suppose the class is at least four, W=N′ is abelian and L=γ₃(N) cyclic of order 2^k. Then D=γ₄(N) is nontrivial and proper in L by nilpotency, so D has order 2^c with 1≤c<k and is uniquely determined in cyclic L by c. It need not be central for this argument. Use left conjugation α_i(w)=x_i w x_i⁻¹ for this section. The actions α_i commute on W, since the x_i commute modulo W and inner conjugation by W is trivial on W. The maps f_i=α_i−1 are additive homomorphisms W→L, and their restrictions a_i=f_i|_L map into D. The images f_i generate L and the images a_i generate D: for example the sum of the images of all the generators' deviations on W is invariant under all α_i, by commutation and inverses; the deviation of a product is a sum of translates of the component deviations. This gives exactly [W,N], and the same argument applies on L. Thus some f_t is onto L and some a_u is onto D, because each cyclic 2-group has only one maximal subgroup. They need not be the same index. Surjectivity also gives w−k≥k−c by passing to W/L→L/D.

For fixed L and c, record u (at most d choices) and the a_i (at most 2^{cd} choices, since L is cyclic, each homomorphism to D specified by one element). Then record f_u extending a_u. Any two such extensions differ by a homomorphism W/L→L, so at most 2^{k(w−k)} choices. For every other i the necessary commuting relation f_u f_i=f_i f_u is

    a_u f_i = a_i f_u.

Holding f_u and a_i fixed, differences of solutions for f_i factor through W/L and land in ker a_u, a group of order 2^{k−c}. Hence at most 2^{(k−c)(w−k)} choices for each i≠u. The complete action exponent is at most

    k d(w−k) − (d−1)c(w−k) + cd.

Its difference from the former cyclic class-three action estimate is c[d−(d−1)(w−k)]≤c, since w−k≥1. This uses exactly the metabelian hypothesis, not an automorphism count for a nonabelian W.

To see that the full f_t still yields a saving in higher class, record b_ij=x_i x_j(x_j x_i)⁻¹, an element of W. In these conventions b_ji=b_ij⁻¹. Rewrite x_i x_j x_t into normal order x_t x_j x_i, by first swapping i,j then i,t then j,t, or in the opposite braid order. Without *any* associated-graded truncation this gives

    b_ij α_j(b_it) b_jt = α_i(b_jt) b_it α_t(b_ij).

Reorder the terms in the **abelian** W, obtaining the exact signed relation f_t(b_ij)=f_j(b_it)−f_i(b_jt) in additive notation. Thus all commutators between indices different from t lie in fibres of the full surjective f_t; no deep γ₄ terms are discarded. As before choose t deterministically from the recorded f array, and save k·binom(d−1,2) bits after recording the t-spokes. A literal D32×C2 control tests all six permutations with four nonzero identities, L order four and D order two; the three chosen lifts generate the dihedral group with an extra central factor and use the exact b_ij convention above.

Finally a class-at-least-four group has nonabelian central quotient of class at least three; hence its center index is at least 16, by counting at least two nontrivial derived layers beneath a noncyclic abelianization of its central quotient. This yields −16 instead of −12 in §2. The extra integer majorant for each fixed H is therefore the sum over 2≤d≤n−w, 2≤k<w, 1≤c<k, w−k≥k−c of

    d P(w) A_p(n−w,d)|GL(d,2)| ·
      2^{d(n−d)+w d(d+1)/2+3n−16
         + kd(w−k)−(d−1)c(w−k)+cd−k binom(d−1,2)+w−k+1}.

The factor d records index u, and w−k+1 bounds the cyclic subgroup marker as in §4. This higher-class tranche is included in the same quarter budget in §8, not added after applying a separate quarter estimate.

For a class-four **nonmetabelian** kernel, the untruncated equality before reordering still holds, but the commuting simplification does not. If A=α_i(b_jt)b_it and B=α_j(b_it)b_jt are fixed recorded spoke products, its form is α_t(b_ij)=A⁻¹ b_ij B. Writing it as an equation in α_t(b_ij)b_ij⁻¹ introduces a central commutator with A in W′≤γ₄. One can safely project to W/W′ before the rank deduction; the full image rank cannot be charged for free. Also W′ need not equal γ₄. No estimate for the untreated cases is claimed.

## 7. A canonical dyadic lower bound from surjective arrays

Take d+w=m, with V and W elementary binary spaces of ranks d,w. All W-valued binary quadratic maps on V specified by the d basis squares and the binom(d,2) unordered basis commutators define a central group law: on (v,z),(v',z') use (v+v', z+z'+B(v,v')) for the bilinear cocycle whose diagonal gives q and whose triangle of offdiagonal entries realizes the desired polar values. If all its coefficient vectors collectively span W, the resulting distinguished W is exactly the Frattini subgroup (generated by squares and commutators). The Frattini quotient is V, and no choice of central lifts changes a square (W has exponent two) or a commutator; any two isomorphic groups therefore give isomorphic maps under GL(d,2)×GL(w,2). Consequently the positive integer

    L(m)=max over d+w=m and b=d(d+1)/2≥w of
          ceil( product_{i=0}^{w−1}(2^b−2^i) / (|GL(d,2)||GL(w,2)|) )

is a lower bound for g(2^m). No assumption that this lower bound enumerates all small 2-groups is used.

For m≥3, choose d nearest to 2m/3. Then |d−2m/3|≤1/3 and b≥w+1. Surjectivity probability is at least one half (the union over the nonzero linear functionals on W of the event annihilating all b independent coefficient vectors has probability <2^{w−b}≤1/2). Using |GL(k,2)|≤2^{k²} gives

    log₂ L(m) ≥ w d(d+1)/2 − d² − w² − 1
              ≥ 2m³/27 − 4m²/9 − m/3 − 2.

For the rounding: set t=d−2m/3. The cubic loss is t²(m+t)/2≤m/18+1/54; the remaining quadratic is (5md−5d²)/2−m², equals −4m²/9 at t=0, and has displacement −(5m/6)t−(5/2)t², costing at most 5m/18+5/18. Adding the probability loss one gives the stated simple bound.

## 8. Finite prefix and explicit joint tail

The checker evaluates the exact integer majorant including all declared kernel classes for both cofactors and n=0,…,75. It checks that four times the sum for the two possible H is strictly smaller than L(n+j_min+shift), with shifts 4 and 5. If a<j_min the non-soluble count is zero. The sharper rank bound is used for n≤34 and the grouped Gaussian bound for n≥35. This is not a census of isotypes or a test using small-groups tables.

For the analytic tail, put t=d−2n/3, b=n−3d/2, δ=n−w−d≥0. The Gaussian marker exponent is

    k(w−k)+ρ(w−k−ρ)+4 ≤ w²/3+4,

as the three nonnegative quantities k,ρ,w−k−ρ sum to w and their pairwise product sum is at most w²/3. The action-rank charge with Hall–Witt saving is at most

    dλ(w−λ)−λ binom(d−1,2)+3d
      ≤ (d/4)b_+²+(3d/4)b_++(9d/16)+3d,

by maximizing the upper parabola dλ(b+3/2−λ) over real λ≥0 and using (b+3/2)_+≤b_++3/2. The same account allows k=1 and all cyclic cases (since this tail uses the one general class-three bound). Dimension and subgroup markings have at most (n+1)^8 possibilities including the (n+1)² action-profile factor: two d,w choices, the three k,ρ,λ choices, and even allowing one unnecessary factor (n+1) for the deterministically chosen index. The other action/exponent-profile penalty is ≤3δ+w, since partition count is at most 2^w. It combines with the +3d action estimate to give 3δ+w+3d=3n−2w≤3n. The cohomology contribution is ≤3n and the Gaussian constant +4 as above.

For t≤0 the leading sum .5d²(n−d)+(d/4)b² equals d(2n−d)²/16. Its deficit from 2n³/27 is exactly nt²/8−t³/16≥nt²/8. The quadratic term, including the marker w²/3≤(n−d)²/3, is

    .5d(n−d)+dn+(3d/4)b + (n−d)²/3
      = 22n²/27 − (5n/36)t − (31/24)t².

Thus completing against the cubic loss costs at most 25n/648 (drop the additional negative square). On t≥0 the b_+ terms vanish, the ordinary cubic loss ≥nt²/2, and the Gaussian quadratic marker (n−d)²/3≤n²/27. Against .5d(n−d)+dn=7n²/9+(5n/6)t−t²/2 the completion costs at most 25n/72. Both sides are therefore bounded by 2n³/27+22n²/27+(25/72+9/16)n before the 3n+3n linear and constant costs.

The central-W class-two branch also fits the bound: combine the exponent profile 3δ+w≤3(n−d)=n−3t with its quadratic displacement (5n/6)t−t²/2, then complete against the ordinary cubic deficit ≥nt²/6. For n≥4, |5n/6−3|≤5n/6, so the class-two exponent before polynomial factors is at most 2n³/27+7n²/9+(121/24)n, which is smaller.

The higher-class metabelian tranche also fits this same bound: use §6's extra exponent ≤c, and add its cyclic subgroup exponent w−k+1; their sum is at most w (c<k). The elementary completion of this section with k in place of λ, omitting the Gaussian quadratic marker, gives a leading 2n³/27+7n²/9 and overhead ≤(25/72+9/16)n. Charge the subgroup bound by w≤n−d and the profile penalty by 3δ+w≤3(n−d). Together those charges are ≤4(n−d). One can simply bound the first subgroup cost by n and then absorb the profile's dependence on d as follows: clear the ≤n term, use 3(n−d)=n−3t and the same cubic quadratic deficit. On t≤0 the quadratic shear becomes (n/12−3)t, nonpositive for n≥75; on t≥0 the new linear −3t decreases the previously charged shear. Thus linear total including 3n cohomology can be bounded by (5+25/72+9/16)n <(995/144)n. The extra choices k,c,u are polynomial, within (n+1)^8. Dropping beneficial center savings is harmless.

Thus each of the three classes for each H contributes at most

    (n+1)^8 · 2^{2n³/27+22n²/27+(995/144)n+4}.

The expression is increasing in n and dominates the value for the second quotient using n−1; add at most a factor eight for the six contributions in total. The dyadic target m≥n+6 has log lower at least 2n³/27+8n²/9+(7/3)n−4 by §6. For n≥75 use log₂(n+1)≤n/10 (even floor(n/10) suffices by blocks of 10 starting at 70). The log difference then exceeds or equals

    (2/27)n² − (3871/720)n − 11 > 2.

The last strict inequality at 75 and positive discrete increment for all n≥75 are checked by exact integer arithmetic. This proves the fraction-one-quarter separation simultaneously for all the declared kernel classes in both families.

### Replay and scope

Run `node control.js | diff -u REPLAY.log -` and verify `sha256sum -c SOURCE.sha256`. The independent finite controls also check normalized action-type coefficients, four literal quotient generators and their Sylow types, and signed Hall–Witt on UT₄(Z/4), plus the untruncated class-four swap check on D32×C2. This is a written proof plus exact finite replay, not Lean. The excluded non-soluble remainder is O₂ of class ≥4 with nonabelian W or noncyclic γ₃; full Erdős #1160 is not claimed.
