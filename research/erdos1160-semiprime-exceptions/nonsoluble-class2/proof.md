# Explicit non-soluble mixed-cofactor isotype bounds, class-two kernel

Write g(m) for the number of finite groups of order m up to isomorphism. For c=15 and 21 write T_c(a) for the number of **non-soluble** groups G of order c·2^a whose largest normal 2-subgroup N=O₂(G) has nilpotency class at most two; the trivial group and every abelian case are included. The following count, not just an eventual estimate, is proved for all integers a≥0:

    4 T_15(a) < g(2^(a+4)),     4 T_21(a) < g(2^(a+5)).

No claim is made here for soluble groups, for arbitrary class≥3 O₂, or for the full Erdős #1160 mixed-cofactor cases. The argument uses elementary presentation and marked-extension enumeration, plus an exact finite integer replay and a simple analytic tail. The sharp eventual results of [Li–Qiao, version 3, §15](https://arxiv.org/html/2610.14509v3) already give eventual comparisons in broader classes; our restricted all-a fraction does not depend on their unquantified constants.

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

## 4. A canonical dyadic lower bound from surjective arrays

Take d+w=m, with V and W elementary binary spaces of ranks d,w. All W-valued binary quadratic maps on V specified by the d basis squares and the binom(d,2) unordered basis commutators define a central group law: on (v,z),(v',z') use (v+v', z+z'+B(v,v')) for the bilinear cocycle whose diagonal gives q and whose triangle of offdiagonal entries realizes the desired polar values. If all its coefficient vectors collectively span W, the resulting distinguished W is exactly the Frattini subgroup (generated by squares and commutators). The Frattini quotient is V, and no choice of central lifts changes a square (W has exponent two) or a commutator; any two isomorphic groups therefore give isomorphic maps under GL(d,2)×GL(w,2). Consequently the positive integer

    L(m)=max over d+w=m and b=d(d+1)/2≥w of
          ceil( product_{i=0}^{w−1}(2^b−2^i) / (|GL(d,2)||GL(w,2)|) )

is a lower bound for g(2^m). No assumption that this lower bound enumerates all small 2-groups is used.

For m≥3, choose d nearest to 2m/3. Then |d−2m/3|≤1/3 and b≥w+1. Surjectivity probability is at least one half (the union over the nonzero linear functionals on W of the event annihilating all b independent coefficient vectors has probability <2^{w−b}≤1/2). Using |GL(k,2)|≤2^{k²} gives

    log₂ L(m) ≥ w d(d+1)/2 − d² − w² − 1
              ≥ 2m³/27 − 4m²/9 − m/3 − 2.

For the rounding: set t=d−2m/3. The cubic loss is t²(m+t)/2≤m/18+1/54; the remaining quadratic is (5md−5d²)/2−m², equals −4m²/9 at t=0, and has displacement −(5m/6)t−(5/2)t², costing at most 5m/18+5/18. Adding the probability loss one gives the stated simple bound.

## 5. Finite prefix and explicit tail

The dependency-free checker evaluates the exact integer majorant and receiver for every n=0,…,62 in both families, and checks 4[U_p(n)+U_p(n−1)]<L(n+j_min+shift), using shifts 4 and 5, respectively. Values a<j_min give T=0. No GAP data or externally tabulated small-group count is used. An independent partition-multiplicity recursion gives 34 exact checks of the weight DP.

For an analytic tail, define δ=(n−w)−d≥0. There are at most 2^δ cyclic-exponent profiles of A with those dimensions (partitions of δ obtained by subtracting one per cyclic factor), and non-first-block multiplicities have sum ≤δ. The first block type count is at most (n+1)², and each other block of size k has at most (k+1)²≤2^{2k} possible types. Hence A_p(n−w,d)≤(n+1)² 2^{3δ}. Also P(w)≤2^w; we conservatively charge these two exponent penalties as at most 4n before summing. There are at most (n+1)² dimension pairs. Dropping the beneficial nonabelian center correction, bounding |GL(d)| by 2^{d²}, and w≤n−d, it remains to bound .5 d(d+1)(n−d)+dn+3n. Put t=d−2n/3. The cubic loss from the maximum 2n³/27 is t²(d+n/3)/2≥nt²/6, and the remaining quadratic .5d(n−d)+dn equals 7n²/9+(5n/6)t−t²/2. Completing the square gives at most

    2n³/27 + 7n²/9 + (97/24)n.

Thus the sum of the two quotient upper bounds has log at most

    1 + 4log₂(n+1) + 2n³/27 + 7n²/9 + (193/24)n.

The second quotient uses n−1 and is bounded by the same increasing expression before the factor two. For both cases the dyadic target exponent m≥n+6. The lower polynomial of §4 is increasing for m≥5 and evaluates at n+6 to 2n³/27 + 8n²/9 + (7/3)n −4. For n≥62 use log₂(n+1)≤n/4 (even floor(n/4) suffices by groups of four integers starting at 60). Consequently the log difference ≥ n²/9−(161/24)n−5 is larger than 2 at 62, and increases thereafter. This is exactly the spare factor four. It combines with the fully exact finite interval and proves the statements for all a.

### Replay and scope

Run `node control.js | diff -u REPLAY.log -` and verify `sha256sum -c SOURCE.sha256`. This is a written proof plus exact BigInt finite-prefix and literal quotient checks, not a Lean formalization or a full Erdős #1160 solution.
