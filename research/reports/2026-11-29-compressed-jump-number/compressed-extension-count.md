# Counting all linear extensions of binary-compressed substitution DAGs

This result counts **all** linear extensions, with no jump score. It is a separate comparator for the compressed jump-number algorithms in this draft.

**Input.** A supplied finite acyclic substitution expression. Each internal node lists its child slots and the quotient poset on those slots. Every reference makes a fresh labelled copy, including two slots referencing the same DAG node. Leaves are chains of binary-encoded integer lengths. Let N be the expanded root size and s the grammar encoding length. Let r bound the number of nonempty types in any connected component of any quotient's incomparability graph, and w bound the width of those components. We do not take a binary-encoded number of identical slots as an implicit increment: slots are explicitly listed. Empty slots are deleted *after* forming the quotient's transitive order, so paths through empty slots still induce relations. Unreachable nodes may be dropped.

**Result.** For a fixed prime power pᵃ, the residue of the extension count can be found deterministically in
```
2^{O(r log(w+1))} (pᵃ+1)^{O(r)} poly(s, log(N+1))
```
with ordinary bit arithmetic. The same compressed-input statement holds for a fixed composite modulus by CRT. Exact integer output takes
```
2^{O(r log(w+1))} (B+2)^{O(r+1)} poly(s, log(N+1))
```
for a computable integer B of binary length polynomial in the input and
```
log₂ e(P) ≤ B ≤ 4 c log₂ e(P),
```
where e(P) is the root extension count and c is the largest number of incomparable pairs in one quotient incomparability component. This is polynomial in compressed input size and **output bit length** for fixed r; it does not assert polynomial time in log N for exponentially long exact outputs.

## Coefficients from endpoint skeletons

At a substitution node, a parent extension determines a type word (one type for each child slot) and an independent extension in every child copy. Conversely a type word plus these child extensions determines the parent extension. Type i occurs Lᵢ times, its child size. All copies of type i must precede all copies of type j when i<j in the quotient. Thus the node count is the number W of type words times the product of the child counts slot by slot. Memoization is by DAG node, not by child copy.

If C and D are distinct incomparability components, all their cross pairs are comparable. Along an incomparability edge x∥y, the orientation of x and y relative to a comparable z cannot differ; otherwise x<z<y or y<z<x. Propagating across edges in both components gives a single orientation across C and D. Their order is total, so W factors over the components. We analyze one component on q≤r types.

Enumerate the chronological first and last occurrences of every type, using a single combined event for Lᵢ=1. A start is enabled after every strict quotient predecessor has finished; a finish is enabled for each already-active type with distinct endpoints. Active and startable types form a single antichain: comparability between them would either have prevented the active type from starting or prevent the startable type now. There is one next event per enabled type. Therefore the depth is at most 2q, with at most w choices per step (and exactly one choice in a total order).

Between consecutive events, only the currently active types can appear. In a gap with active alphabet A, all words contribute the multivariate series 1/(1−Σᵢ∈A xᵢ). Subtract the one or two designated endpoint occurrences from each Lᵢ to obtain the residual vector b. The number encoded by this skeleton is [xᵇ]1/Q, where Q is the product of these linear factors; empty gaps contribute 1, Q(0)=1, and its degree D is at most 2q. Every allowed type word determines its unique skeleton and gap split; conversely any choice of gap words with the required residual vector yields an allowed word for the given skeleton. No extension is counted twice.

## Fast coefficient extraction at a prime power

The section operator Λ_d keeps monomials with exponents pu+d, and reindexes them to u, for d a vector of base-p digits. It satisfies Λ_d(F(x)G(xᵖ))=Λ_d(F(x))G(x). Work modulo pᵃ and set h=p^{a−1}. Frobenius modulo p and repeated p-th powering of congruences give Q(x)^{ph}=Q(xᵖ)^h modulo pᵃ. Here the lifting step follows by expanding (B+pʲC)^p: each nonconstant term is divisible by p^{j+1} when j≥1.

Write 1/Q = Q^{h−1}/Q^h. Given a ratio P/Q^h, a digit section yields the fixed-denominator ratio
```
Λ_d(P Q^{(p−1)h}) / Q^h .
```
Indeed Q^{ph}=Q(xᵖ)^h, so the denominator pulls through the section. Process the least significant digit vectors of b to the most significant, and return the final numerator constant term. Since deg P≤hD is invariant and before taking a section the degree is at most pᵃD, a dense total-degree representation needs at most binom(q+pᵃD,q) coefficients; this is (pᵃ+1)^{O(q)}. Elementary multiplication, powering, and digit extraction give the claimed runtime. The number of digit rounds is O(log(N+1)). There is no expansion of any child or of the full type word.

## Exact integer output with a tight bit budget

In one component, project a type word to every incomparable pair. These projections determine it: label each occurrence by its ordinal within that type, and compare every pair of occurrences either in a projection, by the quotient order, or by the same-type ordinal. Thus log₂ W is at most the sum of the log₂ binomial shuffle counts for the incomparable pairs.

Conversely every shuffle of either particular incomparable pair can occur in a feasible word: emit the ideal of all strict predecessors of the pair first, emit the two chosen types in that shuffle, and then emit the remaining types in a quotient topological order. Hence each log₂ binomial shuffle count is at most log₂ W. For pair sizes with k=min(Lᵢ,Lⱼ)>0 and T=Lᵢ+Lⱼ, use the integer cap
```
u(k,T) = k (ceil(log₂(T/k)) + 2).
```
The ceiling is computed by exact integer comparisons k·2^j≥T. The elementary bounds (T/k)^k ≤ binom(T,k) ≤ (exp(1)T/k)^k and T/k≥2 give log₂ binom(T,k) ≤ u(k,T) ≤ 4 log₂ binom(T,k). Sum the caps in each component and then across the node; call the total U. Consequently log₂ W≤U≤4c log₂ W. The additivity across components follows from their series order.

Compute the binary integer B at the root by the recurrence B_node=U_node+Σ_slots B_child, with zero at a chain leaf. The exact multiplicative extension-count recurrence gives log₂ e(P)≤B≤4c log₂ e(P). The bit size of B is polynomial in the grammar and log(N+1) because e(P)≤N!. If B=0 return 1. Otherwise use enough distinct deterministic small primes that their product exceeds 2^B, and reconstruct by CRT. The first B+1 primes suffice and have magnitude polynomial in B+2; even a direct sieve supplies them at polynomial cost in B+2. For each prime the section engine above has dependence (p+1)^{O(r)}, proving the claimed total bound. An exponentially large expanded N does not force a large exact answer: e.g. a fixed quotient with several huge but mutually comparable chain types and only short incomparable types has B=O(log N).

## Checks and comparison

- The generic section and two-modulus uniqueness index lemmas are Lean-checked; the written algorithm and bound are not fully formalized.
- The coefficient replay checks 480 exact comparisons on small quotients and 12 controls involving binary sizes above 10^100.
- The hierarchy replay checks 78 grammar DAGs, 1,764 modular node values against independent labelled ideal DP, 78 CRT roots, and four closed-form residue controls above 10^100. It includes repeated slots, transitive paths through empty slots, non-topological type indices and multiple series components. The huge controls do not attempt giant CRT. The JS code is a small-instance replay rather than a production implementation for large parameter r.
- [Counting Linear Extensions of Modular Partial Orders](https://ieeexplore.ieee.org/document/10522694/) addresses expanded input. [Egas Santander, Santoro and Smith](https://arxiv.org/abs/2601.14482) use specialized incomparability structures; [Rowland and Yassawi](https://www.numdam.org/article/JTNB_2015__27_1_245_0.pdf) and [Bostan, Christol and Dumas](https://arxiv.org/abs/1602.00545) provide the standard coefficient-section machinery. Our conclusions concern a supplied binary-compressed grammar and output bit length, not an improvement to a worst-case bound for arbitrary expanded posets. No priority claim; direct Google exact-query access was unavailable on Nov 29, 2026.
