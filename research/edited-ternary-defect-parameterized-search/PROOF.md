# Defect-parameterized deterministic 3SUM filtering and edited ternary addition

Let A,B⊆F_3^d be sets and C a list of distinct identifiers c with projection ρ(c)∈F_3^d (the projection need not be injective). Let all three input sizes be at most n, d≤c_0 log_3 n, and let P(a,b,c) be an exact predicate evaluable in polylogarithmic time. We seek an arithmetic triple a+b=ρ(c) with P(a,b,c) true. Define K to be the number of exact arithmetic triples for which P is false; K counts C identifiers separately. There is a deterministic algorithm that returns an actual permitted triple or reports none, without being supplied K or the rejected triples, in time

    O~( n^1.9945 + n² ((K+1)/n²)^(77/577) ).

In particular if K≤n^(2−η) for a fixed η>0, the uniform exponent saving is min(.0055, (77/577)η), independent of c_0. The theorem applies to the one-cell edited ternary table T: let ρ replace output label 3 with 0, and test P(a,b,c) by literal equality T(a,b)=c, where T(0,0)=3 and all other coordinate outputs are ternary sums. It also applies to any fixed ternary sum subrelation. No direction, host, coset or density promise on individual lists is assumed; the bound remains quadratic in the worst case when rejected arithmetic triples are dense. This is not a general subquadratic algorithm for arbitrary T.

Primary comparison: [Majdoddin, arXiv:2610.17420v1, §§18.2–18.3 and 19.4, Theorem 19.9 and Corollary 19.12](https://arxiv.org/html/2610.17420v1#S19.SS4) give the unfiltered 3SUM stages and the O~(n^1.9945) exponent for fixed prime, using its explicit thin matrix-product oracle. [Proposition 20.15 and Open Problem 20.16](https://arxiv.org/html/2610.17420v1#S20.SS5) give the equivalence of the four exceptional functional tables to T and the single-coset baseline. The new extension below is the forbidden-hit-budget stage invariant plus gap-free speculative witness recovery. No stronger same-promise primary baseline was found in a focused search; that is not an exhaustive priority assertion.

## 1. The reusable arithmetic blocks and count oracle

Here is a description of the arithmetic part with enough details to expose how labels and size bounds enter. Use a block size σ in [1, a n^(1/28)], with a sufficiently small constant a. Round down where needed. Tiny n or σ=1 may use the literal quadratic scan. Set ε=1/14, γ=.077. Use the primary source's unconditional integer oracle H(ε,γ): for an N×D times D×N 0/1 product with D≤N^ε, evaluate ≤N²/√D requested entries in O(N²/D^γ). Counts with entries ≤σ are handled by O(log² n) 0/1 calls via binary expansion.

For a linear projection h, let Z(h) count all triples a+b=ρ(c) after applying h, with original identifiers c counted separately. An exact ternary Fourier convolution computes this in O~(n+3^rank-bound) for a projection with that many rows, using exact arithmetic over Z[ω], ω²+ω+1=0. For any nonzero residual vector x=a+b−ρ(c), a row chosen from a polynomial-size 1/r-biased family annihilates it with probability at most (1+1/r)/3. One explicit family: use F=F_(3^μ) with |F|≥3dr and a fixed nonzero F_3-linear functional l:F→F_3. Take all rows (l(t), l(tu), …, l(tu^(d−1))) for t,u∈F. A nonzero polynomial of degree at most d−1 has at most d−1 roots u; otherwise multiplication by its value permutes t and l is uniform. This proves the stated rate. Here r=O(log n), so the family has polylogarithmic size and can be constructed explicitly. Taking a row that minimizes a candidate count over the family is deterministic. Over r independent greedy row choices the false-hit bound is e/3^r times the initial count; genuine arithmetic hits are a constant term independent of the row choices.

First build k=ceil(log_3(n/σ)) rows greedily to minimize the global Z and obtain outer projection π. The exact arithmetic hits number at most n² because (a,c) fixes at most one b, even when many c identifiers share their projection. Thus Z(π)≤n²+eσn². Split each projected class of A and B into blocks of size at most σ. There are O(n/σ) blocks per side. A probe Q=(c,I,J) consists of one original C identifier, one A block I, and one B block J whose labels sum to π(ρ(c)). Every exact arithmetic triple belongs to exactly one probe. If a projected class has N_g items, its block count is at most 1+N_g/σ. Expanding the products of those bounds gives

    |P_0| ≤ n(3^k+2n/σ) + Z(π)/σ² = O(n²/σ).

This formula already counts aliases with their full multiplicity; none are discarded. Enumerate probes by looking up the matching B-block label for each (c,I).

For a linear hash H with h≤q rows, choose q=ceil(log_3(2eσ²)), so D=3^h≤O(σ²). Let cnt_H(Q) count pairs (a,b) in its two blocks such that H(a+b)=H(ρ(c)). Split the h hash coordinates into two halves. If H(ρ(c))=(u,v), the answer is one matrix entry connecting row (I,u) to column (J,v), with middle label λ. Fill X[(I,u),λ] with |{a∈I:H(a)−(u,0)=λ}| and Y[λ,(J,v)] with |{b∈J:(0,v)−H(b)=λ}|. Their product counts exactly the stated pairs. Equal matrix addresses can be computed once, but the returned count is used separately for every labeled probe, including in all sums that choose hashes and certify YES.

Pad to N=Θ((n/σ)√D), with a large fixed constant. The chosen σ and D≤n^ε imply D≤N^ε: D^(1−ε/2)≤(n/σ)^ε. At most O(1+σ/√D) groups of requested addresses suffice, since |P_0|=O(n²/σ). Therefore one candidate evaluation costs

    O~((n/σ)² [ D^(1−γ) + σ D^(1/2−γ) ])
      ≤ O~( n² σ^(−2γ) ).

Writing matrices and probes is within this bound. The polylogarithmic number of row trials and stages preserves it. This is the split-hash count shape of the cited source; the replay below checks equality of counts and actual ternary pairs, not the asymptotic cost of the external oracle.

## 2. A speculative decision routine with a rejected-hit budget H0

Fix a guess H0 for K, and maintain active probes P, initially all P_0. In each stage greedily choose q inner rows, minimizing the sum of *raw* probe counts at each extension. For any active P and any row family trial, all exact arithmetic triples, whether permitted or rejected, contribute the same constant. Therefore the minimization operates on precisely the genuinely false hash residuals. At most σ²|P| candidate pairs precede the hash; by the bias bound there are at most e 3^(−q) σ²|P|≤|P|/2 false hits under the chosen hash.

If the sum of raw counts is greater than |P|/2+H0, return speculative YES. When H0≥K this is sound because more than H0 genuine arithmetic hits must exist among the active probes; not all can be rejected. Otherwise retain every probe with positive count. This reduces the active set from |P| to at most |P|/2+H0. After L=ceil(log_2 n)+O(1) stages at most 2H0+O(n/σ) remain. Scan each remaining probe by iterating its A-block, looking up b=ρ(c)−a in the B-block, and applying the exact predicate. Return YES only for a verified hit, otherwise NO. An empty probe set is immediate NO.

A NO of this routine is sound for *every* guess H0: every permitted triple always lies in an initially listed probe and that probe always has positive raw count, so survives every pruning step. A too-small budget can only yield a false early YES. The time on every input and every guess is O~(n²σ^(−2γ)+H0σ); the recurrence bounds final scans whenever enough stages actually ran, and speculative early exit cannot increase cost.

## 3. Find a witness even under a wrong guess, and learn K automatically

Try H0=0,1,2,4,… . Hold n, the coordinate dimension d, the oracle size rules, σ, and H0 fixed for every call within one attempt. In particular, when halving C one does not require d to be logarithmic in the *smaller* list size: the original n remains an upper bound on its size and on unchanged A and B. All preceding projection, product, and probe bounds apply. Recompute the arithmetic preprocessing if convenient; the logarithmically many calls are suppressed.

A root NO is an authoritative final answer. On a root YES, binary-search the first labeled side C. After splitting a speculative-YES subinstance, use a YES child if available. If the left child says NO, test the right rather than assuming it says YES. If both say NO, abort the attempt and double H0. Such a parent/child contradiction cannot occur at H0≥K, since all restricted inputs have at most K rejected exact arithmetic triples and all calls are then exact. Following a false-positive child can also terminate at a singleton c with no permitted triple. Independently test that singleton with all a and the unique possible b in B; return a literal witness if one exists and otherwise double H0. This second failure is also impossible for a valid guess. Hence a failed attempt is a sound certificate that H0<K, every actual accepted answer is checked, and the algorithm terminates once H0 reaches K (or earlier). The last tried value is at most 2 max(1,K).

For each guess take σ≈min(a n^(1/28), (n²/max(1,H0))^(1/(1+2γ))), with the integer and small-case conventions above. The two terms balance when uncapped. For capped σ the extra H0σ term is bounded by the first. Thus one attempt costs at most

    O~( n^(2−εγ) + n² ((H0+1)/n²)^(2γ/(1+2γ)) ).

The logarithmically many attempts and subcalls preserve this bound with H0 replaced by K. Since εγ=.0055 and 2γ/(1+2γ)=77/577, this is the claimed deterministic bound.

## Optional stronger bound when rejected exact triples can be enumerated

If an explicit list F of rejected exact arithmetic triples is given (or can be enumerated efficiently), deduplicate and index each triple into its unique probe Q. Let f_Q be the count of listed triples in Q. It survives every inner hash because it is genuinely arithmetic. Subtract f_Q from every raw count for that labeled probe; the false-hash potential is unchanged, but adjusted counts now preserve only permitted true hits. Run the ordinary zero-budget threshold on those counts and use exact final verification. This takes O~(n^1.9945+|F|), without needing to enumerate any unfiltered true solutions. The original deterministic binary-search witness reconstruction works with these exact adjusted decisions, restricting F to the labels present.

For T the only rejected symbol triples among arithmetic triples are (0,0,0), (1,2,3), and (2,1,3). For each coordinate and each such symbol triple, choose the smallest product among the two-side literal symbol slice sizes. If enumerating (a,c) or (b,c), check the unique determined third vector by a dictionary. If enumerating (a,b), look up all actual C identifiers with the specified output symbol and projected sum; only genuinely rejected arithmetic triples are reported. The number of repeated enumerated hits is at most dK. Thus the full enumerator takes O~(n+E+K), where E is the sum of the smallest two-side products over three symbols and d coordinates. This is a separate optional bound; the automatic-budget theorem above makes no assumptions on E and does not construct F.

The accompanying replay builds literal split-hash count matrices as sparse dictionaries, checks every stage against original triplets, tests all three explicit join directions, includes arbitrary rejected-triple lists, and forces a raw parent YES followed by two NO children. It also tests projected aliases with dense false hits and planted witnesses. It is a finite correctness control, not a benchmark or independent verification of the external fast matrix-product theorem.
