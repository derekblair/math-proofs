# Uniform quadratic coefficient: local generators, no denominator branching, and a sub-enumeration window

**Theorem.** Fix \(k\ge2\), but let the squarefree positive \(A\) and positive \(D,X\) all be given in binary. In the nontrivial range \(AD^2<X\), the least positive \(t\) such that \(t^2+AD^2\le X\) is \(k\)-full, or absence of one, can be determined by a Las Vegas algorithm. If \(A\le X^\delta\), its expected bit time is \(X^{\psi_k(\delta)+o(1)}\), where
\[
 \psi_k(\delta)=
 \max_{\substack{k\le e\le2k-1\\ l\ge0,\;\ 0\le u_j\le l\ (j\ne e)\\
            e l+\sum_{j\ne e} j\,u_j\le1}}
 \left(\sum_{j\ne e}u_j+\min\{l,l/2+\delta/4\}\right).
\]
Here \(j\) ranges over \(k,\ldots,2k-1\) and \(k,\delta\) are fixed. In particular \(\psi_k(\delta)<1/k\) whenever \(\delta<2/k\), strictly improving direct \(k\)-full norm enumeration throughout that parameter window. For \(k=3\), the **exact value of this LP upper-bound exponent** (not an algorithmic lower bound or an optimality claim) is
\[
 \psi_3(\delta)=
 \begin{cases}
 3/14+\delta/4,&0\le\delta\le2/7,\\
 1/4+\delta/8,&2/7\le\delta\le2/3,\\
 1/3,&\delta\ge2/3.
 \end{cases}
\]
For example \(A\le X^{1/2}\) gives \(X^{5/16+o(1)}\); \(A\le X^{3/5}\) gives \(X^{13/40+o(1)}\). The exponent comparison is against enumerating candidate norms, not a literature-optimality or deterministic complexity claim. No Lean, no unbounded or consecutive-powerful conclusion. Trivially oversized inputs are rejected in polynomial input length. We are given squarefree A; the already needed exact prime factorization of A can also verify it without changing the bound.

## 1. Stream ordinary ideals; enumerate just one inverse-class representative per row candidate

Write \(K=\mathbb Q(\sigma)\), \(\sigma=\sqrt{-A}\), maximal order \(\mathcal O\), and \(\Delta_K\in\{-A,-4A\}\). Factor \(A,D\) by [Lenstra–Pomerance, Theorem 10.5](https://www.cs.umd.edu/~gasarch/TOPICS/factoring/rigorous.pdf#page=28), in rigorous expected \((AD)^{o(1)}\); in this range both inputs have \(O(\log X)\) bits. Factoring public integer norms below will use the same established complexity or an ordinary sieve, not an unproved factorization assumption.

For each \(g\mid D\), put \(d=D/g,\ Y=\lfloor X/g^2\rfloor,\ w=t_0+d\sigma\) with \(\gcd(t_0,d)=1\), so the original norm is \(g^2N(w)\). Use the [previous ideal offset argument](PROJECTIVE-LATTICE-QUADRATIC-FIELDS.md): make prime norms dividing \(2Ag\) exceptional, enumerate low prime-ideal offsets \(0,\ldots,k-1\) independently at ideals above those primes, and at candidates verify the exact rational exceptional valuations. At any other prime, no inert ideal divides primitive \(w\) and at most one split ideal above the prime can divide \(w\); the norm valuation is then the single ideal valuation. The number of \(g,\mathfrak C\) branches is \(X^{o(1)}\) uniformly in \(A,D\), since at most \(2\omega(2AD)\) prime ideals can be exceptional and \(k\) is fixed. On each branch
\[
 (w)=\mathfrak C\prod_{j=k}^{2k-1}\mathfrak A_j^j
\]
as before. Choose \(e\) for which the norm of \(\mathfrak A_e\) is largest. **Enumerate the other integral ideals \(\mathfrak A_j\) directly**, rather than enumerating class representatives separately for fixed factors.

Uniform streaming enumeration of integral ideals of norm at most \(U\) takes \(U X^{o(1)}\) expected bit time for \(U\le X^{O(1)}\). Loop over the ordinary integer norm \(n\), factor it in expected \(n^{o(1)}\) bit time, and for each prime compute prime ideals above it from the factorization of the fixed-degree minimal polynomial of the integral basis generator modulo that prime. Its coefficients have \(O(\log X)\) bits. Since the maximal order is monogenic with that integral basis, the prime ideals are given by the polynomial factors, including repeated-factor (ramified) cases; the distinct prime ideals and residue degrees alone suffice. In the split case distribute the given prime exponent between up to two ideals, in the inert case the prime exponent must be even, and in the ramified case the distribution is unique. There are at most \(\tau(n)\) ideals of norm \(n\). Explicit products of HNF bases, and inverse ideals \(I^{-1}=\bar I/N(I)\), cost polynomial bit length in fixed quadratic dimension. Stream recursively or by dyadic boxes; the same bound applies on an interval \([U,2U)\), and repeated inner enumerations are charged to their outer tuple. No \(A\)-dependent linear sieve over the field discriminant is assumed.

For a fixed tuple let
\[
 T=\mathfrak C\prod_{j\ne e}\mathfrak A_j^j,\qquad
 L=(Y/N(T))^{1/e}.
\]
Reject if \(L<1\) or if a fixed norm exceeds \(L\). Reject also if \(\gcd(N(T),d)>1\): an actual \(N(w)=N(T)N(\mathfrak A_e)^e\) is a unit at each prime dividing \(d\). Enumerate integral ideals \(B\) of norm at most
\[
 B_*=\min\{C\sqrt A,\ L\},
\]
where one can take an absolute \(C=2\). For any actual free ideal \(\mathfrak A_e\), the inverse class has a representative of norm at most \(C\sqrt A\) by the ordinary imaginary quadratic Minkowski bound. It also has representative \(\overline{\mathfrak A_e}\) of norm at most \(L\); the minimum-norm representative is therefore beneath both caps. Redundant representatives are harmless. Enumerate them per row, with no separate \(\sqrt A\) preprocessing cost.

For each \(B\), test whether \(I=T B^{-e}\) is principal using weighted Gauss reduction of its rational lattice basis and take one generator \(\kappa\) if so. For every nonzero \(x\in I\), \(N(x)/N(I)\) is a positive integer, equal to 1 exactly for a generator, as \((x)I^{-1}\) is integral. This makes a shortest vector test exact, independent of any class group computation. The norm in the complex embedding is the ordinary Euclidean norm squared, and the rational Gram form in the integral coordinates allows exact Gauss reduction in polynomial bit length. All ideal bases and generators have polynomial bit length in \(\log X\) because only fixed powers and products of fixed-length lists with norms bounded by \(X^{O(1)}\) occur. Enumerate the constant-size unit group (\(\{\pm1\}\) except \(A=1,3\)). The row is then
\[
 w=Rz^e,\qquad R=\kappa\varepsilon,\qquad z\in B,\qquad
 N(z)\le N(B)L.
\]
An actual free \(\mathfrak A_e\) has \((z)=\mathfrak A_e B\) for an enumerated inverse-class representative \(B\), and some unit reconstructs \(w\). Conversely any \(z\in B\) makes \(\mathfrak A_e=(z)B^{-1}\) integral; exact candidacy checks complete soundness.

## 2. A p-local generator eliminates all variable bad-prime denominator loss

Fix a \(\mathbb Z\)-basis \(b_1,b_2\) of \(B\). For each \(p\mid d\), select
\[
 b_p\in\{b_1,b_2,b_1+b_2\}
 \quad\text{with}\quad
 v_p(N(b_p))=v_p(N(B)).
\]
This always exists. An invertible ideal is principal over the semilocal algebra \(\mathcal O\otimes\mathbb Z_p\), or directly take the product of uniformizers in its one or two DVR components with the required valuations. Relative to a local generator, \(b_1,b_2\) give a \(\mathbb Z_p\)-basis. In the inert residue field or ramified local residue algebra, the nonunits lie in at most one proper line in the two-dimensional \(\mathbb F_p\)-space, and in the split algebra they lie on exactly two proper lines. The coefficient directions \((1,0),(0,1),(1,1)\) are distinct even over \(\mathbb F_2\), so at least one gives a unit. Its norm is a p-unit relative to a local generator, proving the valuation criterion. Thus no algorithm for finding a local uniformizer, no splitting-dependent witness search and no factoring of denominators is required; test three exact integer norms and their p-valuations.

Put \(K_p=R b_p^e\), \(V=z/b_p\). In the maximal integral basis \(1,\omega\), both \(K_p\) and \(V\) now have \(p\)-integral rational coefficients, i.e. reduced denominators prime to \(p\). Indeed \(R B^e=T\) as fractional principal multiplier times ideal; locally \(b_p\) generates \(B\), so \(K_p\in T\otimes\mathbb Z_p\subseteq\mathcal O\otimes\mathbb Z_p\). Division by \(b_p\) takes the coordinates of \(z\) in \(B\)'s basis to the maximal integral basis by an invertible \(\mathbb Z_p\)-matrix. After the early gcd test its norm \(N(K_p)\) is a p-unit, because its p-valuation is \(v_p(N(T))\); any candidate \(V\) also has p-unit norm. Consequently its coordinates cannot both vanish mod p. All reductions of rational coefficients modulo powers of p use exact inverses of unit denominators, and no large bad prime appears merely because \(B\) had large norm or \(R\) had some denominator.

Let \(\tau=\operatorname{Tr}(\omega)\), \(n_\omega=N(\omega)\). Use disjoint unit charts \(x+\omega\) (second coordinate a unit) or \(1+x\omega\) (first a unit, \(x\equiv0\bmod p\)). Let \(G+F\omega\) be \(K_p\) times the \(e\)-th power of the normalized chart element and \(J\) be its norm. The identities \(\bar\omega=\tau-\omega,\ \omega^2=\tau\omega-n_\omega\) give
\[
 J F'(x)=
  \begin{cases}
    e(xF-G),& x+\omega,\\
    e(G+(\tau+x n_\omega)F),&1+x\omega.
  \end{cases}
\]
Here \(F,G\) are the coordinate polynomials, and \(J\) is the norm of the chart element (not the norm including \(K_p\)). Require \(J\) a unit, and let \(p^a\parallel d\). The actual coefficient along \(\omega\) in \(w\) is \(d\) or \(2d\), depending on whether \(\omega=\sigma\) or \((1+\sigma)/2\). Therefore use \(F\equiv0\bmod p^h\) with \(h=a\) or \(h=a+v_p(2)\), respectively; chart coordinate scaling is a unit. At any retained root mod p, the norm of \(G+F\omega\) is a unit, and thus \(G\) is a unit. Hence \(v_p(F')=v_p(e)=v\) exactly. For good primes \(p\nmid e\) the chart polynomial is not identically zero modulo p: the leading/adjacent coefficients in the first chart are \(F_0,e(G_0+\tau F_0)\) for \(K_p=G_0+F_0\omega\); the constant/linear coefficients in the second chart are the same pair. If \(F_0\) vanishes, the unit norm ensures \(G_0\not\equiv0\bmod p\). This works even for p ramified or p=2. Use the fixed-degree Las Vegas root-only finite-field splitting routine and simple Hensel lifting. For \(p\mid e\), a fixed finite set, enumerate roots modulo \(p^{\min(h,2v+1)}\) and use the divided Taylor lift: when \(h>2v+1\), each retained ball is exactly one slope condition modulo \(p^{h-v}\), as in the previous singular-prime proof. No modulus search scales with \(A\). The number of choices is \(O_k(1)\) independently of p, because p is bounded in the singular case, and the chart polynomial has bounded degree in the ordinary case.

Each retained slope gives one primitive linear congruence on the coordinates in \(1,\omega\), after forgetting the chart inequalities. The p-invertible coordinates \(z/b_p\) carry this to a primitive linear congruence on \(z\)'s coefficients in \(b_1,b_2\). Intersecting these congruences over p gives a coefficient lattice of index \(m\ge d/e\), since the total possible loss is at most \(\prod_{p\mid e}p^{v_p(e)}=e\). There are \(d^{o(1)}\) compatible products of local choices; one can enumerate even the empty/colliding branches without affecting the exponent.

## 3. Weighted line bound and exact final checks

The lattice in the physical complex embedding has determinant \(m N(B)\sqrt{|\Delta_K|}/2\), hence order \(m N(B)\sqrt A\). Exact weighted Gauss reduction in each rank-two lattice gives a basis vector of physical length \(O(\sqrt{\det})\). In a disk of radius \(\sqrt{N(B)L}\), the integer transverse line parameter therefore has \(O(1+\sqrt L/(A^{1/4}\sqrt d))\) possible values. This cancellation of \(N(B)\) is exact up to absolute constants. The polynomial giving the required imaginary coordinate on any such line is not identically zero after subtracting the positive \(d\): the homogeneous imaginary form has \(e\) distinct real linear factors, so on a line not through the origin at most one factor becomes constant, and on a line through the origin the restriction is a monomial or zero. The polynomial degree and arithmetic dimension are fixed. Exact isolate integer roots, compute \(Rz^e\), verify the positive integral real coordinate, exact imaginary coordinate \(d\) in the \(1,\sigma\) basis, gcd, both norm bounds, and rational exceptional valuations. The modulus lattice may contain extraneous points, but these checks make correctness unconditional. Passing candidates minimize \(g t_0\). Per fixed tuple the expected cost is at most
\[
 X^{o(1)}\min\{\sqrt A,L\}\left(1+\frac{\sqrt L}{A^{1/4}\sqrt d}\right).
\]
The root algorithm never guesses an answer; its randomized finite-field factoring and integer factoring affect only running time.

## 4. Optimize the dyadic boxes

Use dyadic boxes for the other ideal norms, \(U_j=X^{u_j}\) to constant multiplicative precision. Product norm count is \(X^{o(1)}\prod U_j\), and \(L=X^l\) with \(u_j\le l\) and \(el+\sum j u_j\le1\) up to \(O_k(1/\log X)\). Bounding \(d\ge1\), set \(a=\log A/\log X\le\delta\). The exponents beyond \(\sum u_j\) are \(\min(a/2,l)\) and \(\min(a/2,l)+l/2-a/4\). Uniformly over \(a\in[0,\delta]\), both are bounded by \(\min(l,l/2+\delta/4)\): before \(a=2l\) the second term rises as \(l/2+a/4\), thereafter falls as \(3l/2-a/4\), and the first is no larger than this maximum. Polylogarithmically many boxes and \(X^{o(1)}\) branches prove the claimed time formula.

The total ideal count bound \(\sum u_j+l\le1/k\) has exactly one maximizing profile \(e=k,\ u_j=0,\ l=1/k\), since the exponent \(k\) occurs in exactly one factor. At that profile the new objective loses strictly when \(\delta<2/k\); compactness gives a uniform strict gap. This is a comparison with the direct enumeration of the positive \(k\)-full norms in \(\widetilde O(X^{1/k})\), itself obtained by the usual rational \(k,\ldots,2k-1\) decomposition and convergence of the inner \(\sum n^{-j/k}\) for \(j>k\).

The maximizing e can always be chosen equal to k. If e>k in any feasible profile, exchange the weights e and k attached to \(l,u_k\). The objective is unchanged, and the budget drops by \((e-k)(l-u_k)\ge0\). With \(e=k\) fixed and l prescribed, fill the \(u_j\) greedily in increasing j, since all have equal value per unit \(u_j\) in the objective. Thus the LP can be computed exactly by evaluating at \(l_s=2/[s(2k+s-1)]\), \(1\le s\le k\), and also \(l=\delta/2\) if it is in the range \([l_k,l_1]\). Below \(l_k\) the greedy coordinates all equal l and the objective increases; the other listed breakpoints and the kink of the minimum capture all possibilities.

For \(k=3\) this leaves \(e=3\) and fixed weights 4,5. At a prescribed l, the maximum of \(u+v\) is \(1/5-2l/5\) on \([1/12,1/7]\) and \(1/4-3l/4\) on \([1/7,1/3]\). After adding \(\min(l,l/2+\delta/4)\), the maximum is \(3/14+\delta/4\) for \(\delta\le2/7\), or \(1/4+\delta/8\) for \(2/7\le\delta\le2/3\). For \(\delta\ge2/3\) the extra term reaches l at the maximizing profile \(l=1/3,u=v=0\), giving \(1/3\).


## Independent exact controls and related scope

The companion control used 13 fields. It checked 1,552 local generator/basis cases across 896 split, 192 ramified and 464 inert instances; the third basis direction was required by the tested order in 146 cases, including the deliberate split \(p=2\) maximal half-basis example. Its 408 joined CRT and weighted-line rows include 296 half-basis cases, 108 rows using that third choice, 816 local-prime rows, 2,252 literal normalized roots and 278 high-precision singular lifts. It also matched 924 streamed ideals against 27,040 independent HNF closure candidates in 650 norm/field cases, and replayed the displayed cubefull LP exactly by rational vertex enumeration for 100 values of \(\delta\), including both breakpoints. The controls do not benchmark a complete asymptotic implementation.

[Wongcharoenbhorn–Meemark](https://arxiv.org/abs/2405.06968) study counting square-full values of a fixed admissible quadratic polynomial, with constants allowed to depend on that polynomial. The question here is exact finite search with a supplied coefficient and ordinate and an explicit uniform bit-time bound. This reference and the norm/Thue comparisons in the fixed-field note distinguish scopes; they are not a priority search proving no other algorithm.

Run `python uniform_coefficient_control.py` to replay these checks.
