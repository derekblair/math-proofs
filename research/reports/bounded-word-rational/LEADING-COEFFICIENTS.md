# Leading coefficients for minimum NFA ambiguity at rational stretched exponents

Fix integers 1≤p<r and α=p/r. Let A be a fixed nonnegative integer matrix with a strictly positive right eigenvector v and eigenvalue λ>1. For any positive rational z there is a single-initial-state binary ε-free NFA, without parallel transitions, accepting some word at every sufficiently large length n, with least positive accepting-run count F(n) satisfying

    log₂ F(n) = z log₂(λ) n^α + O(n^((p−1)/r) log n).

The family includes every positive rational coefficient (A=[2]), log₂ of the golden ratio (Fibonacci matrix), and all positive rational multiples of log₂ of a Perron number. The latter specialization uses [Lind’s Perron matrix realization theorem](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/entropies-of-topological-markov-shifts-and-a-related-class-of-algebraic-integers/3445712171510E3FF3A2C9543E995252). This extends the rational-exponent construction in [draft PR #206](https://github.com/derekblair/math-proofs/blob/0c0b30a998460a3a4f0cdb7dfc07194cf04070a6/research/reports/bounded-word-rational/README.md). It is a realization theorem with no priority or converse claim.

## Replace a scalar score by a matrix

In the [tree evaluator](README.md) replace its terminal score 2 by an indeterminate x. Every encoded input w has a polynomial P_w with nonnegative integer coefficients, since the scoring operations are sums and products. The unselected unscored portions have score 1. On malformed inputs the polynomial is zero.

The same regular control realizes the matrix P_w(A). Replace every terminal scoring event by matrix A and every unscored operation by the identity. A terminal event always scores a nonempty fragment. Put A on a fresh entry ε-edge for that fragment, then consume the fragment unambiguously while retaining the matrix-state index. This preserves the ε-acyclicity of the original explicitly nonnullable repeated fragments. Induct through concatenation, alternatives, and nonnullable repetitions. Concatenation multiplies matrices in order, alternatives sum, and summing over the unique parse projections gives exactly P_w(A). The underlying syntax control and its parse remain unchanged; positivity of accepted counts follows from the eigenvector comparison below.

For a concrete finite-state implementation, augment control states with a matrix index. A transition with matrix entry M_ij has ordinary integer weight M_ij between those product states. Use the all-ones initial and final vectors on the matrix index. The weighted construction has acyclic ε transitions, inherited from the original control, so sum their finite closures. Any final multiplicity can move to the last consuming letter and a fresh terminal sink. Accept no empty word. Use a single initial state whose first consuming arcs aggregate the initial vector and first-letter weights. Replace a target by enough copies to realize all incoming multiplicities. Every copy retains identical outgoing behavior and acceptance status. This gives ordinary success paths counted by

    Q_w = 1ᵀ P_w(A) 1.

The binary prefix-code implementation is unchanged. It preserves the same matrix-index transition count by choosing weighted successors at codeword completion, and codeword parsing is unique.

## Transfer the scalar asymptotics uniformly

Since v>0 choose constants c,C>0 with c v≤1≤C v entrywise. The matrix A and each of its powers preserve inequalities. Therefore for all t≥0,

    c (1ᵀv) λ^t ≤ 1ᵀ A^t 1 ≤ C (1ᵀv) λ^t.

Nonnegative coefficients make the same two fixed constants compare Q_w and P_w(λ) for every word, even when the degree of P_w grows. For positive words the two logarithms differ by O(1), uniformly. Their minima at each supported length differ by O(1) as well.

The draft's projection lower bound at scalar x=λ becomes C_S≥λ^(A_S) with exactly the same retained-leaf exponents. In its delimiter argument use M=(log₂ P_w(λ))/(log₂ λ) in place of the old log. The upper argument uses terminal log cost log₂ λ. All logarithms of child counts and the entropy step remain unchanged. Thus the scalar minimum has asymptotic

    log₂ F_A(n) = log₂(λ) n^(p/r) + O(n^((p−1)/r) log n).

## Rescale by any positive rational

Pre-replace A by A^j for an integer j≥1 to multiply the leading coefficient by j. To divide the input clock by L, encode each input bit as itself followed by L−1 zeroes. At the end allow between zero and L−1 further zeroes. For L=1 this is the identity. In general the number of complete code blocks at an accepted output length n is exactly floor(n/L); the leftover suffix is unambiguous, and every originally accepted word at that block count has one encoded word. A finite construction delays an original transition's nondeterministic completion until the block ends, and at each accepting block boundary it may instead enter a separate deterministic chain of 1 to L−1 terminal padding bits. The continuation inside that chain cannot begin a new block. At a fixed output length only the tail of length n mod L can succeed. Therefore the minimum is exactly the old minimum at floor(n/L).

For z=a/b in positive integers take j=a b^(p−1) and L=b^r. Then j L^(−p/r)=a/b. Clock rounding is a bounded argument shift and changes the leading term by O(n^(p/r−1)), smaller than the existing error. Tensor products of finitely many positive-eigenvector matrices multiply the eigenvalues and preserve strictly positive eigenvectors. By clearing denominators before the powers and tensor products, the leading coefficient can also be any finite positive rational linear combination of the allowed logarithms.

The original controls checked 2,200 symbolic projection polynomials against direct Fibonacci matrix evaluation and 38,862 timing-code round trips. An [independent literal replay](coefficient-replay.py) checks the combined compiler and clock on 3,024 valid words and 1,728 malformed cases. It uses four matrices (including a periodic irreducible matrix and a reducible positive-eigenvector matrix), constructs actual binary ε-free transition sets, and compares exact accepting counts with an independent tree evaluator. Run `python3 coefficient-replay.py` beside `rational.py`. The asymptotic argument is written mathematics, not an end-to-end Lean proof.
