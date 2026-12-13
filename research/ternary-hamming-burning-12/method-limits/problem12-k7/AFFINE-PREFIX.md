# Every affine initial triple passes the k=7 simultaneous-band test

Let the first three centers in Tokushige's stronger ternary problem be \(u_1,u_2,u_3\in\mathbb F_3^{22}\), and let all later centers be arbitrary. If
\[
u_3-u_1 = a\mathbf{1}+\epsilon(u_2-u_1),\qquad a\in\mathbb F_3,\quad
\epsilon\in\{1,-1\},
\]
then there exists a word satisfying every band. This includes the explicit negative-pair obstruction to the unconditioned three-band budget in METHOD-LIMIT.md. It does not resolve arbitrary initial triples or claim a Lean proof.

Subtract \(u_1\) coordinatewise from the word and centers. Adding a constant to an individual center just rotates its three difference counts. Common negation also permutes the counts. Adding a constant to \(u_2-u_1\) and the corresponding signed constant to \(u_3-u_1\), and common negation, realize every permutation of the three class sizes. Thus for each sign we need only the 52 nondecreasing triples of nonnegative integers summing to 22. The submitted witness fixes the word's three letter counts on each class of the normalized second center. The three initial bands are checked exactly on this entire Cartesian product.

For each class, each possible center histogram, and each possible match count, a 3-by-3 contingency table gives the exact number of tested words. The independent verifier counts in the transposed direction and converts by a double count. Convolution gives the distribution of the number \(J\) of matches for a full center. Since a difference-symbol count is the match count against some shifted center, a band violation at position \(i\) has size at most three times the largest possible number with \(J<8-i\) or \(J>7+i\). We sum over \(4\le i\le14\); all later constraints are vacuous.

In exact mode, compute each scalar maximum separately over all convolutions, permitting a different center at every position. In envelope mode, take independent upper-tail envelopes for matches and nonmatches on each class and convolve their dominating distributions. Stochastic dominance of independent sums ensures the resulting bound is safe. Every upper bound on the sum of the later bad sets is strictly below the witness mass. In particular the balanced negative prefix admits a slice of mass 24,696,000 and bad-set budget 9,751,110.

The independent replay verifies all 104 sign/profile rows: 72 envelope and 32 exact. Run:

    node verify-affine.js AFFINE-CERT.tsv

The bounded exact certificate is arithmetic/computer-assisted, not the full Problem 12 at \(k=7\).
