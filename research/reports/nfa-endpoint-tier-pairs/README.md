# Direct binary NFAs with every reciprocal-step exponent

For each integer $t\ge2$ there is a single-start, epsilon-free ordinary binary NFA with $2t(t-1)+1$ reachable states and the following properties:

- The maximum number of accepting runs on a word of length $n$ is exactly $\binom n2$.
- Every binary word of length at least $2t-2$ is accepted, and $1^{2t-3}$ is rejected.
- The minimum at exact length $n$ is asymptotic to $t\,2^{-1/t}n^{1+1/t}$.

In particular, a 25-state machine gives exponent $5/4$ and accepts every binary word of length at least six. This exponent is not in either of the two families of the earlier [positive-padding construction](../nfa-nested-minimum-exponents/). This does not characterize the full set of possible minimum exponents. A separate [10-state construction](SEPARATOR10.md) gives the same exponent with a two-term asymptotic, and an extension has arbitrarily large leading constant at that fixed exponent.

## Exact finite automaton and counting rule

Use the greedy complete binary prefix code $0,10,110,\ldots,1^{t-2}0,1^{t-1}$, ranked bottom to top. Ignore a terminal incomplete all-ones prefix, of length at most $t-2$. Count an ordered-by-position pair of completed tokens if **no interior token is strictly above both endpoints**. Equivalently the larger endpoint rank is at least the maximum interior rank. The endpoints need not have the same rank.

An unmarked deterministic parser may either skip or mark any completed token. After marking rank $r$, stay in a mode indexed by $r$ as long as no higher token has been skipped. In that mode any next completed token may be chosen as the second mark; skipping a token above $r$ enters a blocked mode indexed by that token's rank. In blocked mode indexed by $h$, the second mark is permitted at rank at least $h$, while a skip updates $h$ by taking the maximum. On choosing the second mark enter the unique final sink with one loop on each bit. This is ordinary nondeterminism: the skip and mark targets are distinct, and among accepted paths the choice times uniquely identify the counted pair. The parser has $t-1$ pending-prefix phases, with one unmarked mode, $t$ unblocked modes, and $t-1$ blocked modes. Every such mode and every phase is reached by an appropriate marking and finite token prefix, and the sink is reachable.

The two endpoints of a counted pair are associated with distinct binary positions (their completion bits). Hence the score is at most $\binom n2$; the word $0^n$ attains it. A highest completed token gives an eligible pair with any other completed token. A word with at most one completed token has length at most $(t-1)+(t-2)=2t-3$, and the string of that many ones has exactly one. This proves the acceptance threshold.

## Exact recurrence and the sharp unweighted exponent

In a token word of length $N$ with $K$ highest tokens, the other tokens fall into $K+1$ gaps. Every pair which contains a highest token is counted. No pair of lower tokens across distinct gaps is counted, and within each gap the same rule applies. The exact score is thus
$$
 K(N-K)+\binom K2+\sum_{b=1}^{K+1}F_{t-1}(w_b).
$$
Conversely any choice of lower words can be arranged in these gaps. Write $f_t(N)$ for the minimum over token words of length $N$. At one tier $f_1(N)=\binom N2\sim N^2/2$.

Inductively let $f_{t-1}(s)\sim C s^\alpha$, where $\alpha=1+1/(t-1)$ and $C=(t-1)2^{-1/(t-1)}$. Choosing $K$ proportional to $N^{(\alpha-1)/\alpha}$ and balancing the gap sizes proves the trial upper bound $O(N^{2-1/\alpha})$. At a minimizer, $\binom K2$ implies $K=o(N)$, and then $K(N-K)$ implies $K=O(N^{(\alpha-1)/\alpha})$. Given any $\epsilon\in(0,C)$ choose $S$ so $f_{t-1}(s)\ge(C-\epsilon)(s-S)_+^\alpha$ for all $s\ge0$. By convexity across the gaps their combined cost is at least
$$
 (C-\epsilon)\frac{(N-K-(K+1)S)_+^\alpha}{(K+1)^{\alpha-1}}
 =(1-o(1))(C-\epsilon)\frac{N^\alpha}{(K+1)^{\alpha-1}} .
$$
The cross term is $NK(1-o(1))$. Replacing $K$ by $K+1$ in that term costs at most $O(N)$, negligible after normalization. Set $\kappa=(K+1)/N^{(\alpha-1)/\alpha}$. The lower coefficient is at least the minimum of $\kappa+(C-\epsilon)\kappa^{1-\alpha}$ on $\kappa>0$, up to a factor tending to one. Sending $\epsilon$ to zero and differentiating gives the minimum at $\kappa=(C(\alpha-1))^{1/\alpha}$. Rounding this choice for the upper bound and taking balanced integer gap lengths produces the same coefficient. The resulting exponent is $2-1/\alpha=1+1/t$ and the coefficient is $t\,2^{-1/t}$.

## Actual weighted binary lengths

More generally give the ranks arbitrary fixed positive integer weights, with bottom rank of weight one. They need not be the canonical prefix lengths of their own depth. This generality matters because a lower gap keeps its original token widths. Induct to get the same upper coefficient at every sufficiently large exact weighted length $n$: choose $K$ as above with $n$ in place of $N$, pay for the $K$ highest tokens, and divide the remaining weighted length nearly equally among the lower gaps. Each gap length is feasible since there is a weight-one token, and each grows without bound. The upper cross contribution is at most $Kn$ because the number of completed tokens is at most $n$.

For the reverse direction take a minimizing binary word. Removing all bottom tokens preserves strict-interior eligibility among the survivors: neither a removed token nor its position could block their comparison. If their count is $m$, they contribute at least $f_{t-1}(m)$. The upper bound $O(n^{1+1/t})$ and the greater exponent $1+1/(t-1)$ imply $m=o(n)$. Their weighted widths differ from one by at most a fixed constant, and the incomplete suffix has bounded length, so the total count of completed tokens is $n-o(n)$. The unweighted lower bound then matches the weighted upper coefficient.

## Verification and scope

The finite parser and pair scorer were replayed on every binary word through length 14 for depths $2$ through $6$ (163,835 words): literal paths, a separate pair scorer and the recurrence agree exactly. The replay also verifies 82,199 small token words against a separate exact dynamic program and evaluates integer minima through 240 tokens. Slow agreement with leading constants at that finite cutoff is not the asymptotic proof. The proof above is for the exact score and all sufficiently large lengths, not an extrapolation from this replay.

The literal 25-state automaton’s reachability and exact acceptance threshold, and its exact maximum $\binom n2$ (attained on all-zero input), are checked in Lean. Run `bash verify.sh` from a checkout with its pinned dependencies built. A separate Python replay compares an uncompressed threshold-state implementation with directly enumerated pairs and the recurrence on 131,071 depth-four words and 16,383 more words at each of depths 2, 3, 5 and 6. The sharp asymptotic and the general depth family are written, not end-to-end formally verified. This result claims no first-publication priority.
