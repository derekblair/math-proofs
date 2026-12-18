# Stretched-exponential minimum ambiguity, with the exact log correction

For every fixed integer r≥1 there is an ordinary binary epsilon-free nondeterministic finite automaton accepting some word of each sufficiently large length n, whose minimum positive accepting-run count F_r(n) satisfies

    log₂ F_r(n) = n^(1/r) + (r−1)/(2r)·log₂ n + O_r(1).

Thus the minimum positive ambiguity can be strictly between polynomial and exponential, with infinitely many different stretched-exponential orders. This is about the minimum over accepted words at each length; it does not alter the familiar maximum-ambiguity classification. It complements the [linear-or-constant lower-gap result](../README.md).

## A finite automaton with a tree-count formula

Use one symbol a and separators b₂,…,b_r. Define L₁=a⁺ and recursively L_j=(L_{j−1} b_j)⁺. Parse uniquely by splitting at b_j at the highest level, and recurse. Interpret a word in L_r as a rooted tree of depth r: an L_j node for j≥2 has arity its number of L_{j−1} children; an L₁ node has arity its number of a symbols. Give this word weight

    f(w) = sum over all parse nodes v of 2^arity(v).

Invalid words have weight zero. A finite nondeterministic automaton implements this exact weight. Number a as level 1 and b_j as level j. A legal word starts at level 1 and ends at level r; any token of level j≥2 must immediately follow level j−1, and a level-1 token may follow anything. These local conditions recognize L_r: after splitting at b_r each child starts at a and ends at b_{r−1}; apply the same argument inductively.

In addition to tracking this grammar, the automaton selects exactly one parse node. If the current symbol is a and the preceding symbol has level >j, or this is the start of the word, a branch may select the new L_j node starting here. Such a start is exactly one node boundary at each eligible level. When active at level j it doubles on each token of level j (including its first a if j=1), ignores smaller levels, and finishes the selection when it sees the first larger level. A root selection remains active through EOF. At EOF accept only if the grammar is complete and a node has been selected. A run selects the node at its first a, never again, and its factors multiply to 2^arity. Summing over selections gives exactly f(w).

Replace weighted edges by clones to produce an ordinary NFA: each state has two copies; a weight-one transition leads to one designated copy of its target, and a weight-two transition leads to both copies. Start at a single designated copy and use both copies of each final state. To encode in binary, use a→0 and b_j→1^(j−1)0. This is prefix-free. At each source implement the proper token prefixes with a private deterministic trie, with final-bit edges to the permitted target state copies. Prefix nodes do not accept and no partial or invalid coding contributes a run. Thus the binary run count is exactly the same. The encoding assigns length one to a, which is important for the leading constant. All binary lengths at least 1+2+⋯+r occur by using one child at each internal level and extending the leaf.

## Exact two-term asymptotics

Fix r and let n be binary length, with t=n^(1/r). Let N_i be the number of nodes at depth i for 1≤i≤r, so N₁=1, and let N_{r+1} count the a symbols. Put a_i=N_{i+1}/N_i for 1≤i≤r; these are the average arities at each level. The length identity is

    n = N_{r+1} + sum_{i=2}^r (r−i+2) N_i.

Indeed every nonroot node has one trailing separator of the parent level, while the leaf's a symbols have binary length one. The analogous formula for the original alphabet has coefficient one on each N_i.

**Lower bound.** Let L=log₂ f(w). By convexity of 2^x, the weight contributed by level i is at least N_i·2^a_i, so L≥a_i+log₂ N_i. If L≥t+C_r log₂ t for a fixed sufficiently large C_r, the desired lower bound already holds. Otherwise every a_i≤t+O_r(log t). The separator overhead is O_r(t^(r−1)), using the products N_i=a₁⋯a_{i−1}. Hence the product of the r average arities equals N_{r+1}≥t^r−O_r(t^(r−1)). Combining this with the upper bounds on the other factors yields a_i=t+O_r(log t) for each i, and therefore log₂ N_i=(i−1)log₂ t+o_r(1). AM–GM gives sum_i a_i≥r·N_{r+1}^(1/r)≥rt−O_r(1). Summing the r convexity inequalities now gives

    L ≥ t + (r−1)/2·log₂ t − O_r(1).

**Upper bound.** For i=1,…,r write s_i=(r+1)/2−i, so sum_i s_i=0. At levels i<r use integer arities k_i=floor(t+s_i log₂ t), uniform at each level. Take t large enough that these are positive. Their product P is the number of leaves, and

    n/P = t − (sum_{i<r}s_i)·log₂ t + O_r(1)
        = t + s_r·log₂ t + O_r(1).

The separator overhead divided by P is bounded by a constant depending only on r. Distribute the remaining a symbols as evenly as possible among the P leaves. This hits the exact prescribed binary length n, and every leaf arity is t+s_r log₂ t+O_r(1). At level i the number of nodes is O_r(t^(i−1)), and the weight of each is at most O_r(2^t t^s_i). Thus every one of the r levels has total weight at most O_r(2^t t^((r−1)/2)). This proves the upper bound, and log₂ t=(log₂ n)/r gives the stated asymptotic. For r=1 the count is directly 2^n.

## Verification and boundary

`python3 stretch.py` compares the generated weighted and literal 0/1 binary automata to an independent recursive parse. It includes exact encoded lengths, invalid word patterns and truncated codes. `lake env lean StretchCountArithmetic.lean` checks the level-count inequality and its weighted sum; the automaton proof and asymptotics are written, not fully machine formalized.

The [2026 survey on restricted nondeterminism](https://drops.dagstuhl.de/storage/00lipics/lipics-vol391-concur2026/html/LIPIcs.CONCUR.2026.3/LIPIcs.CONCUR.2026.3.html) and [recent ambiguity bounds](https://arxiv.org/abs/2610.08525) concern maximum ambiguity. Indexed searches did not locate this exact lower-envelope construction; direct Google result pages were unavailable. No priority is asserted, and this is not a classification of all possible intermediate rates.

A closer connection is [Colcombet–Daviaud–Zuleger, FCT 2017](https://www.irif.fr/~colcombe/Publications/FCT17-colcombet-daviaud-zuleger.pdf): their two-variable example uses the maximum of the separator count and longest leaf block in a max-plus size-change abstraction. That statistic is the tropical analogue of the r=2 arity maximum. Here the ordinary accepting-run count sums the exponentials of every node arity; the balanced logarithmic correction comes from this sum. `python3 independent-stretch.py` also checks a separate literal implementation and exact optimum dynamic program on 41,920 cases.
