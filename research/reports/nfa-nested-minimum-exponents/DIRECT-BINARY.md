# A direct binary family accepting all sufficiently long words

A second construction does not need fixed-width recoding, an added terminal chain, or a proper-language gate. It yields an ordinary single-initial-state binary NFA which accepts **every** sufficiently long word. For each depth $t\ge2$ its minimum at exact length $n$ is
$$
 \left[
 \frac{2^t-1}{2}\,
 2^{-((t-2)2^t+2)/(2^t-1)}+o(1)
 \right] n^{2^t/(2^t-1)}.
$$
At depth three this gives $(7/2^{17/7}+o(1))n^{8/7}$. The maximum count over words is at most $\binom n2$ at every length.

## Binary tokens and exact count

Greedily tokenize each binary word with the complete prefix code
$$
 0,\;10,\;110,\;\ldots,\;1^{t-2}0,\;1^{t-1}.
$$
These are listed from bottom to top tier. Ignore the final incomplete prefix of at most $t-2$ ones, if present. The bottom token has length one. A tier $j$ runs from top $j=1$ to bottom $j=t$. Two tokens form a counted pair if they are at the same tier and no higher-tier token occurs between them. Each completed token position belongs to only one tier, so all counted pairs inject into the $\binom n2$ pairs of binary positions.

For fixed $j$, the higher-tier tokens split the parsed word into $U_{j-1}$ cells, where $U_0=1$ and $U_j=1+\sum_{i\le j}T_i$ for total tier counts $T_i$. If $s_{j,b}$ counts tier-$j$ tokens in its cell $b$, the score is exactly
$$
 F(w)=\sum_{j=1}^t\sum_{b=1}^{U_{j-1}}\binom{s_{j,b}}2.
$$
The formula is an ordinary NFA run count. The initial parser reads tokens deterministically until a token is either skipped or selected as the first mark. In the latter case it enters the waiting parser for that token's tier. The waiting parser skips lower-tier tokens, skips or selects a same-tier token, and has no transition completing a higher-tier token. The selection of a second mark goes to a single final sink with loops on both bits. Thus the suffix, including any incomplete token, contributes exactly one continuation. There are no epsilon moves or parallel edges. Conversely each counted pair gives exactly one state path, with its two skip-to-mark choices fixed by the pair.

In general the unselected parser has $t-1$ phases. The waiting parser for tier $j$ only needs pending-prefix lengths below the length of that tier's token: any longer pending prefix would complete only at a forbidding higher tier, or not complete at all. Two top tiers each have $t-1$ waiting phases, followed by $t-2,t-3,\ldots,1$. With the single accepting sink, the constructed state count is $(t^2+3t-2)/2$.

For three tiers an explicit eight-state realization uses two initial-parser phases, two top waiting phases, two middle waiting phases, one bottom waiting state, and one final sink. The two phases are token boundary and one bit $1$ read. The bottom waiting state has no transition on $1$: either it starts a forbidding higher token or it is an unmatched terminal bit which cannot complete a pair. Its $0$ transitions are a waiting loop or a transition to the accepting sink.

If $F(w)=0$ then each $s_{j,b}\le1$, so $U_j\le2U_{j-1}$, hence $T_j\le2^{j-1}$. The exact largest zero-score length is $\sum_{j=1}^t \ell_j 2^{j-1}+(t-2)=2^{t+1}-5$: put one token in each available cell at each tier, then append the maximum incomplete suffix of ones. Thus every word of length at least $2^{t+1}-4$ is accepted. At depth three the bound is $2\cdot 1+2\cdot 2+4+1=11$. It is attained by the token sequence $0,10,0,11,0,10,0$ with one final unmatched $1$ appended.

## The minimum and its sharp constant

Write $W_j=U_j^2/U_{j-1}$. By Cauchy–Schwarz and the identity $T_j=U_j-U_{j-1}$,
$$
 2F(w)\ge\sum_j (T_j^2/U_{j-1}-T_j)=\sum_j W_j-O_t(n).
$$
For fixed counts $T_j$, within each layer distribute tokens among its existing cells as evenly as possible (sizes differ by at most one). Insert those tokens as boundaries for the next layer and continue. This simultaneously achieves $\sum_b s_{j,b}^2=T_j^2/U_{j-1}+O(U_{j-1})$ in every layer, so the lower approximation above is also an upper approximation with error $O_t(n)$ for the constructed words.

Put $a_j=2^{j-1}$, $A=2^t-1$, $\gamma=2^t/A$, and $B=\sum_j (j-1)2^{j-1}=(t-2)2^t+2$. The product $\prod_j W_j^{a_j}=U_t^{2^t}$ telescopes. Weighted AM–GM applied to $a_j$ copies of $W_j/a_j$ gives
$$
 \sum_j W_j\ge A\,2^{-B/A} U_t^\gamma.
$$
For the upper bound at exact length $n$, choose the real values $U_j$ from $U_0=1$ and $W_j=a_j 2^{-B/A}n^\gamma$. They make $U_t=n$ and grow as $U_j\asymp n^{\gamma(1-2^{-j})}$. Round the first $t-1$ values to nearby integers, maintaining their ordered differences for all large $n$. Set the bottom count to the exact residual binary length $T_t=n-\sum_{j<t}\ell_j T_j$, where $\ell_j$ is the length of a tier-$j$ token. This is positive and asymptotic to $n$, and the actual $U_t$ is also asymptotic to $n$. The simultaneous balanced construction gives score asymptotic to $A 2^{-B/A}n^\gamma/2$ and uses precisely $n$ bits.

For the reverse bound, take an exact-length minimizer. Its score is $O_t(n^\gamma)$ by the trial construction, so the Cauchy lower estimate implies each $W_j=O_t(n^\gamma)$ individually. Starting at $U_0=1$ gives $U_j=O_t(n^{\gamma(1-2^{-j})})$. For $j<t$ this is $o(n)$; the incomplete suffix has bounded length, so $T_t\sim U_t\sim n$. The weighted AM–GM bound then gives the matching lower coefficient since $\gamma>1$.

## Independent checks

The binary token idea came from an independent interactive Gemini Neon XHigh review of the public exponent question. The explicit path semantics, compact state count, and asymptotic proof above were checked separately. The replay verifies literal eight-state path counts against the combinatorial score on every binary word through length 17, including the last zero-count length. It also checks the independent literal transition construction at depths 2, 4 and 5 through lengths 13, 13 and 12, respectively. Run `python3 binary-depth-nfa.py`. `BinaryEightStates.lean` defines the actual 0–1 transitions and checks, in Lean's kernel, that every 12-bit word has a positive accepting-run count, that this persists at all larger lengths, and that `01001101001` has count zero at length 11. `BinaryEightBound.lean` independently checks the exact global bound $\binom n2$ on actual accepting-run counts by an inductive path-count budget. The binary-specific asymptotic and its leading constant are written proofs; the full exponent theorem in Lean is for the separate arbitrary-finite-alphabet construction. No priority claim is made.
