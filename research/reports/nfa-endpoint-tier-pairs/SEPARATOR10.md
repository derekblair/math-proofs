# Ten binary states, exponent 5/4, and unbounded leading constants

An ordinary binary NFA with 10 reachable states, one start, one accept, and no epsilon transitions has exact maximum accepting-run count `binom(n,2)` and minimum
$$
 M(n)=2^{3/4}n^{5/4}-\tfrac{15}{4}n+O(n^{3/4}).
$$
It accepts all words of length at least six but rejects `01001`. This improves on the 25-state example in this PR for the exponent, not for the leading coefficient. It does not give a state-minimality theorem.

## Machine and exact finite minimum

Parse the maximal complete prefix into tokens `a=0, b=10, c=11`. Ignore a possible last incomplete `1`. An accepting path chooses exactly one of the following disjoint kinds of token-position pairs:

1. Two a's with only a's between them.
2. Two b's with no c between them.
3. Any pair with at least one c endpoint.

The six token-boundary states are scan, a-wait, b-wait, c-wait, non-c-wait, and an absorbing final state. Scan skips any token or chooses the appropriate waiting modes, using **both** the appropriate same-symbol mode and the non-c-wait mode for a or b. The a-wait mode continues only on a and can finish on a. The b-wait mode continues on a or b and can finish only on b. The c-wait mode can continue or finish on anything. The non-c-wait mode continues on anything and can finish only on c. The four extra states remember an initial 1 in scan, b-wait, c-wait and non-c-wait. The a-wait does not need a continuation on 1; final loops on either bit. The accepted pair determines all choices including the correct waiting mode, so there are no multiple runs for the same pair. All-zero input attains the binomial bound. The table in [Separator10.lean](Separator10.lean) is the literal bit machine.

Write X, B, C for the counts of a, b, c, and let D=C+1 and S=B+D. The c's give D blocks; the b's give a total of S a-runs, counting empty runs. Write $P(x,s)$ for the minimum of $\sum_i\binom{x_i}{2}$ over s nonnegative integers summing to x. If $x=sq+v$, it equals $s\binom{q}{2}+vq$, since transferring one unit from a larger part to a part smaller by at least two strictly improves the score. In particular
$$
 \tfrac{x^2}{2s}-\tfrac{x}{2}\le P(x,s)\le \tfrac{x^2}{2s}-\tfrac{x}{2}+\tfrac{s}{8}.
$$
For fixed B,C at bit length n with possible residual $r\in\{0,1\}$, put $N=n-r+2$, so $X=N-2S$. The exact minimum for these values is
$$
 P(X,S)+P(B,D)+C(X+B)+\binom{C}{2}.         \tag{1}
$$
The two balanced partitions can be realized independently: arrange b's among the c-blocks first, then assign a's to the resulting S runs. Minimize (1) over $D\ge 1,S\ge D,2S\le N$ and valid r. The repeatable exact replay compares this formula to every bit word through length 16 and then evaluates it at larger lengths.

## Proof of the two-term asymptotic

Using the lower bounds for P, the exact score is at least
$$
 \Phi(N,S,D)=\frac{N^2}{2S}+\frac{S^2}{2D}+D(N-S)
 -\frac{7}{2}N+\frac{5}{2}S-\frac{D^2-D-2}{2}.       \tag{2}
$$
It is at most (2) plus $(S+D)/8$ when partitions are balanced. For a trial word take $r=0$, $D=\lfloor 2^{-5/4}n^{1/4}\rfloor$, $d=\lfloor 2^{1/2}n^{1/2}\rfloor$, and $S=Dd$; these are feasible once n is large. Put $D_* = 2^{-5/4}n^{1/4}$, $S_* = 2^{-3/4}n^{3/4}$, $u=D/D_*$, $v=S/S_*$. Then the three leading terms $n^2/(2S)+S^2/(2D)+Dn$ are $2^{-5/4} n^{5/4}(2/v+v^2/u+u)$. The exact identity
$$
 2/v+v^2/u+u = 4+(v-u)^2/u+2(v-1)^2/v
$$
and $u,v=1+O(n^{-1/4})$ give $2^{3/4}n^{5/4}+O(n^{3/4})$. Moreover $DS=n/4+O(n^{3/4})$. All terms in (2) besides these and $-7N/2$ differ from zero by $O(n^{3/4})$, including replacing N by n in the three leading terms, and rounding the two partitions. This is the desired upper bound.

At a minimizing word the trial bound gives cost $O(n^{5/4})$. There are $m=X+B+C\ge (n-1)/2$ completed tokens, and the c-pairs alone contribute $C(m-C)+\binom{C}{2}\ge C(m-1)/2$. Hence $D=O(n^{1/4})$. The b-pairs alone give $B^2/(2D)-B/2$, giving $S=O(n^{3/4})$; the a-pairs then give $S=\Omega(n^{3/4})$ because $X=n-O(n^{3/4})$. AM-GM in the D terms of (2) yields
$$
 \frac{N^2}{2S}+\frac{S^2}{2D}+D(N-S)
 \ge \frac{N^2}{2S}+\sqrt{2}\,S\sqrt{N-S}.
$$
Set $\tau=2^{-3/4}N^{-1/4}$ and $v=S/(2^{-3/4}N^{3/4})$. On the compact positive v-range just established, Taylor expansion with uniform remainder gives
$$
 2/v+2v\sqrt{1-\tau v}=4+2(v-1)^2/v-\tau v^2+O(\tau^2)
 \ge 4-\tau-O(\tau^2).
$$
For the last inequality, write $-\tau v^2=-\tau-\tau(v+1)(v-1)$ and complete the square using the bounded v-range. Multiplication by $2^{-5/4}N^{5/4}$ yields leading coefficient $2^{3/4}$ and linear term $-N/4$, up to $O(N^{3/4})$. In (2) the remaining nonnegligible linear term is $-7N/2$. Since $N=n+O(1)$, this proves the matching lower bound.

## Fixed-state extensions with arbitrarily large coefficient

Fix $h\ge 1$. Enlarge pair type 1: let two a's be paired when fewer than h b's and no c are between them. The other pair types are unchanged. An a-wait now records the number of b's seen (0 through h−1), with h−1 new pending-1 phases. This gives $10+2(h-1)$ states. It still counts a subset of positional pairs, and reaches the quadratic maximum on all zeros. For sufficiently long words it remains positive, since it includes the h=1 rule. Its minimum satisfies
$$
 M_h(n)\sim 2^{3/4}\sqrt h\,n^{5/4}.        \tag{3}
$$

For the proof, let the j-th c-block contain $d_j$ a-runs, so $d_j\ge 1$, $\sum_j d_j=S$, and its b-count is $d_j-1$. Partition its runs into consecutive groups of at most h runs, taking h until the last one. Any two a's in a group meet the enlarged condition. Therefore with $T=\sum_j\lceil d_j/h\rceil$, the a-term is at least $P(X,T)$. This is *attainable*: put all a's assigned to a group in its first run. Consecutive occupied groups then have h b's between those designated runs, and no extra a-pairs arise. This identifies the exact a-term, including the possibility of systematically empty runs; treating near-neighbor cross terms as if every run were equally loaded would give the wrong factor.

For an upper bound choose $D\sim \sqrt h\,2^{-5/4}n^{1/4}$, all $d_j\sim 2^{1/2}n^{1/2}$ equal, and $X=N-2S$. It follows from $T=S/h+O(D)$, (1)'s b- and c-terms, and the bounds for P that the cost is asymptotic to
$$
 \frac{h n^2}{2S}+\frac{S^2}{2D}+Dn
 \quad\text{at those choices, i.e.}\quad 2^{3/4}\sqrt h\,n^{5/4}.
$$
For a minimizing word the upper bound again gives $D=O(n^{1/4})$ and $S=O(n^{3/4})$; using $P(X,T)$ and $T\le S/h+D$ gives $S=\Omega(n^{3/4})$. Thus $T\sim S/h$ and $X\sim n$. The sum of the three exact components is bounded below by
$$
 (1-o(1))\left(\frac{h n^2}{2S}+\frac{S^2}{2D}+Dn\right)
 \ge (1-o(1))\left(\frac{h n^2}{2S}+\sqrt{2}\,S\sqrt n\right)
 \ge (1-o(1))\,2^{3/4}\sqrt h\,n^{5/4}.
$$
The first lower bound uses the fact that the b and c lower-order subtraction terms are (O(n)) uniformly in these ranges. Both following inequalities are AM-GM. This proves (3). In particular, there is no universal upper bound on the coefficient of $n^{5/4}$ across these quadratic-maximum NFAs.

## Verification and provenance

Interactive Gemini 4 Neon XHigh proposed the three-token split independently of the 25-state result, from a public problem statement. The bit table, two-term derivation, and exact-minimum replay were independently reconstructed here. The variable-h coefficient uses a separate grouped-run argument that corrects the initial peer estimate. We checked the neighboring ambiguity literature, including [Li, Paul, Schewe and Tang’s invited survey](https://drops.dagstuhl.de/storage/00lipics/lipics-vol391-concur2026/html/LIPIcs.CONCUR.2026.3/LIPIcs.CONCUR.2026.3.html) and [Stronger bounds on the degree of ambiguity of finite automata](https://arxiv.org/abs/2610.08525); they address conventional maximum-based ambiguity, not this exact-length minimum calculation. No claim of first-publication priority or state optimality is made.

Lean checks the literal ten-state automaton against the token update on every parsed word, the quadratic maximum on every bit length, reachability of all ten states, and the exact cofinite threshold. The two-term expansion and variable-h family are written proofs, not Lean theorems.
