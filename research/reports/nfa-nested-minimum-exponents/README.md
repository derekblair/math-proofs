# Infinitely many minimum-growth exponents for quadratically ambiguous NFAs

For a fixed ordinary nondeterministic finite automaton let $f(n)$ be the smallest positive accepting-run count of an input of length $n$. A global $O(n^2)$ bound on all words does not restrict the exponent of $f$ to a finite list. For every $k\ge 0$ there is an ordinary binary NFA, accepting some word of every sufficiently large exact length, whose minimum satisfies
$$
 f_k(n)\sim c_k n^{2^{k+1}/(2^{k+1}-1)},\qquad c_k>0.
$$
In particular, $2,4/3,8/7,16/15,32/31,\ldots$ all occur. These are distinct and decrease to 1. The same construction applied to a $3/2$ base gives $6/5,12/11,24/23,\ldots$. This does not conflict with the [global half-degree gap](https://github.com/derekblair/math-proofs/pull/206): after the top exponent the displayed values all lie at or below $3/2$.

See also [the independent direct binary construction](DIRECT-BINARY.md): an eight-state single-start example attains exponent $8/7$ and accepts every word of length at least 12. Its generalization gives the full infinite family without intermediate recoding.

## Exact score-preserving construction

Let $A$ be the original NFA over a finite alphabet, with all $f_A(m)$ defined for $m$ sufficiently large. Add a fresh letter $\#$. Replace a word $a_1\cdots a_m$ by any inflated word
$$
 \#^{s_1}a_1\cdots\#^{s_m}a_m,\qquad s_i\ge1.
$$
The new NFA accepts exactly these inflations of words in $L(A)$, with **exact** run count
$$
 \operatorname{runs}_A(a_1\cdots a_m)+\sum_i s_i^2.
$$

Here are explicit ordinary NFA branches, joined by disjoint initial and final sets:

1. The base branch is $A$ with a single $\#$-loop at each state, intersected with the deterministic gate for $(\#^+\Sigma)^+$. The padding therefore contributes exactly one route along each base run.
2. The counting branch uses states $E,U_1,U_2,B$. They mean no mark, first label only, second label only, and both labels. On padding, allow $E\to E,U_1,U_2,B$, $U_i\to U_i,B$, and $B\to B$. The $E\to B$ edge chooses coincident marks. On an original letter allow only the self-loops at $E,B$. Start at $E$ and finish at $B$; passing a delimiter with only one mark is impossible. Thus runs are in bijection with two labeled marks in one padding block, with coincidence allowed. Intersect with **both** the structural gate and a deterministic automaton for the decoded base language, obtained by determinizing $A$ and ignoring padding. Without this latter gate, otherwise-rejected cheap skeletons could become positive and invalidate the minimum. The deterministic factors contribute exactly one route per marked pair.

Every labeled edge between given states occurs at most once. There are no epsilon moves. The maximum contribution of the counting branch is at most $n^2$. A global quadratic bound for $A$ is preserved.

At length $n$, if $m$ is an occupied base length and $1\le m\le n/2$, put $S=n-m=qm+r$ with $0\le r<m$. The exact optimum of the padding contribution is
$$
 Q(m,S)=(m-r)q^2+r(q+1)^2=S^2/m+r(1-r/m).
$$
Indeed if two positive sizes differ by at least two, moving a unit from the larger to the smaller strictly reduces their squared sum. The skeleton and padding optima can be chosen independently at fixed $m$. The exact new minimum is
$$
 \min_{1\le m\le\lfloor n/2\rfloor,\ f_A(m)>0}\bigl[f_A(m)+Q(m,n-m)\bigr].
$$

## Exponent and asymptotic constant

If $f_A(m)\sim c m^\alpha$, $c>0$, $\alpha>1$, put $\beta=2\alpha/(1+\alpha)$. The inflated minimum is asymptotic to
$$
 (1+\alpha)c^{1/(1+\alpha)}\alpha^{-\alpha/(1+\alpha)} n^\beta.
$$
For coefficient $b>0$ the continuous minimum of $b x^\alpha+n^2/x$ is attained at $x=(n^2/(b\alpha))^{1/(1+\alpha)}$ (differentiate, then compare signs on either side), and has the displayed value with $b$ replacing $c$.

For the upper bound, use the integer closest to that minimizer with $b=c$. It is asymptotic to the continuous choice and eventually lies between 1 and $n/2$. The correction from replacing $n^2/m$ by $(n-m)^2/m$ is $-2n+m$; the exact rounding surcharge of $Q$ is at most $m/4$. Both are $o(n^\beta)$.

For the lower bound, any bounded set of occupied $m$ has padding cost $\Omega(n^2)$ and cannot beat the trial upper bound for large $n$ because $\beta<2$. Given $\epsilon\in(0,c)$, for all sufficiently large occupied $m$, the score is at least $(c-\epsilon)m^\alpha+n^2/m-2n$. Take the continuous minimum with $b=c-\epsilon$, divide by $n^\beta$, then send $\epsilon$ to zero. This also proves that every sufficiently large $n$ is occupied, using the trial choice and the base occupancy assumption.

The unary base consists of a three-state chain with loops on all states and two successive optional forward moves. On length $m$ it has $\binom m2\sim m^2/2$ accepting runs. Iteration with $\alpha_0=2$ gives $1/\alpha_{k+1}=(1+1/\alpha_k)/2$, hence the displayed rational family and positive constants. A $3/2$ base can be taken from the [homogeneous block construction](https://github.com/derekblair/math-proofs/pull/206). For each fixed derivation only finitely many letters and states are used.

## Binary alphabet and exact length

Assign all source letters distinct binary codewords of a common length $L\ge1$. Replace each transition by its own private length-$L$ path spelling the code. Only original states can start or accept. This preserves the exact score on aligned concatenations; private intermediate states prevent accidental paths. To fill the other length residues, from each original final state attach a private chain of $L-1$ zero-labelled edges, and also accept at every chain state. Every accepting run at binary length $n$ takes exactly $r=n\bmod L$ terminal zeros after the first $n-r$ bits. Thus the minimum at every sufficiently large binary length is exactly the pre-encoding minimum at $\lfloor n/L\rfloor$. The leading coefficient is multiplied by $L^{-\alpha}$. No new polynomial factor is introduced.

## Verification and priority

The pinned Lean bundle checks the infinite exponent family end to end for actual ordinary finite-alphabet NFAs. `OrdinaryDilation.lean` constructs the literal 0–1 transitions, both deterministic gates, and exact score on every input. `AutomatonExponentStep.lean` uses positive integer pad allocations to get a witness at every sufficiently large exact length, and a uniform lower bound for **every** accepted word. `InfiniteExponentFamily.lean` checks the unary base, iterates the construction, and proves the exact closed-form exponents together with the global quadratic bound. Run `bash path/to/verify.sh` from a checkout with its pinned Lake dependencies. The precise leading constants and the binary-specific exponent theorem are written proofs, not checked end to end in Lean. `BinaryEightStates.lean` separately checks the eight-state binary example’s exact acceptance threshold and links it to actual matrix counts; `BinaryEightBound.lean` checks the actual global binomial upper bound.

`python3 replay.py` checks 37,715 actual state-path counts across two dilation levels, 1,533 binary code-and-tail cases, and 65,535 positive compositions. It independently evaluates six stages of the exact integer recurrence through length 2,500. The slow convergence at deeper levels is not evidence for the limit, which is proved separately above.

A targeted literature pass did not identify this exact infinite family. The standard [Weber–Seidl invariant](https://www2.in.tum.de/bib/files/Weber91Degree.pdf) is the **maximum** over words; [Keeler–Salomaa](https://doi.org/10.1016/j.ic.2021.104690) give growth comparisons for tree width and string path width, not this minimum over accepted words. Direct Google results could not be opened, and no priority claim is made.
