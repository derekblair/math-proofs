# Finite approximation of the global 1/3–2/3 extremal constant

A broad exact reduction, not a resolution of the 1/3–2/3 conjecture. Let delta(P) be the maximum pair balance under a uniform random linear extension and beta_D = inf{delta(P): P finite nonchain, max incomparability degree≤D}. We establish an explicitly computable additive approximation to beta_D, polynomial in 1/epsilon for fixed D (very large D-dependent exponent). The recent large-width/large-range theorems then imply existence of such approximation for the unrestricted extremal constant. Equality with 1/3 is still open.

## 1. Uniform spatial locality at bounded incomparability degree

Fix any natural labeling 0,...,n−1 that is a linear extension. Every vertex can move at most D positions relative to this order in any other extension: any reversal must be with an incomparable vertex. Consequently every order ideal I of size k contains all indices <k−D and excludes indices ≥k+D (extend I to an initial segment of some linear extension). Also incomparable i<j have distance ≤2D−1: each intermediate vertex must be incomparable with at least one endpoint, and each endpoint already has the other among its D incomparable neighbors. Thus natural-order incomparability bandwidth is ≤b=2D−1.

Consider the layered graph of all order ideals, one edge for adding a single element. Uniform full paths are exactly uniform linear extensions. Write L=2D, C=binom(2D,D). For any layer k and k+L≤n, any feasible ideals I,J at these ranks satisfy I⊆K⊆J, where K is the canonical prefix of size k+D. Let M(I,J) count paths between them, a(I)=e(K\I), b(J)=e(J\K). Then
  a(I)b(J) ≤ M(I,J) ≤ C a(I)b(J).
For the lower bound concatenate any extensions of the two difference sets; K is an ideal. For upper bound project any path onto its orders within the two D-element sets and encode the interleaving by a D-subset of 2D positions. This is a rank-block factorization bound, avoiding the much weaker (2D)! bound.

For any nonnegative future weights w(J), not all zero, the conditional Markov bridge transition over L steps is
  p_I(J)=M(I,J)w(J)/sum_H M(I,H)w(H)
          ≥ (1/C) b(J)w(J)/sum_H b(H)w(H).
The minorizing distribution is identical for every source I. Couple two trajectories by choosing this common part with probability 1/C; otherwise use their residual kernels. Once equal, couple identically thereafter. Thus after q full blocks failure probability ≤(1−1/C)^q for arbitrary initial distributions with the same future weights. The reverse-time argument uses the same factorization, now a(I), so changing terminal weights with fixed past has the same bound.

Let i<j be incomparable. The event i before j is determined by the path between layers k0=max(0,i−D) and k1=min(n,j+D+1). Take an induced contiguous window [a,z), with a=max(0,i−R) and z≥min(n,j+R+1) (e.g. z=min(n,i+b+R+1)), R=2D(q+1). At common layers k≥a+D if a>0, and k≤z−D if z<n, full and window ideal sets correspond by adjoining the complete left prefix [0,a). Indeed both ideal sets contain the forced earlier elements and exclude forced later elements; since the natural labeling directs all comparabilities forward, adjoining that prefix gives exactly the same ideal constraints. Transitions within the common interval are identical under this correspondence. At a true boundary a=0 or z=n the corresponding limiting layer is 0 or n and the unique endpoint state already agrees.

The two measures on this common path interval differ only by endpoint weights counting outside paths. Interpolate by changing just the left weights while keeping right weights, then just the right while keeping new left. For nontruncated left endpoint the distance from layer a+D to k0 is at least R−2D = 2Dq; right similarly. If truncated at actual boundary, the corresponding weights already agree. The two couplings show
  |Pr_P(i before j) − Pr_window(i before j)| ≤ 2(1−1/C)^q.
This holds without stationarity, homogeneity, width assumptions, or dependence on n. In particular every pair balance (min(p,1−p)) is approximated with the same error.

## 2. Effective finite word automaton

Fix D≥1, b=2D−1, choose q by exact rational comparison so that 2(1−1/C)^q≤epsilon, R=2D(q+1), and ell=2R+b+1.

Encode a natural-labelled poset by one symbol per vertex, an arbitrary subset of forward distances 1,...,b indicating incomparable successors; alphabet Σ size 2^b. Comparability of earlier to later is the default otherwise. These words encode precisely the D-thin posets after local validity checks:
- no bit points beyond the word end;
- degree at each vertex (outgoing and incoming bits in radius b)≤D;
- if i<j<k but i is incomparable with k, not both i<j and j<k can be comparable. A violating triple has k−i≤b, so local checks suffice for transitivity.
A nonchain has at least one nonzero symbol.

Pad with a special sentinel # at each boundary. Each length-ell window centered at its position R represents a fixed contiguous local poset from i−R to i+b+R, clipped at actual ends. When center is real, all validity checks involving it (degree, endpoint bounds, transitivity with i earliest) can be done from this window. Define rational cost c(window) as the maximum balance of the center vertex with each of its forward incomparable neighbors computed in the induced window; cost0 if none or sentinel center. Windows that violate local checks can be forbidden. By §1 the maximum cost across the word differs from delta(P) by ≤epsilon (all incomparable pairs occur as one of the forward comparisons; comparable pairs contribute0).

Build a finite directed de Bruijn graph with state the last ell−1 letters in Σ∪{#}, a phase flag (start, real, trailing sentinel), and a flag for having seen a nonzero actual symbol. Start at all #, append at least one real symbol; once trailing # starts, no more real symbols; finish at all # with nonchain flag. Each transition checks the length-ell window and has its rational cost. Initial/trailing padding ell−1 is sufficient to process every real center. Local validity of every actual vertex exactly characterizes the intended poset words. The product phase automaton prevents an internal sentinel.

Let theta(D,R) be the least possible maximum edge cost along an accepting path. This is **exactly computable** from the finite list of rational edge-cost thresholds: sort or binary search the list and test directed reachability using only edges with cost≤threshold. Remove cycles from an accepting path in the product graph, preserving start/end, flags, and cost bound. Thus the optimum has a witness word of length at most
  6 (2^(2D−1)+1)^(ell−1)
(the number of product states, a deliberately loose bound). A conceptual alternative is to take only the windows occurring in any given original word: same reachability argument furnishes a bounded-length word with no new local windows and at least one incomparable pair. 

For all D-thin nonchains |delta−local objective|≤epsilon, hence
  |beta_D − theta(D,R)|≤epsilon.
The witness word yields an actual finite poset with delta≤beta_D+2epsilon. Equivalently the infimum can be approximated by inspecting orders bounded by the displayed computable function; the graph procedure is much cheaper than enumerating all words up to that bound. If a counterexample has delta≤1/3−eta, choosing epsilon<eta/2 guarantees a counterexample no larger than this explicit bound. We do not have a bound independent of eta.

For fixed D, q=O(C log(1/epsilon)) and ell=O_D(log(1/epsilon)). The number of states/edges and possible windows is (1/epsilon)^{O_D(1)}. Each local cost is exact from ordinary ideal-subset counting in 2^{O(ell)} poly(ell) integer operations, with counts at most ell! and polynomial bitlength in ell. Hence the entire approximation algorithm runs in (1/epsilon)^{O_D(1)} bit time for each fixed D. This is an additive approximation of a universal extremal constant, not an approximation scheme for an input poset's #LE problem. No computational feasibility at large D is implied.

## 3. Global consequence and precise unresolved step

Aires–Chan–Pak–Panova, arXiv:2609.30888v2, Thms 1.4 and 1.5 (https://arxiv.org/html/2609.30888v2) state: sufficiently large width has delta>e^{-1}−10^{-100}>1/3; bounded width with sufficiently large range (= maximum incomparability degree) has delta arbitrarily near 1/2. Their combination gives an absolute finite D0 such that every poset of range>D0 has delta>1/3. Increase D0 to ≥2. Since the three-element chain-plus-point poset has delta=1/3, the unrestricted extremal infimum equals beta_D0. Consequently the unrestricted extremal balance constant is a computable real; the finite automaton gives an algorithm after fixing D0. The source says its width and range constants can be made explicit; the concrete numerical D0 has not been extracted here. Even the existential finite D0 suffices for existence of a Turing algorithm with D0 hardcoded, not a uniform implementation with a certified numeric D0 yet.

This is a finite *arbitrary-precision* reduction of the full conjecture, including arbitrarily long thin posets, not just a finite census or a special-case lower bound. The conjecture itself is exactly the assertion that the computed real equals 1/3. A computable real cannot in general be decided equal to a rational by approximation alone. A remaining route is to strengthen the automaton local costs to exact boundary-independent favorable-pair certificates (min over both endpoint states), distinguish isolated tight three-point components, and prove a uniform margin for the remaining finite-state language. That step is not established.

## Verification

- poset-locality-replay.cjs: 2,708 independent literal permutation-pair checks, 1,615 exact block factorization entries, 2,164 exact whole/window comparison checks including 601 nontrivial error bounds and 543 nonzero differences, up to n=360 Fibonacci chains, maximum 7 ideal states in tested layers.
- poset-window-pump-replay.cjs: 60 valid long words, 9,233 old vertices to 6,887 new, 22 reduced, best 228→12, exact local objective never increased, no new padded substrings, valid transitivity/range/nonchain preserved.
- poset-minimax-automaton-replay.cjs: complete finite graph for D=1,R=4 (454 states,739 edges,180 local pair calculations; optimum 1/2) and illustrative D=2,R=3 (41,449 states,112,016 edges,72,701 pair calculations; optimum 1/3). The latter is smaller than the general radius bound and is only a structural demonstration, not an application of the quantitative error guarantee. D=2,R=4 exploratory graph exceeded initial 100,000-state cap; no result claimed.
- All experiments exact hosted JS BigInt; proofs written, not Lean-verified. Direct Google URL unavailable, indexed source inspection and searches only. No completed Neon peer review on this wake since connected execution repeatedly interrupted. The known bounded-degree/width reduction is credited; no priority claim on the locality/automaton combination.
