# Exact two-sided poset balances via Stern–Brocot words

Fix an alphabet of finite marked posets as in [ExactFibonacciSigns.md](ExactFibonacciSigns.md),
with a distinguished minimal input and maximal output and one possible
swap across a boundary. Write D for its flag count matrix and
W=[[1,1],[1,2]] for the boundary counts. Ordinary transfers are DW.
Assume the transfers are strictly positive and each is a positive
scalar multiple of an integral 2×2 matrix of determinant +1 or −1,
or a positive rational rank-one reset. Allow independent arbitrary
fixed rational positive caps. There is no commutation or common
Perron-vector hypothesis.

**Results.**
1. All local rational threshold signs on a length-n word can be
   computed exactly in O(n) time and space on a logarithmic-word RAM
   by reduction to known backward-trie sorting. The reference
   implementation uses the simpler O(n log n) radix doubling
   instead. Ties are exact. Time constants depend on the fixed
   alphabet, caps and finite list of threshold event types.
2. The language of words with some 1/3-balanced pair is context-free.
   Thus for any fixed finite list of arbitrary noncommuting run
   words B_1,...,B_k, the exponents of words
   B_1^{n_1}...B_k^{n_k} without a balanced pair are effectively
   semilinear. Any regular restriction and the nonchain condition
   can be imposed. Deciding whether a specified such bounded
   expression contains a counterexample requires no cutoff on
   exponents. Neither a decision for arbitrary regular expressions
   nor a proof of the unrestricted conjecture follows.
3. There are actual glued posets in this same projectively
   unimodular class for which the *designated* pair's exact
   1/3-balanced language is not regular. In particular boundaries
   cannot in general be removed from the earlier finite automaton
   by asking for a larger but finite partition.

## 1. Encode both projective rays without computing large counts

For a positive rational column (x,y) encode the slope x/y by the
unique finite word of the elementary matrices
L=[[1,0],[1,1]], R=[[1,1],[0,1]], applied in written order to (1,1).
This is the subtractive Euclidean encoding. Numeric order is
lexicographic order with L < end marker < R; the common prefix gives
a strictly increasing rational map, while L, the empty word, and R
lie below, at, and above 1, respectively.

Any nonnegative integral determinant-one matrix factors into L and
R by repeatedly subtracting the componentwise smaller row from
the larger. Each subtraction extracts an output letter on the
left and decreases the entry sum. If rows cross strictly, write
a=c+p, d=b+q with p,q≥1 after ordering the rows. The determinant
magnitude is cq+pb+pq. Magnitude one forces p=q=1 and b=c=0, so
the residual matrix is the identity or the coordinate exchange J.
The latter is the determinant-minus-one case and complements all
L/R letters. Thus every ordinary signed unimodular transfer and
its transpose have constant-length encodings plus a possible
polarity flip. Positive scalar factors do not matter for signs.
A positive rank-one transfer has a fixed positive rational
output column regardless of its input.

Build both orientations of every left prefix's encoded row,
using transpose, and every right suffix's encoded column.
Prepending a fixed block of digits to a shared tail costs only a
constant number of pointer nodes; a flip uses the complementary
tail. Resets use a fixed tail. For given fixed caps this takes
O(n) nodes and no arithmetic on the exponentially large extension
counts. A node has one next pointer to an earlier node, with all
paths terminating at the single end marker.

## 2. Finite-state homographic transform of the right ray

For a local event, multiplying its flag matrix instead of one
ordinary flag or boundary yields a test ell H v, where H is a
fixed signed rational matrix clearing the threshold denominator.
This covers the finite list of internal pairs and the possible
cross-boundary pair, and fixed caps can have separate end tests.
In positive slope coordinates x,y the sign is that of
x(a y+b)+(c y+d). Inspect the signs of the two linear forms in y.
Their positive roots, when present, are fixed rational words. A
finite prefix test determines signs, including equality: a digit
different from the root's first differing digit or exhaustion
places the whole remaining cylinder on one side. If the input
ends inside this finite test, evaluate the two forms at the
residual slope 1. If the signs immediately settle the answer,
return it. Otherwise the answer is comparison with the positive
homography −(c y+d)/(a y+b), reversing the comparison when the
denominator of the original x coefficient is negative.

After reading the deciding prefix, reflect signs as needed so
the homography matrix has nonnegative integral entries (zeros
allowed). Indeed each linear form has constant strict sign
throughout the positive residual cylinder, hence its two
endpoint coefficients have the same weak sign. If its determinant
is zero, the positive output is a constant rational. Otherwise
use the subtractive row normalization above to emit a block of
digits, read the next L/R by multiplication on the right, and
repeat. The normalized row-crossing residuals at determinant
magnitude d have all entries at most 2d by cq+pb+pq=d. Thus there
are finitely many states. At the end, emit the Euclidean word of
the residual applied to (1,1). This is a left-to-right exact
Stern–Brocot version of [Raney's homographic transducers](https://wrap.warwick.ac.uk/id/eprint/47220/1/WRAP_Beynon_cs-rr-034.pdf).
The finitely many fixed local matrices and finitely many
sign-dispatch prefixes give a finite effective overall machine.

For every fixed transducer state and right-pointer node compute
the output pointer from the next pointer's output and a bounded
block of output digits. Precompute the finite transition table
and use arrays at this stage for the deterministic O(n) bound.
All output paths, together with the left paths, form one
O(n)-node pointer tree (the two polarities were separate nodes,
not two pointers from one node). Equal parent/digit children can
be merged in ascending pointer order to give a trie at constant
alphabet cost. Each rootward path contains the terminal marker
exactly once at its end. [Shibuya's linear-time suffix tree of a
tree](https://research.ibm.com/publications/constructing-the-suffix-tree-of-a-tree-with-a-large-alphabet)
gives all rootward-string lex ranks by traversal, with children
ordered L, terminal, R. Rank comparisons give each sign in O(1).
Alternatively rank doubled prefixes by stable radix sorting
pairs of previous ranks and jump pointers in O(n log n) time
and O(n) space. That alternative is implemented in the replay.
These are algorithms for the output signs, not all large
integer numerators and denominators.

## 3. From one marked cut to all witnesses and bounded-run exact decision

For one designated site, a deterministic pushdown automaton
stores the left Stern–Brocot digits with most significant at
the top. The next left letter prepends a constant word. A
signed determinant is handled by a single lazy complement bit;
a reset clears and reinstalls the fixed stack word. On the right,
read the ordinary word forward, expand its finite macro digits
with one polarity bit, and pipe them through the homographic
transducer. At a rank-one letter, stop the macro stream with that
letter's reset output. Otherwise flush the fixed right cap at
end of input. Compare online with the top of the stack, popping
equal digits and remembering the first difference. This checks
one signed comparison, including equality, with a single stack.

Two interval endpoints do not require an intersection of
pushdown languages. Positive transfers on slopes uniformly
contract distance |log x−log y|. For a positive matrix
[[a,b],[c,d]], the derivative in that coordinate has absolute
value at most |ad−bc|/(ad+bc+2√(abcd))<1. The caps and all
reachable slopes lie in a fixed compact positive interval. The
probability ell E v / ell D v is uniformly continuous there
and its denominator is positive. Hence a computable fixed
number of nearest letters on each side of the marker makes the
possible probabilities vary by less than the distance between
the two thresholds. With rational rectangle hulls even the
bounds can be checked at corners: a ratio of two affine
functions with positive denominator is monotone or constant
in each coordinate when the other is fixed. Enumerate longer
finite windows until this strict bound holds. If one side ends
before the window fills, its exact cap is known. At most one
cut is uncertain for each resulting context. The machine
stores the previous finitely many letters and buffers the next
finitely many before using the one relevant cut test. This
constructs the interval test with one stack for the designated
pair, including exact threshold endpoints.

Nondeterministically mark a position and a type from the finite
list of local incomparable events, then erase that mark.
The resulting language of words with a balanced pair is
context-free. For the bounded expression B_1^*...B_k^* use
a fresh alphabet a_j and the fixed morphism a_j ↦ B_j.
Intersect the inverse context-free image with a_1^*...a_k^*
and the regular validity and nonchain guard. Each exponent
vector identifies a unique metavariable word. The effective
[Parikh construction](https://arxiv.org/abs/1006.3825) gives a
semilinear set of balanced exponent vectors. Taking its
difference from the regular guard's Parikh set gives precisely
the counterexample exponents. Decidable Presburger arithmetic
then tests emptiness and can find a smallest witness.
This last step is an effectivity result, not a practical
uniform bound on the grammar size.

## 4. A real 1/3 cut whose language is not regular

With predecessor masks [0,0,3,1] and ports (0,2), block A
has D=W and transfer T=W²=[[2,3],[3,5]]. Another port choice
(1,3) gives D=[[2,1],[1,1]], and (0,3) gives D=[[1,1],[2,1]].
These exhibit genuine noncommutation and both determinant signs.

Choose a central block Q with predecessor masks
[0,0,0,7,15,0,31,15], ports (0,7), and designated comparison 4<5.
Literal flag enumeration gives
`D_Q=[[72,30],[30,12]], E_Q=[[24,8],[12,4]]`.
The primitive transfer is unimodular of determinant −1:
D_Q/6=[[12,5],[5,2]] and det(W)=1. The two fixed end caps are
two-element antichains with one relevant port, with raw flag
row and column both (1,1). In A^m Q A^n the row and column
at Q before its flag matrix are the row and column forms of
`r_m=T^m(2,3)` and `r_n=T^n(2,3)`. For the left this absorbs
the cap's boundary W, and for the right commute W past T^n;
T is symmetric. The lower cut score is
`r_m^T (3E_Q−D_Q) r_n = −6 cross(r_m,r_n)`,
where cross((a,b),(c,d))=ad−bc. The upper cut holds entrywise.
T preserves cross, and cross(r_0,r_1)=3>0. Thus the slopes
are strictly decreasing and the pair is 1/3-balanced exactly
when m≥n, with equality for m=n. For m<n the suffix Q A^n
distinguishes prefixes A^m and A^n. This is a real marked
nonregular language at the exact conjecture threshold;
it says nothing about absence of a different balanced pair.

## Verification scope

`node stern-poset-replay.cjs` checks 356,965 exact signs on 1,820
words (4,958 equalities, maximum length 3,500), against raw BigInt
products; 7,500 additional signs with resets; and 225 marked
exponent pairs. An independent literal ideal recursion checks 25
whole glued examples including base counts 252/756. 
`lean SternPoset.lean` kernel-checks the actual flags, determinant
row-crossing bounds, exact family sign, and prefix-state
separation, with only standard Lean axioms. The general algorithm
and pushdown/semilinearity reduction are written, not formalized
end to end. The linear-time variant uses the cited library
algorithm and is not separately implemented here.

Related poset transfer precedent: [Chan and Pak, *Linear extensions
and continued fractions*](https://arxiv.org/abs/2401.09723).
The full conjecture remains open; see [Aires–Chan–Pak–Panova v2](https://arxiv.org/abs/2609.30888v2).
Primary literature checked Dec. 4; actual Google priority
verification has not been performed. No novelty or priority claim.
