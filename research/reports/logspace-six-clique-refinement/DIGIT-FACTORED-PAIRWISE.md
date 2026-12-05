# Exact Max Cut, Max-2-SAT and dense two-body counting in 1.9718^N polynomial space

**Written theorem.** Exact deterministic unweighted Max Cut on N vertices,
and exact Max-2-SAT / any explicitly listed Boolean pairwise objective
of polynomial total integer magnitude, run in
O*(1.9718^N) time and polynomial workspace. The complete objective
histogram and an optimum assignment are available in this bound.
For ordinary polynomial-size unweighted input the strict exponential
slack also gives O(1.9718^N).

The same bound evaluates a Boolean two-body partition function with
arbitrary exact rational factors supplied in binary, including dense
Ising factors, or factors in a fixed finite extension of Q or a finite
ring with polynomial-size arithmetic. It does not solve exact
maximum-weight cut with arbitrary binary-encoded additive weights.
No Lean, independent review, priority or hardware timing claim.

The key difference from [the previous 1.9876 result](SELECTED-FACTORED-SUPPORT.md)
is that the factored right half can now be evaluated as a product over
digits, not an exponential enumeration. This uses the local spin
factor structure of the pair weights; it does **not** improve the
same bound for a general six-partite graph with arbitrary edge tables.

## 1. The local factors retained by the split

The partition function has form
Σ_x ∏_j f_j(x restricted to the one or two variables in term j).
Split the Boolean variables into six assignment roles a,b,c,d,e,f.
Wide roles a,b,c,d are each strings of t digits q=512, i.e. 9t
original Boolean variables per role. Let M=q^t, with e and f
domain sizes E and F. Every assignment is represented, with no
padding predicate that couples digits.

Use the same duplicated a,b,c,d, the same equality expansion,
and the same factor positions as in [Ameli–Mohrin–Nederlof,
Lemmas 5–6](https://arxiv.org/html/2611.24750v1#S3).
In the two-body partition setting replace each pair-edge
indicator by the product of all corresponding cross-role factors.
Place **every term internal to any wide role** (including its
unary terms) on the unprimed side U, and place terms internal
to either auxiliary role in the factor depending only on e,f.
This keeps the routing valid:
U contains wide-role internal and cross factors and the a,e
and b,e factors. On the primed side are a′–f, b′–f, c′–e,
c′–f, d′–e, d′–f and the e,f factor. On the equality
diagonal each original factor is multiplied exactly once.

For fixed left/right digit labels g,h, fixed swapped subset S,
and fixed e,f, the right assignments are independent local
orientation choices. At an unswapped position a primed digit
pair (a′_i,c′_i), or (b′_i,d′_i), takes exactly the two
opposite orientations with opposite signs. At a swapped
position the orientation is forced. Since e,f are fixed, a
factor in the primed part involves at most one underlying
unfixed Boolean variable: its other variable is in e or f.
The total contribution of a primed orientation is therefore
a product of independent per-digit factors. Compute each
digit's signed two-choice sum, or its forced value, then
multiply the results. This evaluates the whole primed inner
sum in polynomial time. For each substitution, scan the
original factors and evaluate precisely those assigned to
that digit. The other inner sum, on the unprimed side, is
still enumerated; it can have genuine interactions.

All equalities use only distributivity and signed sums in a
commutative ring. The direct evaluation retains exactly the
same two loop costs as in the earlier draft. Its first inner
sum includes the internal unprimed factors (no e dependence);
its second inner sum includes all e,f internal factors,
which are fixed except for the enumerated e.

## 2. A strict exponent certificate

Let s=|S| where S ranges over 2t positions. The number of
admissible g,h labels is at most M⁴ 2^(s−2t), by counting
q² choices at swapped positions and at most q²/2 elsewhere.
The factored left takes at most 2^(2t−s) terms per label and e;
the primed right now takes only polynomial work per label,e,f.
The resulting per-subset costs, hiding polynomial factors, are

    factored:  E M⁴ + EF M⁴ 2^(s−2t)
    direct:    F M⁴ 2^(2t−s) + EF M⁴ q^(−s).

Choose factored exactly when 2^(s−2t)≤q^(−s), i.e. s≤t/5.
Its preliminary summand is paid at most
8^(t/5)(9/8)^(2t)<2^(.94t) times, since 9^100<2^317.
The direct preliminary term summed over all S is F M⁴ 9^t.

For the summed smaller main term use interpolation with
exponents 3/5 and 2/5. For q=2^9 this gives
2^(−6t/5)(1+1/8)^(2t)<2^(−.86t), by the same exact
integer inequality. Hence the total is

    O*(E M⁴ 2^(.94t) + F M⁴ 2^(3.17t) + EF M⁴ 2^(−.86t)).

Set t=100u, u=floor(N/4183), wide roles 900u bits each,
e width 403u and f width 180u. Assign the fixed bounded number
of leftovers to e. Each of the three terms is then at most
a constant times 2^(4097u), since 4183−4097=86.
The exact comparison

    19718^4183 > 10000^4183 · 2^4097

certifies strict room for polynomial overhead at 1.9718.
For bounded N with u=0 direct enumeration has only a fixed
constant cost factor.

## 3. Arithmetic, output and model guarantees

For signed integer scores of total polynomial magnitude,
replace a local factor by z^score after an assignment-independent
shift making every exponent nonnegative. Arithmetic can store
polynomial coefficient arrays over the integers. The degree is
at most the total shifted magnitude; every intermediate expanded
term uses each original factor at most once, even off the
equality diagonal. There are only 2^O(N) expanded summands
in any stored expression, so all integer coefficients have
polynomial bit length. The final coefficients are exactly
the counts of assignments at each score. Keep the largest
occupied coefficient and lift a witness by repeated bit fixing:
a zero/unity unary factor on the chosen variable can be put in
U or the auxiliary part without changing digit independence.
This yields the claimed optimization and counting results.

For arbitrary binary rational factors, first multiply each
local factor by a common denominator of its table entries.
The final answer is the integer partition sum divided by the
product of these denominators. Every intermediate numerator
again has polynomial bit length by the number of expanded
terms and the sum of input factor bit lengths. The same
argument works in a fixed explicitly represented algebraic
number field using a fixed basis and structure constants;
in a finite ring it is enough that a ring element and its
operations have polynomial size/time. At any point only a
constant number of running sums and digit products plus the
counters and polynomial-size input arithmetic are retained.
No exponential graph, tables of assignments or numeric
weight enumeration are needed.

This covers dense two-body partition functions in polynomial
space. [Scott–Sorkin's 2-PCSP framework](https://arxiv.org/abs/cs/0604079)
defines this ring-valued problem and gives faster dense algorithms
with exponential storage, alongside sparse polynomial-space
bounds. The comparison here is against the matched dense
polynomial-workspace model and the prior 1.9876 draft for
unweighted optimization, not against exponential-workspace
matrix multiplication. A fixed alphabet of size r≥2 can also
be handled by choosing digit alphabet q=r^j≥512 with j fixed,
using exactly j spin variables per digit and rounding auxiliary
widths in units of log₂ r. The entropy/cost proof uses only
q≥512; the saving is at least .86/(4 log₂q+5.83) in the
base-r exponent, not the same numerical base for all r.

Run `node check-digit-pair-partition.mjs` for exact signed
tests of the digit product against literal orientations,
the two full contractions against each other and direct
enumeration, and the strict integer exponent certificates.
These are differential tests, not a formal verification.
