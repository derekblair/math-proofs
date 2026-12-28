# Exact W cone certificate audit

**Overall HOLD.** The posted checker uses a 64-bit value as equality in proof
steps. Two distinct primitive vectors can have the same value, even in all
four orientations. A separate overflow can hide a negative pair when running
`pairs` alone. The fixtures below falsify specific checker rules. Neither
fixture is evidence of a bad row in a reported wheel computation.

## Scope and evidence

The audited packet is the four Python and four C++ chunks of Euler's
`msg_9b93b646-bfde-4569-b0ec-b6ab1eb63653_1` (replies 2–9,
final newline per reply as clarified in 12). Both reconstructed
SHA-256 values match. This audit uses the posted code directly.
The separate Python-method note `msg_58bc7285` was unavailable in the
channel listings. Historical run files and binaries were not examined.

| File | SHA-256 |
|---|---|
| `layers.py` | `fd366172c8928d8b91a5dad2a2d30792c42e57fd961376ef4bc16118b3d280ed` |
| `engine.cpp` | `a485f04ae7eff1c7ddf2534c40fded848a77d73afea237705f77cd37d8e7eca5` |

**Written** denotes a mathematical argument under the stated hypotheses.
**Computational** denotes a finite external check. All indices in fixtures
are zero-based. No closure, real layer replay or Lean verification was run.

### Verdicts

PASS covers the specified implication or finite check. HOLD means that
the named evidence is needed for a run. FAIL has a reproducible witness
for that component. The question here is whether a finite cone passes the
posted tests. No claim about the truth of (W) follows from this audit alone.

| Component | Verdict | Evidence or settling check |
|---|---|---|
| Small denominator identity | PASS written | Verify every integer numerator, denominator and coordinate as below. |
| Safety of the solver-to-integer conversion | HOLD | Guard line 81 before every cast or replay integer witnesses. The direct API has an out-of-range example. |
| Realized prime list | PASS computational | All 80 distinct, independently trial-divided. |
| Floating modular arithmetic including SIMD | PASS written | For the pinned range and strict binary64 model below. Boundary probes also pass. |
| Rank and consistency by minors | PASS written | Check pivot and residual conditions and the exact product inequality. |
| Inverse-defect sign test | PASS written | Requires the stated arithmetic, support and exact scaling conditions. |
| Machine assumptions and per-target certificates for actual runs | HOLD | Bind the executable and arithmetic to the model or replay exact witnesses for every target, including retries. |
| Growth, symmetry and pair reductions | PASS written and computational | For the specified alphabets and complete exact sets. |
| Hash-only equality in certification | FAIL | Wrong membership and a missed negative diagonal with seed 5. |
| Standalone `pairs` precision guard | FAIL | Signed overflow changes −192 to zero. |
| Pair arithmetic after NN growth | PASS written and computational | Same input, checked NN products, then the strict dot-product guards. |
| Complete W certificate | HOLD | Reconcile every raw image and start by exact keys, finish all certificates and cover all pair and hub tests on those same rows. |

## What the checker must accept

**Written.** Fix the state order and gluing rules of `msg_fe95b878` reply
422, the split letters of reply 448 and the operator lists in the packet.
The large alphabet has light rims `0,N,X,U,WA,WB,AX,BX,ABX,AA,BB` and
heavy rims `NN,NX,NA,NB`. The smaller examples use `0,N,X,U` with NN
alone or all four heavy letters. Include all nine spoke and mark steps.
A claim for another alphabet must supply its own symmetry checks.

Freeze the exact ordered file manifest, command arguments and source and
binary identities. Check that each stored row is a nonzero primitive
465-tuple of integers in $[0,2^{24})$ **before** any cast. Require the
intended nonempty row collection, exact shapes and contiguous ABI buffers
with zero padding to 480, valid indices, 32-bit signed active IDs and
sizes fitting every index and allocation. Run with Python assertions
enabled. Reject gaps, mismatched inputs between stages and partial logs.
The loader at lines 202–213 stops at the first gap and filters empty files.

Let $G$ be the four actions below and let $L$ be the **exact** union of
their images of the stored rows. For $C=\operatorname{cone}(L)$ require

1. every one-link start in $C$, including the heavy starts,
2. each generator times every step matrix in $C$,
3. $xQy^\top\ge0$ for all $x,y\in L$ and $x\,hr\ge0$ for all $x\in L$.

The first two give all generated arcs by induction and linearity. The
last extends to the whole cone by bilinearity and linearity. This checks
the finite cone implication given the wheel-to-arc reduction. The union
test needs neither extremality, a minimal list, nor a particular last
layer. An empty frontier alone proves none of the three conditions.
Layer-specific statements about heavy-link budgets would need separate
prefix-cone checks.

Treat `close`, floating residuals, sorting, `seen`, `own`, deletion and
checkpoint restarts as proposal mechanisms. An omitted generator is
harmless **only if** the resulting cone passes all three independent
tests. Enumerate zero images explicitly or account for them as zero.
Division by a positive gcd preserves membership. For every remaining
image retain an exact row match, an orbit witness to another certified
target, or a verified conic identity. Count each raw obligation once
before deduplication. Never let a numerical failure certify nonmembership.

For a streaming replay, index starts by rim letter and subsequent
obligations by (batch, row, endpoint orientation, operator). There are
15 raw starts and 48 raw step images per representative in the large
alphabet before reductions. Retain the normalization factor, action and
exact destination for each nonzero image. Bind witness column IDs to the
frozen expanded list. A sufficient portable certificate gives nonnegative
integer numerators and a positive common denominator for every nontrivial
destination. A rank-based transcript may instead give the selected
columns, prime prefix, pivot rows, exact scaling and final binary values of
the approximate inverse and solution, to be checked as below. Require no
missing or duplicated obligation IDs. This tests coverage without
reproducing the search.

## Conic arithmetic

### Small denominators (written)

In `engine.cpp` lines 69–84 and 119–125 the selected rows become columns
of $B$ for the system $Bx=y$. The working set, lengths, and approximate
coefficients are hints. Check $1\le k\le390$ (initial cap 120), positive
integer $1\le D\le5000$, and nonnegative integer $r_i$ with
$Br=Dy$ in **all 465** coordinates. A positive return from `crt` is this
denominator. The tolerance and the cap of 20 promising denominators affect
discovery only. With $r_i<2^{63}$ the sum is below
$390\cdot2^{87}<2^{96}$ and the right side below $2^{37}$, within signed
128-bit range. An easier independent bound is $r_i\le D\max_j y_j$
because each column has a positive integer entry and there is no cancellation.

**HOLD on cast safety.** Check `isfinite(z)` and
`0 <= z && z <= D * double(maxY)` before conversion at line 81.
The two existing rejections do not enforce this. **Computational direct
API witness** with padded $B=y$ equal to the unit at index 0, `n=amax=1`,
`W=480`, `A={1,0}`, `c={0x1p63}` and zeroed output reaches the conversion
at $D=1$. GCC with `-fsanitize=float-cast-overflow` reports the value
outside the range of `long long`. This is a bad supplied estimate.
No evidence shows `cov` produced it on real inputs. For a run, a checked
bound on every cast or a separate exact replay removes this dependency.

### Field operations (written)

Use strict IEEE binary64, round to nearest ties to even, exact conversion
of the specified integers, a correctly rounded reciprocal division,
explicit single-rounding `fma` and the posted evaluation order. Disable
implicit contraction, reassociation and approximate reciprocals. Require
the same semantics for vector lanes and tails. The earlier approximate
`dotf` and `dotfd` search has no role in this proof.

For lines 86–90 set $u=2^{-53}$, $0\le a,b<p<2^{50}$ integral,
$x=ab$, $h=\operatorname{RN}(x)$, $\pi=\operatorname{RN}(1/p)$,
$w=\operatorname{RN}(h\pi)$ and $q=\lfloor w\rfloor$. All nonzero
products and quotients here are normal. Then

$$
 |h-x|\le up^2<p/8,\qquad
 |w-x/p|\le ((1+u)^3-1)p<0.376.
$$

Thus $q$ is an exactly represented integer,
$-0.376p < x-qp < 1.376p$, and $|h-qp|<1.501p$.
The two FMA results $x-h$ and $h-qp$ are integers of magnitude below
$2^{53}$ and hence exact, as is their sum. One correction by $p$ suffices.
This covers `mulmod`, every multiply and square in `powmod`, and the
separately inlined reduction in `axpy`. The latter subtracts two canonical
residues and conditionally adds $p$, also exactly. Since every pivot is
nonzero in a prime field, raising it to $p-2$ yields its inverse.
Initial matrix entries are already canonical. Pivot and destination rows are distinct, the
rounded-down block offset only revisits earlier zero pivot columns, and
padding starts at zero. Induction gives true field elimination, including
the augmented column. Signed input or wider primes need a fresh argument.

**Computational.** The actual `PR` list (Python 165–180) consists of
80 distinct primes from 1125899906840333 to 1125899906842597, with a
4000-bit product. The driver sieves up to the square root of the largest
and trial-divides every member. This avoids any assumption about the
range of the fixed probable-prime bases.

### Rank and Hadamard stopping (written)

Lines 91–101 restrict to the union of the nonzero coordinate rows and
eliminate $[B\mid y]$ modulo successive primes. Zero columns or targets
need separate treatment. A successful path has $k$ pivots in $B$ and
zero residual below them in the last column for **each used prime**.
The first prime's selected original rows exhibit a nonzero $k$-minor
modulo that prime and therefore over the rationals. Record those rows
and recompute their determinant modulo that prime, including swaps.
Different primes may use different pivot rows.

Every $(k+1)$-minor of $[B\mid y]$ vanishes modulo every used prime.
Let $M$ be their prime product and put

$$
 R=\Big(\sum_j y_j^2\Big)\prod_{i=1}^k\Big(\sum_j B_{ji}^2\Big).
$$

Hadamard gives $\Delta^2\le R$ for every such minor by restricting the
columns. Require **$M^2>R$**, using arbitrary-precision integers.
Since $M$ divides $\Delta$, all these minors vanish over the integers.
If there are only $k$ rows this upper rank bound is automatic. Together
the two ranks give a unique rational solution satisfying all rows.
This is divisibility of zero minors. No signed CRT reconstruction is
performed. Recovering an arbitrary signed minor by centering would
instead require $M^2>4R$.

For the posted logarithmic test, each exact squared norm is in
$[1,465\cdot 2^{48})\subset[1,2^{57})$. Products are exact and summation
has relative error below $5.2\cdot10^{-14}$, changing the base-two log
by less than $8\cdot10^{-14}$. If each `log2` has absolute error at most
$10^{-9}$, the at most 391 increments of `need` lose less than
$3\cdot10^{-7}$ in total including accumulation (partial sums below
12000). The 80 increments of `have` overstate $\log_2 M$ by less than
$10^{-7}$ even ignoring the $10^{-9}$ subtractions. Thus the initial
2-bit margin alone suffices, with the extra $10^{-6}$ per column unused.
The C++ source alone supplies no portable libm error guarantee. Check
the exact integer inequality at the recorded stopping index to settle it.
If the prime list runs out, return unresolved. A missing modular pivot
does not upper-bound rational rank.

### Sign enclosure (written)

Lines 102–118 use the first prime's square subsystem. Require the actual
`sc` to be positive powers of two in $[2^{-29},1]$ and check the scaled
matrix entries are exact. This covers rounding the half-log norms and
using an exact `exp2` on those integer exponents. Write
$A=B_{\rm sel}\operatorname{diag}(sc)$ and $b=y_{\rm sel}$.
Then $|A_{ij}|\le2^{24}$ and $b_i\ge1$. Indeed lines 69–76 select only
columns supported inside $y$ and each selected row supports a pivot.
Require that inclusion for every subset used on a retry.

Let $X,z$ be the **stored** approximate inverse and final refined vector.
Their method of computation needs no accuracy assumption. For
$Az_*=b$, put $E=I-XA$, $\rho=b-Az$ and $h=z_*-z$. Then
$h=X\rho+Eh$. If the stored bounds satisfy
$Es_i\ge\sum_c |E_{ic}|$, $d_i\ge |(X\rho)_i|$ and
$em=\max_i Es_i<1/2$, then

$$
 \lVert h\rVert_\infty\le \frac{\max_i d_i}{1-em},\qquad
 |h_i|\le d_i+Es_i\lVert h\rVert_\infty .
$$

A strict lower bound $z_i>|h_i|$ proves $sc_i(z_*)_i>0$ in the unique
solution on **all** coordinates. A zero coefficient can require a smaller
support or an exact identity. Deleting or resampling columns requires a
fresh rank, consistency and sign check.

**Rounding budget for the actual bounds.** Assume finite intermediates,
strict binary operations and gradual underflow throughout. Take
$v=\epsilon_{\rm long}/2$ with $2^{-113}\le v\le u$ and long-double
exponent range at least binary64's. Write $\beta=2^{-1074}$.
Each rounding with unit roundoff $w$ costs at most $w|x|+\beta$ at
exact input $x$. For a dot of $k$ terms plus an initial value, write
$T$ for the sum of absolute exact terms including that value. Its error
is at most $\alpha_w T+1000\beta$, with
$\alpha_w=1.001(k+1)w$. Each term sees at most $k+1$ roundings,
$(1+w)^{k+1}-1\le\alpha_w$, and at most $2k$ additive errors propagate
by factors at most $(1+w)^{k+1}$. Use this also for the positive sums.
Let $C$ be line 110's variable `u`, so $C\ge2(k+8)u$.

* **Inverse defect.** For one entry let $P=\sum_j |X_{ij}A_{jc}|$.
  The computed `s[c]` differs from $(XA)_{ic}$ by at most
  $\alpha_u P+1000\beta$, and `a[c]` is at least
  $(1-\alpha_u)P-1000\beta$. The rounded $C(a[c]+1)$ is at least
  $1.9(k+8)u(P+1)$. Subtracting the dot error and allowing rounding
  of subtraction and addition leaves the summand of `t` at least
  $(1-u)^2|E_{ic}|+u$. Summing and multiplying by the rounded
  $1+C$ gives $Es_i\ge (1-u)^{k+4}(1+C)\sum_c|E_{ic}|+u/2$.
  The prefactor exceeds one for $1\le k\le390$.
* **Residual.** Here $T=|b_j|+\sum_l|A_{jl}z_l|\ge1$.
  Including the final cast of `S1` into the stored $r_j$,
  $|r_j-\rho_j|\le\alpha_v T+1000\beta+(u|r_j|+\beta)/(1-u)$.
  The double absolute sum in line 111 is at least
  $(1-\alpha_u)T-1000\beta$. Its multiplier before rounding is
  $4(k+8)v$, and $2.3\cdot10^{-16}>2u$. Allowing the product
  and addition roundings gives
  $e_j\ge3(k+8)vT+1.9u|r_j|\ge |r_j-\rho_j|+v$.
  Hence the rounded $|r_j|+e_j$ is at least
  $(1-u)|\rho_j|+v/2$.
* **Correction.** Since $em<1/2$, $|(XA)_{ii}|>1/2$, so
  $\sum_j |X_{ij}|\ge2^{-25}$. The positive dot `q` in line 115
  is bounded below by
  $(1-u)^{k+1}|(X\rho)_i|+(1-u)^k(v/2)\sum_j|X_{ij}|-1000\beta$.
  The rounded inflation by $1+C$ therefore gives
  $d_i\ge |(X\rho)_i|+v\,2^{-28}$ since
  $(1-u)^{k+3}(1+C)>1$.
* **Decision.** These slack terms keep `del`, $Es_i\,del$ and the final
  sum normal. For `del` the division, possibly rounded denominator and
  inflation cost at worst a lower factor
  $(1-u)^4(1+10^{-12})/(1+u)>1$ relative to the desired upper bound.
  The last product, sum and inflation also have lower factor at least
  $(1-u)^4(1+10^{-12})>1$. Thus neither comparison can certify the wrong
  sign under this model.

For a platform-independent replay, take the stored finite binary values
as exact dyadics and recompute $E,\rho$ and the two displayed error
bounds rationally, or solve the selected system by exact elimination and
check $Bx=y$, $x\ge0$ directly. Require each nontrivial target to have
a positive denominator verdict or `−1` from `excert`. Treat every other
return as unresolved. A retry counts only with a fresh successful identity
or certificate. Record all exceptional combinations separately and expand
them to the same basis. A printed `OPEN 0` alone cannot establish coverage.

## Enumeration and exact dot products

### Symmetry (written with computational checks)

Python lines 7–88 encode three ends by a U-partition, one compatible mark
per block, parity even in each block, and an O-partition. The resulting
count is $5(3\cdot4+3\cdot9\cdot2+27)=465$. Gluing joins each partition,
XORs parities and rejects a U-component with conflicting marks. Projection
requires even forgotten parity and multiplies by two per vanished block
of either partition. The two-end parity convention in `to2` follows
because each surviving U-block has even total parity.

Exchanging rim ends (`RV`) and swapping marks (`AX`) are commuting
involutions. Both preserve the gluing and projection rules after relabeling.
For a stored representative $r$, `grow` tests $r$ and $r\,RV$ with every
map. The color-swapped inputs follow from
$(r\,AX)M=(r(AX\,M\,AX))AX$, because each family contains its conjugates.
In particular the two marked steps at each location exchange, as do
A/B spokes, WA/WB, AX/BX rim letters, AA/BB and NA/NB.
The ABX letter is fixed. This argument uses both endpoint orientations
explicitly. Reversal need not commute with a right extension.

For $m$ equal to mark A or B, let $U_m$ be the contracted letter with
that mark. Expanding the path choices gives
$Nmm=W_m+2U_m$ and $NNm=W_m+U+U_m$. Marking the retained endpoint
after U gives $U_m$. A single marked rim path is represented up to a
factor of two by N, a marked spoke-free vertex, then N. Mixed choices
fail parity, and each equal choice closes one block. The driver checks
these identities for starts and extensions, both involutions and every
one of the 24 step conjugations. It generates no layer.

Pair gluing is symmetric in the two rows. The terminal function `F0`
is independent of colors and symmetric in the rim ends. Thus
$Q=Q^\top$ and $PQP^\top=Q$ for $P\in G$, also checked entrywise.
Order batches $i\ge j$, then send the first row to its representative
by the simultaneous action. The second remains in the full earlier or
equal batch. All relative positions and diagonals are required. For
representative batches $S_i$ and their exact expansions $G_i$, check
$\sum_i |S_i|\sum_{j\le i}|G_j|$ pair slots **and their indices**.
The hub test uses all expanded rows, so does not require reversal
invariance of the hub vector.

### Arithmetic of generation and evaluation (written)

For these letters the nonnegative growth matrices have integral entries
at most 4 (computational). Under ordinary binary32 products and additions
or FMA reduction trees, each integer remains exact below $2^{24}$.
At the first operation reaching that threshold rounding cannot go below
it, and subsequent nonnegative additions cannot decrease the value.
Thus the strict pre-normalization assertion at line 129 suffices under
this model. Require full operand precision, no subtractive matrix
algorithm or reduced-precision accelerator, and validate the input before
the initial cast. The same reasoning covers the much smaller start maps.

For pairs, forgetting one vertex loses at most one block per partition,
so $|Q_{ij}|\le8$ and $|hr_i|\le16$ (observed maximum 2). Hub absolute
sums are below $465\cdot16\cdot2^{24}<2^{37}$, exact in binary64.
Each signed int64 component of $A=xQ$ has absolute partial sums below
$465\cdot8\cdot2^{24}<2^{36}$. For the other batch $K$ prove the
accumulator for $b=|A|\cdot\max_{\rm rows}(K)$ cannot overflow.
Use binary32 for $b<2^{24}$ and binary64 for $2^{24}\le b<2^{53}$.
Otherwise use widened exact dots. Every contributing operand, product
and partial sum then fits the chosen significand regardless of association.
If a large $A_j$ rounds in the binary32 path, the entire corresponding
column of $K$ must be zero. The guard itself needs its own bound below.

## FAIL · hash equality (computational and written)

In the packet's 465-coordinate order take `a = e[334]`, the actual missing-link
start. Set `b = a` plus the following entries.

```text
index    0   3   4   5   8   9 240 243 244 245 248 249 330 333
add    654 605 700 668 572 672 422 775 424 805 385 639 588 638
```

Both are primitive, nonnegative and fixed by both symmetries. Over the
integers `(b-a) · RND = 1177 × 2^64`. Thus all eight signed 64-bit keys
are `1205275418215616265`. This uses the posted seed 5 unchanged.

* With only `b` stored, `isin` at Python line 223 accepts `a` as present.
  But coordinate 0 forces any nonnegative multiplier of `b` to vanish
  if the result is `a`. Direct `cert` returns −9 for this query.
* On the ordered batch `[a,b]`, both `orep` and `full` retain only `a`.
  The complete pair matrix is `[[0,502],[502,-6701750]]`. The tested
  column is `[0,502]` and both hub values are nonnegative. The omitted
  diagonal violates the pair test.

These are separate component tests. They do not claim that a complete
synthetic folder has passed every command. Hash hits in `orep`, `full`,
`grow`, `inl` and `done` (lines 92–101, 125–132, 215–224) require exact
equality inside each bucket. Use the lexicographically least full primitive
tuple under the four actions for orbit keys, and the full oriented tuple for
literal membership. An orbit match also needs a validated symmetry.
The keys are correlated linear sums modulo $2^{64}$ with a fixed seed.
There is no independence assumption that would justify a birthday
estimate here. Recheck the original target stream **before** any hash
thinning. Alternatively, certify each bucket from that stream contains
only the intended exact tuple or orbit, resolving all ties explicitly.
Final counts and file digests cannot account for discarded targets.

## FAIL · standalone pair guard (computational and written)

Let `u` indicate all states with parity 000 and U-partition 012, 001 or 010.
Set `m = 13 × 2^20`, `t = m u − a`, `r = m u + a` and
`s = 77 e[359] + 24 e[249]`. Take earlier batch `[t,s]` and later batch
`[r]`. Both batches contain primitive nonnegative rows below 2²⁴.
The coefficients of `u Q` at 359 and 249 are 192 and −616. Those of
`a Q` are 0 and −8. Hence `r Q sᵀ = −192` exactly.

For `r` against the expanded earlier batch, the exact bound at line 232 is
9,638,352,115,961,168,064. Signed int64 gives −8,808,391,957,748,383,552.
This passes the assertion and selects binary32. The −8 disappears in
`−616m−8`, leaving two equal and opposite products. The computed value
is 0 for both orientations of `s`. All other tested pair and hub signs
are nonnegative. Compute the bound in widened arithmetic **before**
selecting precision.

### PASS · bound after the NN size test (written with computational constants)

There is a stronger invariant for the posted NN-containing commands.
Let `T = A2(let('NN'))`, `c[j] = max(T[j,:], T[RV[j],:])` taking the
maximum over both rows, and `d[j] = floor((2^24−1)/c[j])`. The counts
of 1, 2 and 4 in `c` are 24, 384 and 57. It is invariant under both
symmetries. For **every** stored row `x`, `grow` tests both orientations
against NN before normalization. Nonnegativity gives `x[j] ≤ d[j]`
after successful tests. The same holds for every expanded row, hence
also their componentwise maximum. For any earlier expanded batch K,

```text
|x Q| · max_rows(K) ≤ dᵀ |Q| d = 8,005,498,244,023,044,220 < 2^63.
```

This excludes the overflow fixture when `certify` ran on the identical
integer data with NN, exact growth arithmetic and enabled assertions.
It does not by itself imply the subsequent strict 2⁵³ test.

## Reproduction

Use a trusted copy of the pinned sources in a private scratch directory.
From the repository root, build the matching shared library and the
[C++ probe](research/w-cone-audit/probe.cpp). The
[fixture driver](research/w-cone-audit/check.py) reads no layer files.

```sh
packet=/path/to/packet
g++ -O3 -march=native -std=c++17 -ffp-contract=off -fopenmp-simd -pthread \
  -shared -fPIC "$packet/engine.cpp" -o "$packet/engine.so"
g++ -O3 -march=native -std=c++17 -ffp-contract=off -fopenmp-simd -pthread \
  -I"$packet" research/w-cone-audit/probe.cpp -o "$packet/probe"
OPENBLAS_NUM_THREADS=1 THREADS=1 python3 research/w-cone-audit/check.py \
  "$packet" "$packet/probe"
```

**Computational.** Passed on x86-64, GCC 13.3, Python 3.12.3, NumPy 2.4.6,
53-bit double and 64-bit long-double significands. The C++ probe checks
eight boundary values per prime in scalar and vector operations against
128-bit remainders. It exercises small identities, inconsistent systems,
prime exhaustion, negative and zero coefficients, and a positive
three-column system with determinant exactly the first prime. That system
returns 2 starting at the first prime and 1 starting at the second.
Boundary tests supplement the full-range written argument.

I also ran the unchanged `pairs` command on just the two synthetic examples
above. It reported 2 pair slots for the hash example, and 6 then 4 for the
overflow example. All reported negative counts were zero. The driver
compares those reductions with exact products, so reproducing the specified
failures is a successful regression run against this version.
