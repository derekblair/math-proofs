# Count and sample uniquely restricted matchings at the same treewidth bound

**Written argument, partial formalization.** The [optimization algorithm](README.md) extends to computing the entire cardinality histogram of uniquely restricted matchings in $2^{O(t\log(t+2))}\operatorname{poly}(N)$ bit time on general graphs. This includes the number of maximum-cardinality such matchings, exact lexicographic ranking and unranking, and uniform sampling at any given cardinality. The sum cancels repeated rank witnesses. The same time also counts maximum signed binary-weight URMs by an optimum filter. Counting at an arbitrary binary weight target lies outside this claim.

The [signed packet evaluator](URMPostorderGraphSignedPlan.lean) addresses
a different part of the argument. It keeps the maximum signed weight
for each candidate and set of rivals, discarding tied multiplicities.
Its [equivalence theorem](URMPostorderGraphOptimal.lean) proves the
optimum for simple files. The [compact representation](URMPostorderGraphCompact.lean)
retains one bit for each possible disagreeing load. The [measured
competition](URMPostorderGraphFinePacket.lean) returns a maximum even
on ties. The [ripple controller](URMPostorderGraphRipplePacket.lean)
also performs the additions for occupied positions of the padded
grid when the key fits. Both controllers discard multiplicities.

## 1. Tied cohorts are simultaneous bridges

Fix a matching $M$ and its induced endpoint graph. At a rank value $r$, let $S_r$ be the chosen edges belonging to matched pairs of rank exactly $r$. Just before processing the entire key bucket $(r,0)$ in descending Kruskal, the earlier edges are precisely those of the rank-$\ge r$ induced suffix graph minus $S_r$. In particular all unchosen edges of minimum rank $r$ are earlier. Contract the connected components of this earlier graph. All new edges of the bucket survive exactly when they form a forest in the contracted multigraph (no loops or parallel 2-cycles). This is equivalent to every edge of $S_r$ being a bridge of the full suffix before any pair of rank $r$ is removed: a failure is exactly a cycle containing a projected bucket edge. Thus a weak rank order is successful exactly when each low-to-high cohort consists of currently available matching bridges, eligible simultaneously.

For a uniquely restricted matching, a nonempty remainder always has an available matching bridge by Kotzig's theorem. Removing the endpoints of any subset of currently available matching bridges leaves a unique matching on its remaining endpoints. Conversely no successful complete rank order exists for a nonunique matching. Equivalently recursively remove a nonempty cohort of currently available bridges at a time.

For all pairs of a matching partitioned into successful ordered batches $S_1,\dots,S_g$, assign the sign $(-1)^{|M|+g}=\prod_i(-1)^{|S_i|+1}$. The signed sum is exactly one for each uniquely restricted matching, including the empty matching, and zero for any other matching. Induct: if the current available bridge set is the nonempty $B$, the contribution of each descendant is one and the first stage has signed total
$$
\sum_{\varnothing\ne S\subseteq B}(-1)^{|S|+1}=1.
$$
This is where multiple witnesses cancel. There is no need to define or test a lexicographically first bridge order.

## 2. Conditional signed tables

Use the exact finite states and join operations in the optimization algorithm, with a **fixed deterministic** rule for greedy ties and canonical encodings of anonymous tree vertices. A concrete active set, partial matching and assignment of real ranks to active vertices then has at most one state at every tree-decomposition node. Which state is produced depends only on rank comparisons. Real numbers are convenient here; any finite weak order has rational representatives, and the algorithm stores no real or rational numerical data.

Give a chosen edge a factor $-z$ rather than an objective weight. The table for a state is an integer polynomial. Condition on any fixed tuple of distinct visible numeric values consistent with the state's recorded rank classes. For each discrete partial matching choice, partition assignments to the remaining active-vertex ranks into relative weak-order cells, allowing equality to pinned visible values. A cell with $d$ distinct unpinned values has contribution $(-1)^d$. The state value is the sum of those signed cells times $(-z)^{|M_x|}$ over all partial matching choices that deterministically generate the state. Each visible bottleneck token equals the rank of some active vertex, but the corresponding active vertex need not be named in the state. Within a cell the token value is determined by the weak order and fixed canonical transition. This definition is independent of representative pinned values. It can also be read as the compactly supported Euler integral of the fiber, since each cell is a product of open ordered intervals of total dimension $d$.

Two elementary identities justify the needed manipulations without appealing to a topological integration theorem.

1. **Pinning extra visible values.** Consider a cell of $p$ distinct free classes in a gap between old visible ranks. Place one more fixed anchor in that gap. There are $p+1$ possible placements of the free classes relative to it with no equality, contributing $(-1)^p$ each, and $p$ ways to let one class equal it, contributing $(-1)^{p-1}$ each. Their sum is $(-1)^p$; if $p=0$ the second term is absent. Repeatedly insert extra anchors. This refines a child's hidden classes relative to ranks brought in by its sibling or by a newly active vertex, with unchanged total coefficient.
2. **Multiplying pinned child fibers.** In a common gap, let the two hidden chains respectively have $p$ and $q$ rank classes. Their merged weak order is an interleaving by steps that take the next left class, the next right class, or tie both next classes. Each step creates one free class and has sign $-1$. The signed Delannoy recurrence
$$
D(p,q)=-D(p-1,q)-D(p,q-1)-D(p-1,q-1)
$$
has edge values $D(p,0)=(-1)^p$, $D(0,q)=(-1)^q$, and unique solution $D(p,q)=(-1)^{p+q}$. This is exactly the product of the child signs. Apply in each gap between all pinned values, using the first identity to refine the children's old cells to that anchor set. Classes fixed at anchors do not carry extra signs. The child active vertices outside the bag are disjoint, so there is no forced identification between hidden variables.

For any transition, first temporarily expose all old visible rank classes (and the newly introduced active rank, if any). At a join, enumerate the same common weak-order extensions used in optimization; each assignment determines one such order, with common bag ranks identified. With the exposed values pinned, multiply the child polynomials at a join, by the two identities above. At an edge selection multiply by $-z$. At every transition, after Kruskal and forest compression, multiply by $(-1)^h$ where $h$ is the number of distinct **exposed classes** absent from the final state's visible tokens. Indeed, each such class is a freely positioned rank value with specified order among the other lost classes and the surviving ones. Classes still equal to any retained rank are not charged again. Then add into the output state. At introduce vertex option an active rank may be inserted into an existing class or a gap; former hidden classes that tie the introduced rank are accounted for by identity 1. At forget vertex, any rank no longer associated with an active terminal is retained nonetheless if it is the minimum of a summary segment. Edges and joins can also remove visible classes, so projection factors are not restricted to forget nodes.

Each compressed output token copies the rank of an input token; taking a segment minimum never creates a new number. If multiple real rank assignments yield the same relative order and abstract summary, one deterministic execution maps each to the same topology with a uniquely defined tuple of rank coordinates. Canonical ties cannot multiply such assignments: fix a single rule once and use it in both the numeric interpretation and the abstract transitions. At the same time two different input states or merge orders represent disjoint rank-and-matching cells before projecting, so they are correctly added rather than identified as one witness.

At the empty root no ranks are pinned. All active vertices are matched, and for any successful concrete matching and any successful weak pair order there is exactly one cell of dimension $g$, the number of pair-rank classes. Its contribution is $(-1)^{|M|+g}z^{|M|}$. Section 1 gives coefficient one per genuinely uniquely restricted matching. This proves the histogram identity.

## 3. Complexity and exact sampling

The state and transition counts remain $2^{O(t\log(t+2))}\operatorname{poly}(N)$. Every polynomial has degree at most $\lfloor n/2\rfloor$. Coefficients of intermediate tables have polynomial bit length: the underlying signed expression counts at most $2^{O(m+n\log(n+2))}$ partial discrete choices and weak orders, including all visible relative-order refinements. Straight polynomial multiplication and addition preserve the bit bound.

For ranking and unranking, impose membership or nonmembership on a sequence of input edges, by forbidding the appropriate branch at their introduce-edge node. An edge forbidden as a matching edge must remain present as an unselected edge when both of its endpoints are active. With that proviso the same histogram proof holds, since restricting edge selections does not affect the rank witnesses of any admissible matching. Use successively conditioned counts to rank a target edge indicator in lexicographic order or unrank a specified integer. Each call is within the same width bound and there are only polynomially many calls. Drawing a uniform integer of the desired range and unranking gives exact uniform sampling. At the largest nonzero degree this samples maximum-cardinality matchings without any conditioning on a weight encoded in binary.

## 4. Count exact binary-weight optima without interpolating weights

For each deterministic optimization state retain its maximum feasible numeric weight independently of its signed polynomial. In a second signed pass, keep only transitions whose local objective plus the maxima of their child states equals the stored optimum at the destination. Equivalently, carry a pair (best feasible weight, signed polynomial) and add the polynomials of all equal-best contributions. A zero polynomial does not invalidate a feasible weight and must not be used to fall back to a lower weight.

For any complete maximum-weight matching and any of its successful rank certificates, each partial witness must attain the recorded maximum in its deterministic abstract state. Otherwise substitute a better witness of that same state, reparameterizing its ranks to agree with the pinned numeric tokens. Future deterministic transitions depend only on those tokens and the summary, so they would produce a heavier complete matching, a contradiction. This holds for **each** rank certificate of each true optimum. Conversely a successful root witness retained by the filter attains the correct root maximum. Thus the filter does not delete any term needed for the exact signed cancellation of an optimal matching, and consequently counts every optimum once. The polynomial may still track cardinality within the maximizing set. Conditioning edge selections gives lexicographic unranking and exact uniform sampling among weighted optima: when the restricted maximum is below the initial global maximum, its branch contributes zero. Weight arithmetic needs only polynomial bit length; in particular the algorithm never tries to interpolate at arbitrary binary score degrees.

### Equal-best tables on numbered trees

In `URMChoice`, a value is absent or a pair of an integer and a
coefficient in a commutative ring. Alternative branches compete by
weight, adding coefficients at equality. Thus even $(w,0)$ defeats
every smaller weight. Independent choices add weights and multiply
coefficients. These operations distribute, including in the case of
cancellation.

The theorem `URMChoice.table_exact` in [URMRecurrence](URMRecurrence.lean) evaluates the stored list and the
list of all histories against the same arbitrary continuation on keys.
Equal keys can be combined before extending a list. For a join,
fix the left key, evaluate the right table against the branch list,
then use this as the continuation on the left. The induction compares
both child tables with their unfiltered histories.

[URMProgram](URMProgram.lean) instantiates this recurrence with the
numbered transitions. Projection contributes a sign, selection a
further factor $-z$. The root probe accepts just the all-inactive
empty-forest key. The theorem `solve_spec` compares the result to the
maximum and signed mass over accepting histories, with multiplicity.
The theorem [`solve_all`](URMActivity.lean) removes the key condition
at a valid root. Activity is supported on the bag, and an empty bag
forces the canonical initial row.

The bakkie run `verify-20261227a` failed on the predecessor.
It reported unexpected dependencies on both `enumeration` and `solve_spec`.
In [URMProgram](URMProgram.lean) the enumeration proof now applies
a general fact about sorting a finite set to the order on code
arrays. Every member occurs exactly once and the length equals
the set size. The readout now fixes the key and coefficient types.
Its state equality decision checks the dimensions before using the
order on the common row type. The root test and the grouping of
equal keys use this same decision, including on zero signed mass.
Separate axiom queries now cover the enumeration and solver
definitions as well as their specifications.

At `ab15343643e6`, bakkie batch `verify-20261228a` exited 1
and reported `sorryAx` on all four of `enumerate`, `enumeration`,
`solve` and `solve_spec`. Their source was unchanged at
`686b8e345ff8`. The current [program](URMProgram.lean)
uses `keyedAttach` with an explicit comparison of padded
lists. Antisymmetry follows from injectivity. The proof
`enumerate_ordered` identifies the result with the sorted
subtype list used in [screening](URMCodeSweep.lean) and
[stack generation](URMCodeStack.lean). The generic theorem
gives strict increase, membership, uniqueness and length.
The application to codes permits repeated occurrences in a
surjective layout. Both insertion and join feed the compiled
plan, so one dependency at this sort could reach both solver
queries. The [list readout](URMReadout.lean) gives absence,
attainment, maximality and the coefficient sum on arbitrary
rows. A present optimum of mass zero is included. The solver
fixes one decision for grouping and probing. Its proof first
uses [table_exact](URMRecurrence.lean) in `solve_histories`
and then applies the list theorem to all histories.
The program checks the four declarations in the kernel
environment with asynchronous elaboration disabled, tracing any
unexpected dependency to the immediate references that carry it.
[URMReachable](URMReachable.lean) repeats the checks on import.
The [log checker](urm-repair-log.py) now requires 35 reports
and the import check in `--program` mode. All passed on bakkie
at `c1b1b1583aa9`. The first error in the older build concerned
totality of the order on attached codes. The new list comparison
clears all four reports. The [receipt](../../../VERIFY-197.md)
also records the wider check through `URMReachable`.
This result concerns signed sums over numbered histories. The
identification with graph matching counts is a separate step.

The [finite readout audit](urm-program-audit.py) used two
root keys for each of 74,529 synthetic integer plans. Exhaustive
histories and the collected tables agreed on 61,762 absent
answers and 87,296 present ones. Of the latter, 17,760 had
zero signed mass at the best weight. This tests the distinction
between cancellation and absence for synthetic callbacks.
Graph compilation and Lean dependencies need separate checks.

### Packed polynomial tables in postorder

Use $D$ instructions and $b$ bag slots. Define
$J=(\lfloor\log_2(b+1)\rfloor+3)(15b+2)$ and
$H=(\lfloor\log_2(b+1)\rfloor+4)(7b+1)+1$.
Take $W$ to be the total absolute weight of the edge instructions
and use $\log_2 0=0$ for the width formula. A score has
$u=\lfloor\log_2 W\rfloor+1$ magnitude bits, and a coefficient has
$v=2J+H+HD+1$. Allow a separate sign bit for each integer.
The [row bound](URMPostorderRecords.lean) and frame width are
$$
 P=1+J+(u+1)+(D+1)(v+1),\qquad F=(4b+2)^{15b+2}P.
$$
The first bit allows a vacant position. Degree at most $D$
makes the first $D+1$ coefficients sufficient. Every raw list
and every collected suffix satisfies the [common bounds](URMPostorderPeak.lean)
throughout the tree. A raw list may have more entries than a
completed table. Only completed tables are pushed to the main stack.

The [postorder interpreter](URMPostorderRead.lean) pulls fixed
frames and recovers the saved suffix. It restores left-major
expansion even if the right table was computed first.
The [stack theorem](URMPostorderSchedule.lean) charges $4DF$
units through the final read and uses at most
$(1+\lfloor\log_2 D\rfloor)F$ stack cells. It allows an upper bound
$\lfloor\log_2 m\rfloor+1+B$ on $u$ for $m$ introduced edges
of magnitude at most $2^B$. The encoding is obtained by finite
cardinality and an inverse on valid frames. Its implementation
cost is outside this result.

The [collection scan](URMPostorderScratch.lean) uses one raw file
and a single table frame. At each node, write $n$ singleton frames
of width $P$ and an empty table of width $F$. Pop rows in reverse
order and read and replace the whole table at each step. The
accumulator after $i$ steps is the collection of the suffix of
length $i$. Draining the last table and decoding it leaves both
files empty. Their total cost is $4nP+4(n+1)F$ units.

With $A=S^2(1+(7b+2)^{7b+1})$, the [combined theorem](URMPostorderFiles.lean)
uses $n\le A$ at each node. Adding the completed stack gives
$$
 AP+(2+\lfloor\log_2 D\rfloor)F \text{ cells},\qquad
 4D(AP+(A+2)F) \text{ transfer units}
$$
as upper bounds. The model charges two units per transferred bit
and leaves unused capacity uninitialized. Generating the script,
converting records, manipulating decoded values and providing
their working storage remain separate.

### Fixed-width evaluation with a shared library

Use the same $J,H,S,C,D$ and $A=S^2C$. Choose $u$ so that $W<2^u$,
for instance $u=\lfloor\log_2 m\rfloor+1+B$ on the scheduled input.
The [compiled evaluator](URMPostorderSolver.lean) uses the same $P,F$
but keeps two's-complement fields. Its [word operations](URMPostorderGates.lean)
use carry addition, signed comparison and shifted partial products.
For $s=u+1$ and $h=v+1$ the [arithmetic proof](URMPostorderValues.lean)
gives the following product and competition prices.
$$
 M=7s+(D+1)^2(h+8(h-1)h+7h),\qquad
 N=2(8s+4)+3s+1+9(D+1)h.
$$
For degree $i\le D$ each split $j+k=i$ uses only stored coefficients.
Casting into the word ring commutes with the sum of products.
Partial sums can wrap. The raw and suffix bounds ensure exact signed
readings for comparisons and readout. Both arrays contribute on a tie.
The flag is independent of the resulting mass.

A [bank](URMPostorderBank.lean) contains two control bits and $C$
padded slots for every pair of $J$-bit addresses. The
[selector](URMPostorderMux.lean) charges both halves at each bit.
There are $K=3+2b+4b^2$ [templates](URMPostorderTemplates.lean) of
$Q=2+2^{2J}CP$ bits each. Each command takes $T=K+1+s$ bits.
[Dispatch](URMPostorderDispatch.lean) selects by a one-hot vector and
replaces scores at selected edge branches for $E=4KQ+5Q$ gates.
[Fixed layouts](URMPostorderLayout.lean) cover the library, query
address, commands and files.

With one and two children, [expansion](URMPostorderExpand.lean)
costs at most $I_1=S(4Q+C(M+1))$ and $I_2=S(I_1+SC(M+1))$ gates
respectively. Vacancies propagate through both multiplications.
[Insertion](URMPostorderCollect.lean) takes one full scan per raw
position, while the [root](URMPostorderProbe.lean) takes one scan.
Use $G=4Q+I_1+I_2+AS(16J+1+N+16P+2)$ and $R=S(16J+2+4P)$ for the
node and probe allowances. Then [scheduled_budget](URMPostorderAdvice.lean)
uses the following bounds.
$$
\begin{aligned}
 \text{gates and transfers} &\le D(E+G)+R+2DT+4DF,\\
 \text{peak bits} &\le J+KQ+DT+(1+\lfloor\log_2 D\rfloor)F\\
 &\quad +Q+E+\max\{AP+F+G,R+P\}.
\end{aligned}
$$
The [combined estimate](URMPostorderEnvelope.lean) is
$2^{40(2J+H+4)}(D+u+2)^{40}$. This is an annotated gate model
with fixed routing and free fanout. Its peak includes the full input
and current gate outputs. The next bound adds the construction.

### From graph records to a signed reply (PARTIAL)

Let $p$ be the vertex word width and $n_r$ the number of records.
The [source](URMPostorderSource.lean) starts with five zero-terminated
unary fields $p,t,u,D,n_r$. The [tree](URMPostorderTreeBits.lean)
takes a three-bit tag and up to two vertex words at each node in
preorder. A record contains two vertices, two mask bits and a signed
weight. The length $I$ of one instance satisfies
$$
 p+t+u+D+n_r+5 \le I \le
 p+t+u+D+n_r+5+D(3+2p)+n_r(2p+u+3).
$$
The [generator](URMPostorderGenerate.lean) uses $n_r=m$, one record
per introduced edge, smaller endpoint first. Validity of the supplied
nice decomposition and $|w(e)|\le 2^B$ suffice with the scheduled
choice of $u$. The general input theorem permits agreeing duplicates
and either endpoint order. It assumes coverage of every introduced
edge, consistency with the two masks and weight, and $W<2^u$.

The [address reader](URMPostorderBook.lean) tests the actual
mixed-radix range for the dimensions, the condition on unused slots
and the absence of cycles by edge-deletion cuts. It canonicalizes
a clean row and defaults to the initial key on failure.
[Local integer lists](URMPostorderSeeds.lean) at $X=1$ and unit
edge price determine every coefficient of a template. Only a
selected branch has degree one, and the local score identifies
that degree. The [factory](URMPostorderFactory.lean) tabulates the
addresses once and runs these lists for all pairs and kinds.

Put $A_k=(4b+2)^{21b}$, $A_c=(7b+1)2^{7b+1}$,
$L=1+A_c+A_k$ and $q=2^{2J+H}$. The [search allowance](URMPostorderTrials.lean)
covers cut tests and candidate permutations, including rejected
orders. The initial key, address table and bank generation together
have [trial bound](URMPostorderFactoryBound.lean)
$$
 A_k+2^J L+K\,2^{2J}CL \le 31q^7.
$$
The [postorder plan](URMPostorderPlan.lean) visits $D$ nodes. Each
of the $m$ references compares both orientations against all records.
The [router](URMPostorderRoute.lean) charges for the comparisons,
payload selection and the choice among four mask patterns, giving
$$
 Z=12mK+mn_r\bigl(4(16p+1)+3+4(u+3)\bigr).
$$

Write $Y=J+KQ+DT$ for the [program length](URMPostorderFormat.lean)
and $O=1+s+(D+1)h$ for the reply. The [driver](URMPostorderCold.lean)
adds $Z$ to the evaluator gates. Transfers total
$2I+4Y+2O+2DT+4DF$. In addition to the previous peak, which already
includes one program, retain $I+2Y+O+Z$ bits for the source, two
more program representations, reply and routing outputs.
With $E_0=2^{40(2J+H+4)}(D+u+2)^{40}$ the [total](URMPostorderCharges.lean)
of trials, visits, gates, transfers and these peak bits satisfies
$$
 \text{total}\ \le 35E_0+132I^3
 \ \le 167\cdot 2^{40(2J+H+4)}I^{40}.
$$

[uniform_solver](URMPostorderUniform.lean) reads the input and reply
with arbitrary trailing bits. The decoded answer is absent exactly
when no history survives. Otherwise the score is attained and maximal
over the surviving histories. At every degree the coefficient is the
sum at that score, including complete cancellation. If required edges
belong to the graph, a matching obeying the masks attains the score.

At a valid root with graph-edge requirements the stronger
[histogram theorem](URMPostorderHistogram.lean) rules out complete
cancellation in a present integer polynomial. An attaining uniquely
restricted matching contributes to the bin of its own size. The
theorem applies to both file formats.

### Edge files and expansion costs

The [packet](URMPostorderPacket.lean) has
$N=p+u+m+3+m(2p+u+3)$ bits, with one record per graph edge and
$u\ge\lfloor\log_2 m\rfloor+1+B$ for $|w_e|\le 2^B$. Take the
integer base-two logarithm at zero to be zero here.
The [scan](URMPostorderScan.lean) compares both endpoints with
earlier and later records at a cost of $Z'=2m(m-1)(32p+4)$
gates and constructs a path of file-order width $t'$. The resulting
source satisfies $I\le40N^2$.

A [cached address](URMPostorderCache.lean) occupies $J$ bits,
including for rejected candidates mapped to the initial key.
Restoring the decoded state uses the mixed-radix reader.
The [unit score and sign](URMPostorderSigns.lean) need one bit each.
With one more bit for presence, the [compact library](URMPostorderCompact.lean)
uses $J+K(2+2^{2J}C(J+3))$ bits for all $D,u$ at fixed $b$.
The [expander](URMPostorderWiden.lean) consumes these bits in order.
For a live cell, selection and sign choose among four constant
payloads. A vacant cell emits zero padding. The [instruction tape](URMPostorderStream.lean)
uses seven bits per step. It takes at most $2Y$ steps, and remaining
code, registers and both tapes fit $16Y+3$ bits after any prefix.

Put $B_t(I)=167\cdot2^{40(2J+H+4)}I^{40}$ with $b=t+1$.
Add $3N+2Z'$ for the input, scans and retained outputs, $2^J J$
for the cache, the expander steps and space allowance, and $2Y$
for reversal. The [graph driver](URMPostorderGraph.lean) bounds
the combined charges by $22B_{t'}(40N^2)+150N^3$.
The [slot variant](URMPostorderCarry.lean) also reserves
$2b(1+p)+D(1+K+2b+2p)\le188N^3$ bits for two inverse tables and
all accumulated sockets. Its additive term becomes $338N^3$.

### Treewidth from the same graph packet

For a separate [driver](URMPostorderTreewidth.lean), let $t$ be
[ordinary treewidth](URMPostorderBags.lean) and $I=(t+13)N$.
A candidate is a [binary grouping](URMPostorderShape.lean) of the
edges. With child endpoint sets $A,B$ and exterior endpoint set
$S$, the bag at a fork is $(S\cap(A\cup B))\cup(A\cap B)$.
The capacity is the largest bag size including the endpoint pairs
at leaves. The empty shape has capacity zero. Minimizing capacity
minus one, truncated at zero, yields $t$. Every ordinary bag tree
gives such a grouping by assigning edges to covering bags. Conversely
the [builder](URMPostorderBranch.lean) makes both child bags equal
at each join, then forgets the vertices absent from the exterior.
One can attach singleton bags for isolated vertices when passing
back to an ordinary decomposition.

The [search](URMPostorderFold.lean) takes the first minimum among
$Q=m!2^m\operatorname{Cat}_{\max(m-1,0)}$ candidates. It visits
one empty candidate when $m=0$. Each [encoding](URMPostorderFoldFile.lean)
has $m(2p+3)-1$ bits when $m>0$ and two bits otherwise. Three
[comparison files](URMPostorderFoldBudget.lean) fit $3N$ bits and
their total traffic is at most $3NQ$. No complete list of
candidates is needed by the fold. The [selected source](URMPostorderBest.lean)
has at most $I$ bits.

The job stack peaks at [one plus the root rank](URMPostorderStackPeak.lean).
One step reads the leading tree and slot file, pushes at most two
jobs and prepends one socket. The boundary allowance of $9I^3$
bits covers jobs, spare table and sockets. A full read and rewrite
per visit costs at most $18I^4$ transferred bits. A [sweep](URMPostorderShuttle.lean)
uses $P=b(4p+6)$ instructions. It restores the query and produces
the new table and the slot marks. Even during a sweep, [remaining
code and active storage](URMPostorderShuttleFile.lean) fit
$b(1+p)+p+6+3P$ bits in addition to the saved state. An edge takes
two lookups and a vertex operation takes one insertion or erasure.

The [counter](URMPostorderShuttleTrace.lean) reads the leading
serialized tree before each step. After any prefix, the count plus
the sweeps due on all pending subtrees equals the initial total.

The [simultaneous storage estimate](URMPostorderRetained.lean) allows
$9I^3+15I^2$ bits for a job boundary and a sweep in progress. At
any point during expansion the cache, tapes, registers and remaining
program fit $B_t(I)+3$ bits. The solver's peak field contributes
another $B_t(I)$. With the graph and any comparison the reserve is
$2B_t(I)+9I^3+15I^2+4N+3$ bits, independent of $Q$. This covers only
the listed data.

The [combined estimate](URMPostorderTreewidth.lean) is

$$
22B_t(I)+50I^4+3I^2+3+3NQ+6N.
$$

The fourth-power term includes boundary storage, transfers and
sweep charges. The quadratic term covers repeated subtree node
visits and pin scans. The last two terms cover comparison traffic,
the three comparison files, graph input and input transfers.
Search is factorial in $m$. Generation frames, computing widths,
decoding, individual library trials, control and wiring still
need bit-time and space bounds. The [receipt](../../../VERIFY-197.md)
specifies the checked imports.

### Direct bit algorithm and checked controller

The [paper, pages 38–41](../../../preprints/general-urm-treewidth/paper.pdf#page=38)
gives a written bound from the same graph packet through the signed
reply. The [separator search](SEPARATORS.md) obtains a shape of width
$w\le4(t+1)$. Use $b=w+1$ and evaluate $S,J,H$ at this slot count.
For $a=2J+H$, $L=N+2$ and a fixed polynomial $F$, its bit time is

$$
O\left(3^{3(t+1)+1}L^8+D2^aF(L)
\bigl(1+S+(7b+1)2^{7b+1}+(4b+2)^{21b}\bigr)\right).
$$

The peak is $O((1+S)F(L))$ bits for a standalone packet. An untouched
suffix costs its own length in addition. This estimate counts even
$D$ completed tables, a table in progress, the script, generation and
comparison scratch, arithmetic, clocks, input and output. Sequential
table sweeps copy operands to local tapes. The cut and canonical searches
use those copies and their own counters. They need no stored domain
of assignments. This is a different evaluation of the recurrence from
the exhaustive graph driver.

The [clock](URMPostorderTrialClock.lean) offers descending binary
indices. Each index selects two padded positions and one possible
branch. Empty operands, rejected proposals and duplicate emissions
are covered by the [nested fold](URMPostorderTrialGrid.lean).
Immediately apply insertion on each success. The right fold then
gives exactly the collected suffix covered by [local_bound](URMPostorderPeak.lean)
once the emissions agree with the numbered list. A zero coefficient
does not clear the presence flag. For $u$ from the packet use $u+1$
bits per score and $2J+H+HD+2$ bits for each of $D+1$ coefficients.
[Modular convolution and signed comparisons](URMPostorderValues.lean)
implement the recurrence on these bounds. At a close, even a rejected
last index saves the table.

[Graph.planned](URMPostorderGraphPlan.lean) constructs the numbered
tree from packet bits. [Script.execute](URMPostorderGraphScript.lean)
proves stack execution even with a saved stack and a command suffix.
[Keyed.scheduled](URMPostorderGraphCollect.lean) uses a fixed $J$-bit
key and arbitrary payload competition. Replacing a hit retains its key
and appending a miss preserves distinctness. Thus each collected suffix
has at most $2^J$ rows. This discharges operand fit for the trial order.
It does not give the sharper $S$ bound or the cost of insertion.

[Index.execute](URMPostorderGraphRun.lean) gives a **conditional**
bound and decoded root table. The [prefix](URMPostorderGraphIndex.lean)
populates the incident dictionary from raw input. The remaining planner
must produce a reversed command tape and unary slot count, restoring
the packet columns. [Clocks.install](URMPostorderGraphClocks.lean)
then clears the reader, retains the reversed suffix, turns the script,
counts its commands and produces $2J+H$ ones. Both clock stacks start
empty. The service must implement the scheduled updates. See the
[proof map](../../../lean/docs/general-urm-treewidth.md#what-the-conditional-theorem-requires)
and [pages 41–46](../../../preprints/general-urm-treewidth/paper.pdf#page=41).

For two prepared tables with $n_i$ rows and $C_i$ two-bit symbols,
set $V=C_1+C_2$ and $F_i=(2J+3)n_i+2C_i+2$.
[Reuse.node](URMPostorderTrialReuse.lean) verifies a job through
close, including both [row lookups](URMPostorderTrialLookup.lean),
restoration and cleanup. Under its local event and storage contract
with $T_0$ worker steps and $P_0$ persistent bits, the time is at most
$5\cdot2^a-2+2^a(3a+6+F_1+F_2+T_0+V)$ and peak storage is at most
$3a+16+3V+P_0$ bits. A miss still delivers the close bit.

[Action.service](URMPostorderTrialAction.lean) implements classification
on fetched rows. It uses two mask bits and a common layout for the left
table. Each endpoint slot contains activity, coverage and an $R$-bit
rank. Skip $A$ bits before the first slot and $B$ between slots.
[Row.bounded](URMPostorderTrialFacts.lean) restores the row and unary
inputs. For classification with $H>0$ use $P_0=A+B+R+13$ and
$T_0=3A+3B+5R+16+H+1$. The worker retains the action and close bit.
[Branches.combine_eq](URMPostorderTrialBranches.lean) recovers
the ordinary ordered alternatives with pass and forest scan results
as parameters. [Close.transfer](URMPostorderTrialClose.lean) derives
the next arity and switches operand tapes after accumulation. Empty
tables and single empty rows have different encodings. A separate
[service proof](URMPostorderGraphSession.lean) connects the two operand reads, list update
and physical close across every offer. [The terminal scan](URMPostorderGraphPacketReply.lean)
generates the zero key and padding clock from the run, with a separate
presence bit even when all stored coefficients cancel.
[The typed construction](URMPostorderGraphOrdinal.lean) implements the ordered recurrence for
decodable fixed-width rows and bounded local lists.
[Response.typed](URMPostorderGraphResponse.lean) charges gate setup,
operand and command reads and [first-hit insertion](URMPostorderGraphSplice.lean).
[Degree.root](URMPostorderGraphDegree.lean) verifies the signed sum
of selected records. [Rival.certificate](URMPostorderGraphRival.lean)
compares degrees for two supplied choices. [Reference.optimum](URMPostorderGraphReference.lean)
proves the signed maximum by testing every candidate against all
subfiles. Duplicate choices do not affect the maximum. The reference
gives no multiplicity theorem.
The [ordered forest rules](URMForestOrdered.lean) preserve keys and
score increments when the coefficient ring changes. [Ordered.tables](URMForestTables.lean)
then preserves whole tables in order. One instance keeps just the
signed score. [Mass.model](URMForestMass.lean) instead carries a ring
element, multiplying on extension and adding on tied scores. A zero
sum at a present key still yields a present row. The [packet capacity](URMForestRoom.lean)
allows $(m+1)^2$ bits beyond the score for $m$ records.
[Residue.run](URMForestExecute.lean) uses them for a residue modulo
$2^{(m+1)^2}$. The [packet reader](URMForestDirect.lean) preserves
the unused suffix. [Residue.recover](URMForestDigits.lean) identifies
its base-$2^{m+1}$ digits with the polynomial coefficients.
[The graph specification](URMForestHistogram.lean) applies to both
the packed result and the optional objective returned by the
[measured signed controller](URMForestRipple.lean). Only the packed
version gives multiplicities. Its arithmetic is still inside calls.
See the [proof map](../../../lean/docs/general-urm-treewidth.md#pending-jobs-and-signed-optimization).

### Full endpoint cells and the solver

Fix a matching $M$. An endpoint cell in [URMRootMass](URMRootMass.lean)
is a weak order on its saturated vertices, constant on pairs, that
admits a full greedy witness at every node. Each order is counted
once, with the witness existential inside the test. By
[`full_iff`](URMSubtreeWitness.lean) the test is the rank certificate.
[URMEndpointOrders](URMEndpointOrders.lean) expands an order on the
edges of $M$ along the incident-edge map. Reading one endpoint per
edge inverts this map on agreeing orders and preserves $g$, the
number of levels. The resulting signed sum uses
$(-1)^{|M|+g}=(-1)^{|M|-g}$. The canonical peeling indicator and
the batch recursion thus give the same answer for each matching.
The theorem `conditioned_card` filters by any matching predicate and
both masks.

For a signed score $w$, [URMScoreCells](URMScoreCells.lean) sums
$(-1)^g(-X)^{|M|}$ over full cells at that score satisfying the masks.
Its coefficient of $X^i$ counts the uniquely restricted matchings
of size $i$ at $w$. This is a mathematical reference sum. It can
enumerate exponentially many matchings.

[`solve_of_cells`](URMRootReduction.lean) assumes all requirements are
graph edges and separates two statements about the numbered program.

1. `Witnessed` supplies agreeing ranks and a safe full run for the
   same matching that explains each surviving position.
2. `Balanced` identifies the unaggregated sum at every score with the
   signed endpoint polynomial at that score.

The [terminal proof](URMCutWitness.lean) now supplies the first
statement. It recovers a successful rank assignment for
each forced history, even if the total signed mass at that weight
is zero. The converse [constructs a history](URMCutComplete.lean)
for any supplied successful assignment. Consequently
[`solve_optimal`](URMCutOptimum.lean) needs neither balance nor a
nonzero coefficient to obtain feasibility and the optimum weight.
[`solve_of_balance`](URMCutWitness.lean) uses the second statement
for the size histogram. [`numbered_balance`](URMLevelSolver.lean)
now supplies it for all valid decompositions under the mask hypothesis.

### One visible merge at a time

Mark the ordered list of distinct classes on each side by a Boolean
per class. A true bit means some pin has that value. For each full
weak merge record which sides of every step have a pin. A tie with
one pinned side appears as that side alone. A step with no pinned
side disappears and incurs one minus sign. Keep the list positions
separate when several full merges have the same projection.

In [URMFiber](URMFiber.lean), `collapse` compares the signed sum
against any integer function of this projected path with the sum for
the two pinned subsequences. The multiplier is $(-1)^{p+q}$ for
$p,q$ free classes on the respective sides. When only one head is
free, taking the pinned head alone and tying the two heads leave the
same visible prefix and opposite signs in the residual sums. When
both heads are free, the two single steps give the product sign and
the tie gives its negative.

[URMVisibleMerge](URMVisibleMerge.lean) specializes this to a single
visible path. Write $H_{w,z}$ for the function returning $z$ on $w$
and zero elsewhere. For a first visible move $x$,
$H_{yw,z}(xp)$ equals $H_{w,z}(p)$ when $x=y$ and vanishes otherwise.
The new `advance_hit` uses this equality before summing any suffixes.
On all-pinned inputs `visible_hit` expands one merge step, with a
separate case for an empty opposite chain. Only the matching step
remains, and induction gives $z$. Applying `collapse` now gives
`fiber_hit`. The coordinator's bakkie check on `02ae50928051`
no longer reported the three earlier dependencies. It stopped with
one `sorryAx` report, for `weave_mass`.

Sort the distinct code values and mark each by the
sides containing it. These values are exactly the old terminals and
occurrence ranks exposed by the join scan. Given chains with the
corresponding pinned subsequences, `join_fiber` charges the projection
sign of that branch, or zero on rejection, times the two child signs.
[URMClassMerge](URMClassMerge.lean) retains the labels of the classes.
Every chain with the given two restrictions occurs once. A step
records a left class, a right class or both. The revised proof of
`weave_mass` uses `mark_weave` to align the lists before summing.
For each chain $u$ with marked path $p$, the guard either accepts
and contributes $(-1)^{h(p)}z$, or rejects and contributes zero.
In both cases this equals $(-1)^{h(p)}H_{w,z}(\mathrm{picture}(p))$,
where $h$ counts empty steps. No positions are identified when
their projections agree. Applying `fiber_hit` gives the result.
The coordinator's run at `f101dedcedc2` cleared the earlier
`weave_mass` report but exited 1 with `sorryAx` on `chain_ext`,
`payment_eq` and `chain_mass`. The fresh build through
`URMPostorderCarry` cleared those three reports and `weave_mass`.

[URMPinnedChains](URMPinnedChains.lean) projects each step to its
numeric labels, deleting empty steps. The new `readChain` consumes
a head from the indicated list on a single move and from both lists
on a tie. Induction recovers any chain from its two restrictions
and its directions. Thus `chain_ext` holds even for repeated labels.
When the child pin lists are the two restrictions of the sorted
code, `payment_eq` identifies the numeric guard with the direction
guard. A visible tie with unequal numbers cannot equal a code step
with one common value. The pin hypotheses matter even with no ties.
Every member of the weave has the required restrictions, so
`chain_mass` replaces the payments position by position and applies
`weave_mass` to the resulting sum.

[URMCodeFibers](URMCodeFibers.lean) specializes the sum to the
numbered join sign and to insertion of a singleton new pin, including
a tie with a hidden child value. For a successful join,
[URMRankLoss](URMRankLoss.lean) counts the distinct live values in
the emitted row before canonicalization. If $a$ values were exposed
and $k$ survive, the emitted sign is $(-1)^{a-k}$. Rank indexing
preserves equality even with padding. [URMClassProjection](URMClassProjection.lean)
combines this with the $g-a$ hidden steps of a full chain of length
$g$. Thus the left side of `projected_mass` uses the direct sign
$(-1)^{g-k}$. This labelled calculation assumes the two pin lists.

**Unchecked circuit extension.** The [circuit recount](URMForestRankCheck.lean) moves both the
loss and the labelled sum to the canonical key of each successful
join trial. The [pin bijection](URMPinTransport.lean) preserves
$k$. Replacing the sign by $(-1)^{a-k}$ computed from that key
and the code gives the same ordered list over any commutative
ring. Rejected trials contribute no row. Equal keys can have
different signs, so this comparison takes place before collection.

For a [unary projection](URMForestRecountUnary.lean) count the
distinct live ranks of the child. At a forget count the old
terminal, and at an edge use the fact that the new occurrence
can only copy an endpoint rank. If the count drops from $a$ to
$k$ use $(-1)^{a-k}$. Retain the factor $-X$ and the score
increment on the selected branch, and apply both masks as before.
The [instruction induction](URMForestRecountPlan.lean) leaves
the leaf and introduction unchanged and substitutes equal
functions in the other three cases. Equality of plans gives
equality of histories and collected tables even on a zero sum.
The [root comparison](URMForestRecountRoot.lean) uses both
polynomials and packed digits. The [restricted comparison](URMForestRecountIndex.lean)
preserves the fiber count, so the same exclusion-first bijection
and its inverse apply. It checks the signs independently of the
sign field but shares the trial rows and success tests. The
recount is a specification and adds no gates to the implementation.

### Visibility at every level

A profile lists all distinct levels in increasing order. A one means
some live token copies that level. A history carries a list of profiles,
with a separate position for each merge, including repeated profiles.
The leaf carries one empty profile. This reference can be exponential.

* [URMPinTransport](URMPinTransport.lean) gives a bijection on live
  pins preserving comparisons under canonicalization. The distinct
  code values on each side of a merge correspond in order to that
  child's ones. [URMInsertRanks](URMInsertRanks.lean) accounts for
  the new active singleton, including equality with an old pin.
* [URMSurvivors](URMSurvivors.lean) reads the surviving set $K$ on
  the scan's input scale. The exposed set $A$ includes the old slot
  at a forget. An active edge adds no distinct rank. The canonical
  output has $|K|$ distinct live ranks and factor $(-1)^{|A|-|K|}$.
* [URMProfileMerge](URMProfileMerge.lean) interleaves both full
  profiles, retaining paths with the code's visible directions.
  Each step gives one bit, set if either side supplies a pin.
  [URMProfile](URMProfile.lean) replaces each one by the membership
  bit of its exposed value in $K$, preserving every old zero position.
* [URMProfileHistory](URMProfileHistory.lean) and
  [URMProfileBranches](URMProfileBranches.lean) use the numbered
  branch lists. In [URMProfileProgram](URMProfileProgram.lean),
  `Bundle.expansion` recovers every history in list order. For $d$
  selections its coefficient is $(-X)^d$ times the sum of $(-1)^f$
  over profiles with $f$ zeros each. This sum is a unit, so each
  history has a profile position.

At a valid root there are no ones. [URMProfileCensus](URMProfileCensus.lean)
forms the multiset of pairs $(d,g)$ at each weight, reading $g$ as
the profile length. Summing $(-1)^g(-X)^d$ gives the expanded polynomial
at that weight. The reference reads the same statistics from full
endpoint orders. The predicate `SameCensus` requires a permutation
between the two lists at every weight.

[URMCensusSolver](URMCensusSolver.lean) uses this comparison to get
`Balanced`. Even inclusion of supports gives `Witnessed` at the empty
root. The matching from the reference position has the correct weight
and size, and all root coverage bits are zero. It need not recover the
private decisions of that particular derivation. The direct terminal
proof works on the individual forced lists before their concatenation.

### Fixing one matching

Assume a valid supplied decomposition and require only graph edges.
The allowed set may contain nonedges. [URMMaskSplit](URMMaskSplit.lean)
splits the actual list at one introduced edge by erasing it from
the allowed mask in one program and inserting it into the required
mask in the other. A conflict can give an empty list. Freshness at
introduction and disjointness at joins isolate the one branch point.
[URMMaskFamily](URMMaskFamily.lean) gives the corresponding disjoint
partition of matching candidates. Iterating in [URMPartition](URMPartition.lean)
gives a permutation of the bundled list, and also of the original
signed histories, with the concatenation of runs in which both masks
are fixed to a matching $M$. Equal outputs retain all their positions.
An unselected active edge still enters the scan.

In [URMForcedSelection](URMForcedSelection.lean) the local selection
is $M$ intersected with the introduced edges. This determines coverage,
weight and degree. Activity is global. [URMActiveReverse](URMActiveReverse.lean)
recovers the bit erased at a forget because coverage is necessary
for an active vertex, inactive slots are uncovered and no outside
edge can match the departing vertex. [URMGuided](URMGuided.lean)
pulls agreement with $V(M)$ back through every operation. At the
empty root prescribing each new activity by $V(M)$ preserves the
entire forced list in order. [URMEraseWeights](URMEraseWeights.lean)
sets all objective weights to zero while leaving every state, degree
and profile list unchanged.

For fixed $M$, `ExactLevels` asks for equality of two multisets of
natural numbers. On one side take every profile length in that
prescribed zero-weight program. On the other take the number of
levels of each successful dense endpoint order in `Graph.cells`.
[URMFixedLevels](URMFixedLevels.lean) restores $|M|$ and the weight of
$M$ on each block. Hence [URMGuidedSolver](URMGuidedSolver.lean)
reduces `SameCensus` for all objectives and masks to `ExactLevels`
for every graph matching. The converse follows by fixing both masks
to $M$, taking zero weights and projecting onto the level count.
For a particular query `solve_guided` needs the comparison only for
its admissible matchings.

### The labelled census

[`labelled_root`](URMLevelSolver.lean) states the comparison before
forgetting the labels. For any graph matching and any weight function
there is a list of triples consisting of a bundle, one of its profiles
and a rational vertex assignment. The bundle/profile projection is a
permutation of all the forced positions. Mapping the assignments to
dense endpoint orders gives a permutation of `Graph.cells`. At each
position the number of levels is the length of that profile. In
particular `exact_levels` covers every successful matching
as well as the empty and rejected cases.

The intermediate comparison [`Book`](URMLevelBook.lean) only needs to
cover restrictions of global successful ranks. It also requires that
two different positions have different orders on the full active
ground of the piece. [`Frame`](URMLevelFrame.lean) identifies each
profile with the membership bits of the actual live set in the sorted
full value set, including all private levels. The terminal proof
ensures the former is a subset of the latter. Relabelling by any
assignment with the same comparisons preserves the profile.

[`matching_weave`](URMLevelMix.lean) recovers the list of paths as
a projection of distinct words, with a direction and the consumed
child bits at each step. For given child lists, the directions alone
determine the word. Consider two placements of the full levels with
the same direction list. Match the two sorted unions in order.
[`route_align`](URMLevelRoute.lean) shows that this maps both side
sets simultaneously. Its restriction to either side is the only
increasing bijection between the respective value sets. Thus every
vertex rank is forced up to the same common relabelling. Conversely
the full labelled order recovers the two restrictions and the word.
For the visible word the same argument fixes every code comparison
on the pins. Indexing by counts of smaller tokens makes the two
[codes](URMLevelCodes.lean) identical, even with shared bag slots.

In the [join](URMLevelJoin.lean), give full steps increasing rational
coordinates, rescale the two children to those coordinates and align
the visible code. Both assignments agree on the overlap because every
shared active vertex supplies a bag pin. Patch and apply the scan
comparison. [Projection](URMLevelOrder.lean) updates the ones by
membership in the retained set. For the reverse direction the child
labels can be moved to the actual global certificate. Its ranks
determine the full directions, its visible code is listed and the
certificate passes the branch guards. An active introduction uses
the same calculation with a singleton. At edge and forget nodes
the order is unchanged and a fixed child position has at most one
output. [`guided_book`](URMLevelProgram.lean) composes these facts
on the actual lists. Disjointness is proved on labelled orders even
when histories or profiles repeat.

At the root, [`dense_unique`](URMLevelDense.lean) uses surjectivity
onto the initial interval of levels. Agreement in all comparisons
then implies equality of orders. The labelled permutation gives
`numbered_census` and hence `numbered_balance` at every weight.
[`solve_histogram`](URMLevelSolver.lean) applies this identity to
the maximum score. These results passed the fresh build, axiom
checks and kernel replay on bakkie.

### Integer sizes (UNVERIFIED Lean draft)

Write $b=t+1$, $C=1+(7b+2)^{7b+1}$ and
$H=(\lfloor\log_2(b+1)\rfloor+4)(7b+1)+1$. For a scheduled subtree
of $d$ instructions there are at most $C^d$ histories. Each has a
matching $M$ and a term $\pm X^{|M|}$. Reading a stored row via its
key therefore gives degree at most $\lfloor |V|/2\rfloor$ and each
coefficient has magnitude below $2^{Hd+1}$. For $m$ introduced edges
of magnitude at most $2^B$ the stored weight has magnitude at most
$m2^B$. At a join with children of sizes $d_1,d_2$, any $q$ products
of their stored coefficients sum to magnitude at most $qC^{d_1+d_2}$.
These statements do not require cancellation within a matching.
They leave the full cost of table evaluation open.

[URMTermBudget](URMTermBudget.lean) and [URMPartialBuckets](URMPartialBuckets.lean)
also treat the temporary buckets. A signed monomial costs one term.
Budgets add for sums and multiply for products. The raw contribution
after combining the child tables with a branch costs at most $C^d$
terms. A probe after collecting any suffix sums at most $S^2C$ such
contributions, where $S=(4b+2)^{15b+2}$. Put
$J=(\lfloor\log_2(b+1)\rfloor+3)(15b+2)$. Then $S\le 2^J$ and
every coefficient of each partially collected entry has magnitude
below $2^{2J+H+Hd+1}$. This estimate also covers losing scores that
would disappear in the completed table.

[URMTemporary](URMTemporary.lean) and [URMStorage](URMStorage.lean)
give a common allocation for temporary rows, with $d+1$ coefficients
and score magnitude at most the sum of absolute weights introduced
in the subtree. [URMValueCalls](URMValueCalls.lean) counts one value
product per unary emission and two per join emission. Collecting $q$
emissions to $s$ keys makes exactly $q-s$ calls to the value competition.
At supplied prices $P,A$ respectively, the total is bounded by
$DS^2C(2P+A)$ before the root probe. Bit costs for these operations
and the remaining table processing require a separate argument.
The bounded version below avoids storing coefficient arrays.

## 5. Subset reference (UNVERIFIED Lean draft)

Fix required edges $R$ and allowed edges $A$. For any candidate $M$,
give the optimizer unit weights with selectable mask $M$. A value of
$|M|$ is equivalent to unique restriction of $M$, since only $M$ itself
can attain that cardinality within the mask. The probe retains every
input edge in the graph. For a query with masks $Q,D$, enumerate the
subsets of $D$ containing $Q$ and apply the probe and a fixed filter.
This reference incurs exponential cost in $|D|$.

For weighted optima use the required-edge bonus from the optimization
report. Keep the original constraint $R\subseteq M\subseteq A$ and the
original optimum of the bonus objective fixed throughout all queries.
An infeasible requirement gives an empty family. Otherwise the bonus
is constant on the feasible family and the selected maximizers are
exactly the signed optima. To rank a member, visit the decision list
in order and add the number of completions excluding each edge that
the member includes, updating the masks at every decision. With a
list covering $A\setminus R$, this inverts exclusion-first unranking.
The draft in `URMBestOracle.lean` relates these counts to the bridge
sum.

### Queries using the numbered table

[`tableCount`](URMLevelIndex.lean) uses the polynomial returned by
the numbered solver. Fix the original masks $R,A$ and optimum $w$.
Intersect an additional query $Q,D$ by using $R\cup Q,A\cap D$.
A requirement missing from the introduced edge set gives zero.
An infeasible query or a smaller restricted optimum also gives zero.
Otherwise use one coefficient for a prescribed size, or evaluate at
one for all sizes. `tableCount_card` proves the corresponding fiber
cardinality whenever $w$ bounds all original feasible
weights. `table_indices` gets that bound from the original result
and applies the exclusion-first bijection and both inverse laws.
The Lean definition uses the noncomputable polynomial interface.
It supplies no implementation cost or source of random bits.

### Bounded residue queries and value gates

Fix $m$ introduced edges at the root and put $R=2^{m+1}$,
$k=(m+1)^2$. [Radix.packed](URMRadixSolve.lean) runs the existing
numbered evaluator with the residue of $R$ modulo $2^k$. The
objective stays a signed integer. In particular, a vanishing
residue never makes a row infeasible. [URMRadixMap](URMRadixMap.lean)
commutes a ring homomorphism with raw emissions, ordered collection,
the table and the probe. It applies here by evaluating an integer
polynomial at $R$ and reducing the result. The solver itself takes
a ring element and needs no polynomial evaluator.

By the histogram identity the result at any feasible call represents
$\sum_{M\in\mathcal F} R^{|M|}$ for its optimum family $\mathcal F$.
There are at most $2^m$ subsets, so this natural sum is below
$R^{m+1}$ and every coefficient is below $R$. [URMRadixDigits](URMRadixDigits.lean)
proves the division and remainder formula by peeling off one size
class at a time. Negative and oversized intermediate values reduce
freely. Only the final sum needs a no-wrap argument. This works
also for the empty graph. [URMRadixIndex](URMRadixIndex.lean)
sets out-of-range fields to zero and adds the fields for all-size
counts. `count_eq` identifies the entire conditioned count function
with `tableCount`. `indices` gives the bijection and inverse laws
on the same covered decision lists.

[URMRadixStorage](URMRadixStorage.lean) transfers the exact score
bound through the ring map for raw emissions and every suffix table.
A subtree with $m_x$ introduced edges of magnitude at most $2^B$
can use the root modulus throughout. Its score magnitude stays
below $2^{\lfloor\log_2 m_x\rfloor+1+B}$ with log term zero at
$m_x=0$, and its residue uses at most $k$ bits.

[URMRadixWork](URMRadixWork.lean) combines the earlier counts.
Use $b=t+1$ and the $J,H$ above. Write
$$
  T=(\lfloor\log_2(b+1)\rfloor+4)(21b+2),\qquad
  L=2J+H+T+4 .
$$
`work` charges setup, child loops, raw visits, cut trials, candidate
keys and permutations, collection tests, the full function domain
for key enumeration, value calls at unit price, and a scan of each
finished table to cover lookup. `batch` bounds the total by
$qD2^L$ on any list of $q$ mask inputs with $D$ nodes each.
The list may record adaptive calls.

[URMRadixAdder](URMRadixAdder.lean) counts one per binary XOR,
AND and OR with free wires, fan-out and constants. A little-endian
adder needs $5k$ gates, including the final carry that is discarded
in the ring. [URMRadixProduct](URMRadixProduct.lean) doubles a
partial product and adds a masked multiplicand for each bit.
`word_ops` states both identities on arbitrary input wires, with
$11k^2$ gates for multiplication. [URMRadixGates](URMRadixGates.lean)
takes the two external score flags, masks both inputs and sums in
$7k$ gates, including ties. `scheduled_gates` budgets at most
$D2^{2J+H}(33k^2+7k)$ for residue arithmetic through collection,
allowing an extra multiplier for each local factor. The budget
excludes score computations, control, addressing and root lookup.

### Signed wires and output fields

For the entire tree take $h=\lfloor\log_2 m\rfloor+1+B$, counting
the logarithm term as zero when $m=0$. Store score $z$ as $z+2^h$
on $s=h+1$ bits. [URMRadixScore](URMRadixScore.lean) adds two
encoded scores, then adds the bias once more modulo $2^s$. This
restores one bias and uses $10s$ gates. With $x,y$ the unsigned
encodings, the final carry of $x+(2^s-1-y)+1$ tests $x\ge y$.
Both directions together cost $12s$, setting both flags on a tie.
Select the score with two XORs and one AND per bit, reusing the
first flag. The residue uses both flags so the two masses add on
a tie even when the result is zero.

[URMRadixScoreValue](URMRadixScoreValue.lean) charges $10s+11k^2$
for a product and $15s+7k$ for a competition. With the same extra
residue multiplier per local factor, `scheduled_value_gates` gives
$$
  D2^{2J+H}(33k^2+7k+35s).
$$
This includes the preceding residue subtotal. It prices the value
calls at the established gate counts. The branch lists and key
operations are still supplied by the numbered routines. Input
conversion, control, addressing and final lookup are outside this
gate budget.

[URMRadixScoreRows](URMRadixScoreRows.lean) compares ordered lists
by decoding each row, with a bound on the absolute score of every
entry. A bind adds its allowances. A competition inherits the
score of one input. [URMRadixScoreTable](URMRadixScoreTable.lean)
applies this to the compiled tree, loading only local branch outputs.
Values stay on wires between the two binds of a join and through
right-to-left collection. The table keys are distinct, so the first
hit decodes to the same answer as `Radix.packed`, including absence.

[Circuit.wire_histogram](URMRadixScoreFields.lean) states the result
directly for the output wires on a valid root with graph-edge
requirements and weight magnitudes at most $2^B$. The objective
decodes to the optimum. For $0\le i\le m$, take the $m+1$ wires
starting at offset $(m+1)i$ from the low end. Their unsigned value
counts the size-$i$ optima. Splitting a bus after $d$ bits gives
the low value plus $2^d$ times the remaining value. Applying this
twice proves the digit formula using fixed wiring.

[Residue.wired and gates](URMForestWires.lean) specialize the
value circuits and gate count to the emitted separator program.
Each packet weight has magnitude at most $2^u$ directly from
its $u+1$ signed bits. The biased objective on the wires and the
two's-complement objective in the packet agree after decoding.
The gate count excludes local list generation and routing.

The [paper](../../../preprints/general-urm-treewidth/paper.tex)
gives a written bit-time implementation on a supplied decomposition.
It enumerates arrays directly in order, scans small arrays for
each predicate and each reduction step, and compares keys by
sequential insertion. Residue arithmetic needs at most $O(k^2)$
bit operations per product by shifted additions. Even whole-memory
scans for address access incur only a polynomial in the work and
input sizes. This yields the claimed exponent for polynomially
many calls. The Lean bound counts local work units. A refinement
to these bit operations and their costs remains open.

### Fixed circuits for conditioned queries (PARTIAL, Lean UNVERIFIED)

Fix a valid nice decomposition, $m$ introduced edges, the width
parameter, and the input weight bound $2^B$. Use $s,k,J,H$ above.
[Static.network](URMStaticPlan.lean) builds a list of keys and
expressions before receiving either the masks or the weights.
A skip uses the complement of its required bit. A take uses the
allowed bit and the biased weight bus. All signs and residue
factors are constants. Each [term](URMStaticTerm.lean) carries a
presence bit. The two masks can disable both branches.

There are two distinct comparisons.

* [Static.network_aligned](URMStaticShape.lean) compares keys with
  the run that allows everything, requires nothing and has zero
  weights. The corresponding expansion lemmas also compare the
  ordered lists before grouping. This gives the size bound even
  for a query with no enabled root. Repeated positions count in full.
* [Static.network_eval](URMStaticPlan.lean) compares evaluations
  against every continuation with the actual masked sparse run.
  Disabled entries contribute absence. If keys $x,y,x$ are collected
  from the right with the last position disabled, the circuit keeps
  $x$ first. Removing disabled positions before collection puts $y$
  first. [Static.fold_group](URMStaticRows.lean) uses distributivity
  and associativity to compare the results under either ordering.
  The [allowance proof](URMStaticRange.lean) fits the whole program
  into the same score width.

The [circuits](URMStaticGates.lean) always evaluate the score and
residue operations. Products AND the presence bits. A competition
ORs the presence bits and uses two further selections across both
buses to bypass the ordinary winner if just one input is present.
Both-present ties still add masses, even when their sum vanishes.
Products cost $10s+11k^2+1$ and competitions cost $21s+13k+1$.
Allow one more XOR per emission for a possible skip. No local
residue multiplication is needed because the factors are fixed.

[Static.Built](URMStaticDAG.lean) records a sequence of operations
and the results available for reuse. [Collection](URMStaticGroup.lean)
adds at most one competition per emission. Both join products are
charged. [Static.fixed_histogram](URMStaticCost.lean) chooses a
construction first, with a gate budget
$$
  G_* = D2^{2J+H}(22k^2+13k+41s+4).
$$
It then quantifies over all inputs with graph-edge requirements and
the stated magnitude bound. The presence bit gives feasibility, the
signed bus gives the maximum and the fixed fields give all counts.

[Static.lower](URMStaticCode.lean) realizes the construction by
numbered instructions. With $j$ results available an operand can name
a register in $[0,j)$, a constant or an input projection. Each
instruction adds one register and costs at least one gate. A
[sequential replay](URMStaticScan.lean) finds register $i$ after
$i+1$ cell visits starting at the newest result. With $r$ instructions
the two reads per step and the final output read take at most
$2\sum_{j<r}j+r=r^2$ visits. A direct operand takes no register visit.
[Static.machine_exists](URMStaticSolver.lean) combines $r\le G_*$
and the two resource bounds with equality to `packed`.
`machine_indices` uses the same program for all conditioned calls.
Its nonedge requirement test, field sums, comparison to the initial
score and navigation of the index are external to the gate budget.
Those gate and register bounds concern the supplied program. The
next construction accounts separately for its binary representation
and evaluation, including the index arithmetic on graph edges.

### Program bits and input routing (PARTIAL, Lean UNVERIFIED)

Fix the same tree, weight bound and a numbering of its $m$ introduced
edges. The [input](URMRoutingInput.lean) has $m(2+s)$ bits. A record
contains the required bit, allowed bit and biased weight. Filling in
false masks and zero weight elsewhere preserves the schedule because
every edge instruction reads one of these positions. The guarantee
for the graph requires that no required edge is missing.

Let $c=1+s+k$ be the cell width. A [pin](URMRoutingPin.lean)
following $j$ results occupies $c+m+j$ bits. Start with a literal
cell. A bank of $m$ switches can override its flag and weight with
the allowed bit and weight of an input. A second bank of $j$
switches can replace the entire cell with an earlier output. All-zero
controls retain the literal. For a register or edge reference one
control is set. [Routing.route](URMRoutingMux.lean) processes the
highest position first, giving a total interpretation even to
multiple set bits.

A [block](URMRoutingBlock.lean) has two opcode bits and two pins.
Compute a product and competition from the two reads. In parallel
use another $m$ switches on the left edge controls to pick the
required bit with the left literal data, then invert the bit.
Select the arithmetic outcome and then the skip override. Append
an output pin after all $r$ blocks. [Layouts](URMRoutingLayout.lean)
recover the fields from their fixed wire offsets. The induction in
[evalBits_value](URMRoutingTape.lean) gives agreement with the indexed
program for every bank.

With $P=10s+11k^2+1$ and $A'=21s+13k+1$, the exact
[resource formulas](URMRoutingCost.lean) are

$$
\begin{aligned}
 U(r)&=r^2+2r+(2r+1)(c+m) &&\text{program bits},\\
 F(r)&=r(P+A'+1)+3c\bigl(r^2+(3m+2)r+m\bigr) &&\text{binary gates}.
\end{aligned}
$$

There are $3m+2j+2$ full switches at block $j$ and $m+r$ for
the last pin. Each costs $3c$ gates. Both formulas include $r=0$.
[Routing.routed_histogram](URMRoutingSolver.lean) bounds these
quantities by $U(G_*)$ and $F(G_*)$ for the chosen tape.

### Ranking and unranking on bits (PARTIAL, Lean UNVERIFIED)

Use $d=m+1$ bits for a count or index. An extra mask pair $Q,D'$
is combined with the original masks by $m$ ORs and $m$ ANDs.
The [probe](URMRoutingProbe.lean) runs the evaluator and compares
the score with the initial optimum in both directions. Two ANDs
combine the comparisons with presence. Mask and [sum](URMRoutingFields.lean)
the $d$ fields at cost $6d^2$, then [mask the result](URMRoutingScalar.lean)
by the conjunction. Set every size bit for the total, one for an
individual size or none for a size above $m$. At any feasible
root the sum of all fields is at most $2^m$, so every partial sum
fits. [Routing.probe_spec](URMRoutingCount.lean) compares the count
with `Radix.count` for $Q$ contained in the introduced edges.
The price is
$$
 C(r)=2m+F(r)+12s+2+6d^2+d.
$$

The [index circuits](URMRoutingWalk.lean) make one probe for
exclusion at each of $\ell$ fixed edge positions. The
[subtraction carry](URMRoutingBalance.lean) signals inclusion
when the index is at least the exclusion count. Select the low
difference on inclusion and retain the original index otherwise.
Ranking reads the target membership bit, masks the exclusion count
by it and adds to the rank of the suffix. Every suffix fits when
the full rank fits. Each direction switches both extra masks. With
one initial evaluation already included, the prices are

| Direction | Binary gates |
|---|---|
| Unrank | $F(r)+\ell(C(r)+6m+9d)$ |
| Rank | $F(r)+\ell(C(r)+6m+6d)$ |

[Routing.routed_indices](URMRoutingIndex.lean) uses the
[two simulations](URMRoutingMaps.lean) and [inverse laws](URMRoutingInverse.lean)
with $r\le G_*$. The initial optimum must exist. The decision list
may repeat edges and must cover $D'\setminus Q$. A further
restriction can have no solutions, in which case there is no
legal index. Only introduced edges supply decision positions.

The model allows free constants, wires and fan-out. The following
construction supplies the tape used by the evaluator.

### Direct assembly and serialization (PARTIAL, Lean UNVERIFIED)

[Assembly.build](URMAssemblyTree.lean) threads one instruction
sequence through the supplied nice tree in postorder. The induction
invariant relates every table entry to its expression in the fixed
network for all settings of the ports. A [source](URMAssemblyRef.lean)
can be a literal, a take input or a result identified by its absolute
instruction number. Before instruction $j$, number $i<j$ becomes
register $j-1-i$. A push shifts the register by one and preserves
the value. The left table at a join therefore survives the whole
right traversal without a copy of the expressions.

Each [job](URMAssemblyJobs.lean) consists of a local factor and at
most two child references. The [expansion](URMAssemblyExpand.lean)
preserves the unrestricted key order, including duplicate emissions.
The [fold](URMAssemblyCollect.lean) processes the suffix first.
Emit a skip if needed, then multiply from right to left. A join
uses two products and has no skip. An edge uses one product and
at most one skip. [Insertion](URMAssemblyInsert.lean) emits a
competition at the first equal key or appends the reference on a
miss. The number of probes equals the earlier `collectionTests`
counter summed over the unrestricted schedule.

[Assembly.prepare](URMAssemblyMachine.lean) selects the root source.
[Assembly.generate_spec](URMAssemblyTape.lean) applies the histogram
and both inverse laws to the resulting program string for any edge
numbering. [Assembly.checked_spec](URMAssemblyOrder.lean) chooses
the lexicographic numbering of the sorted endpoint pairs. It tests
the initial requirements against the introduced edges. A failure
implies no matching at any weight. Otherwise all positions in order
suffice for any extra mask pair on those edges.

The [edge selectors](URMAssemblySelectors.lean) can be generated
by comparing against the forward edge array. [Assembly.serialize](URMAssemblyStream.lean)
starts with the output pin and prepends the records from newest to
oldest. It produces the same bit list as the tape layout, with
$(2r+1)m+r^2$ selector positions, $2r$ opcode bits and $(2r+1)c$
literal bits.

Write $W=S^2C$ for the per-node bound on incoming rows and
$A=2J+H$, so $S\le W\le 2^A$. With $D$ nodes the generated
program has $r\le 3DW$ instructions. Its collection counter is
$p\le DWS$. With $a=9$ for unranking or $6$ for ranking, put
$$
  \Phi_a(r)=U(r)+F(r)+\ell(C(r)+6m+ad).
$$
Here $C(r)$ denotes the probe price. The [combined estimate](URMAssemblyCost.lean)
uses the nonnegative coefficients of this quadratic in $r$ to give
$$
  p+\Phi_a(r)\le (D+\Phi_a(3D))2^{2A}.
$$
The three counters measure comparisons, bits and gates. The following
draft refines the key costs and counts specific list accesses.

### Interpreting the serialized records (PARTIAL, Lean UNVERIFIED)

The [reader](URMSequentialBits.lean) consumes a fixed number of bits
and returns the unused tail. On a serialized record followed by any
suffix, the result recovers both. [Sequential.sweep](URMSequentialSweep.lean)
visits the head first and applies the switch after the recursive call.
This implements the least-index priority of the selector circuit for
arbitrary controls. Each operand makes a complete pass over sockets
and then over stored cells. The skip path makes one further socket
pass. Each instruction prepends one cell, newest first.

[Sequential.executeList_spec](URMSequentialProgram.lean) identifies
the stack bits after every prefix and the exact unused program suffix.
The [final pass](URMSequentialEval.lean) consumes the output pin and
writes the answer. For bank length $h=m(2+s)$ the measured reads
and writes are
$$
 R(r)=U(r)+(3r+1)h+r^2c,\qquad T(r)=(r+1)c .
$$
There are $2\sum_{j<r}j+r=r^2$ cell reads from the stack.
The formulas include $r=0$. The emitted answer and the answer
wires agree, including all data of disabled cells.

Each [conditioned call](URMSequentialProbe.lean) also reads the
original bank and writes the changed bank. [Both walks](URMSequentialWalk.lean)
accumulate the actual call counters. [Sequential.maps_spec](URMSequentialIndex.lean)
recovers the wired indexer, including its gate counts, and gives
$(\ell+1)R(r)+\ell h$ reads and $(\ell+1)T(r)+\ell h$ writes.
Write $X_\ell(r)$ for their sum. The scalar filter uses the answer
wires directly. [Sequential.program_spec](URMSequentialSolver.lean)
decodes the emitted answer on the generated list and gives both
inverse laws for the same family and coverage hypotheses as above.

The [extended bank](URMSequentialInput.lean) begins with $g$ bits,
one requirement for each unordered pair outside the introduced edge
set, including diagonal pairs. The [test](URMSequentialGuard.lean)
costs $g\le |V|^2$ reads and $g$ OR gates. On a hit it writes one
disabled cell without reading the program. Otherwise the unused
suffix is the original bank. [Sequential.checked_program](URMSequentialChecked.lean)
uses the sorted edge order with no initial subset premise. The
additional masks are subsets of the introduced edges. All the
graph conclusions assume the supplied valid nice tree and weight bound.

### Returning the tapes and advancing the decision (PARTIAL, Lean UNVERIFIED)

[HeadTape.first_set](URMHeadSweep.lean) replaces the return-time
switches. Keep a lock $l$ initially false and switch to the
current offer under $a\land\neg l$ for selector $a$. Set the
lock to $l\lor a$. All remaining records are still scanned.
Inductively a locked scan keeps the current cell and an unlocked
scan agrees with the old recursion on the unread records. A
[fresh register lock](URMHeadPlug.lean) gives register hits
priority over socket hits. The [second operand and skip](URMHeadBlock.lean)
use the banks and stack returned by the preceding passes.

At each [read](URMHeadRead.lean), push the consumed bit on a
second tape. Its reversed contents followed by the unread bits
recover the original source. After $k$ records of $d$ bits the
saved extent is at most $kd$. [Rewind](URMHeadPick.lean) restores
the original order, including arbitrary trailing bits. The
totalized reader pads an exhausted source with false without
storing that padding. Prices reserve the complete extents.
Each original read adds a move, a two-operation push and four
operations to reverse that transfer. Each selector adds a read,
a move and three lock gates.

The [serial switch](URMHeadMux.lean) runs the original three
gates per bit, including for disabled cells. Write both inputs
to ordered tapes, read them together, push the chosen bits onto
scratch and reverse them for the output ports. Including the
selector, the input writes, the paired pass, the return pass and
the delivery read gives
$$
 \delta_c=2+4c+(7c+1)+(5c+1)+2c=18c+4.
$$
For $c\ge1$ this is at most eight times the switch gates. The
paired pass assumes a common end test on equal-length tapes.

The [block loop](URMHeadCycle.lean) reads instructions in order.
Its [induction](URMHeadProgram.lean) recovers the original
registers and the unread program at every prefix. [Evaluation](URMHeadEval.lean)
exposes the final suffix before it restores the entire program.
[Release](URMHeadRelease.lean) pops the $rc$ register bits. The
following [closed charge](URMHeadFormula.lean) adds one move per
write, the return traffic, the selector operations and all
$J_r+2r$ serial switches, including the two opcode switches
per block. Here $J_r$ counts the offers and $h=m(2+s)$ as above.
$$
 J_r=(3r+1)m+r^2,\qquad
 E_r=7R(r)+T(r)+2rc+5J_r+(J_r+2r)\delta_c.
$$
A [conditioned call](URMHeadQuery.lean) restores the original
bank and releases the conditioned bank. This adds $7h+3h$ above
the earlier transfers. For $\ell$ decisions the additional charge
including [block and decision loop tests](URMHeadControl.lean)
is $(\ell+1)(E_r+r+2)+10\ell h$. The [guard](URMHeadGuard.lean)
adds $g$ head movements and one branch to its $g$ reads and OR
gates. The [estimate](URMHeadTotal.lean) follows from
$\delta_c\le8(3c)$, at least one bit per offered record and
$r+2\le2T(r)$. In terms of the old walk gates $G$, reads
$R_\ell$ and writes $T_\ell$, the sum beyond the guard fits
$12R_\ell+8G+5T_\ell$.

[Move one offset](URMForwardOffset.lean) from a suffix sum to a
running prefix word modulo $2^{m+1}$. Each side discards its
own carries. Neither mask update uses the sum. This permits
[ranking](URMForwardRank.lean) in forward order with no stack of
pending offsets. [Unranking](URMForwardWalk.lean) also updates
all counters on entry. [Agreement](URMHeadWalk.lean) covers every
decision list, including repeated positions.

For the [sorted list](URMPulsePositions.lean) use a [marker tape](URMPulseSource.lean)
holding $0^j1\,0^m$ before decision $j$. Draw and return its
first $m$ bits and prepend zero. AND the [complement of this
one-hot mask](URMPulseMask.lean) with the allowed bits. Reuse
the result for both exclusion and the mask update. OR the
one-hot mask with the required bits for the inclusion candidate.
The two existing switches select the next masks.
[Unranking](URMPulseDown.lean) therefore pays
$$
 P_m=2(m+1)+m(8m+2+3m)+2(2m+1)
$$
for construction, read and return, shifts, mask gates and release.
[Ranking](URMPulseUp.lean) adds $4m$ for writing and consuming the
target bits in order. The [terminal states](URMPulseRun.lean)
have no live marker or target bits. The [bound](URMPulseBudget.lean)
$P_m+4m\le4G+4$ follows from $G\ge 6m^2$ and $m\le m^2$.

The [shared evaluation](URMPulseSession.lean) scans the guard
once. On success, the first answer supplies the objective and
the restored tapes for the chosen direction. Its counters occur
once in that direction. On failure, the [bill](URMPulseBill.lean)
beyond preparation is $3g+1+2c$, including the disabled answer.
The [solver](URMPulseResult.lean) retains the same weight, validity
and mask hypotheses. The [combined bound](URMPulseUniform.lean)
uses this branch-specific bill. The marker replaces the position
list only for the full sorted walk. The extents of the block and
port layouts and the number of rounds are still supplied.

### Serial products, probes and decisions (PARTIAL, Lean UNVERIFIED)

Use $s=n+1$, $d=m+1$, $k=d^2$, $c=1+s+k$ and $h=m(2+s)$.
Count each push and pop as two operations, including movement.
The following costs add to the existing gates. The passes between
the ordered ports use end tests, local bits and separate stacks.
Only the counters in the specification accumulate work.

| Pass on $a$ bits | Construction | Added operations |
|---|---|---:|
| [Fork](URMSerialFork.lean) | Two tests, pop once, push twice and return both stacks | $F(a)=18a+3$ |
| [Add](URMSerialAdd.lean) or [select](URMSerialWords.lean) | Common end test, pop twice, push once and return one stack | $A(a)=12a+2$ |
| Compare | Add with complemented second input and carry one, keep the carry, release the low bits | $A(a)+3a+1$ |
| [Score sum](URMSerialWords.lean) | Add, fork with the last-bit flag as the [bias word](URMSerialConstants.lean), add again | $2A(a)+F(a)$ |

For the [multiplier](URMSerialMultiply.lean) reverse the $u$ bits
of the multiplier. A fork of the multiplicand makes a zero word
without changing the source. At each [step](URMSerialRound.lean)
read a bit $b$, fork the current word to double it by addition
and add the masked copy of the multiplicand. Both carries are
discarded. Reading the bits high first implements the original
recursion on the little-endian bus. Releasing the retained copy
gives $11au$ gates and
$$
 5u+1+F(a)+u(3+2F(a)+2A(a))+1+3a+1
 =60au+21a+18u+6
$$
additional operations. The formulas also cover empty words.

Each [score](URMSerialScores.lean) has five uses, one each for
addition, the two comparisons, selection of the winning score
and a presence bypass. Each [residue](URMSerialResidues.lean)
has three, for multiplication, the masked sum and a bypass.
The two comparisons are independent, so both masks pass on a
tie. The score and residue costs are $252s+43$ and
$60k^2+147k+24$. The [two outputs](URMSerialCells.lean) add
eight for the presence bits. Charging $8c$ for [input and output
transfers](URMSerialPorts.lean) gives
$$
 C=60k^2+155k+260s+83
$$
per [block](URMSerialBlock.lean). All four presence patterns
retain the exact output bits, including the left payload if both
arguments are absent in the competition. The [forward loop](URMSerialProgram.lean)
uses $r$ copies of this charge. The [final pin](URMSerialReplay.lean)
adds none.

The [bank pass](URMSerialBank.lean) writes the two changed flags
and the untouched [score bits](URMSerialSocket.lean) to scratch
while consuming a pair of mask bits per record. It leaves any
further input untouched. Restore the reversed bits directly into
the new bank. Including [port delivery](URMSerialChange.lean)
the price is $2h+4m+m(5s+14)+1+5h+1=12h+8m+2$ above the $2m$
gates. The previous bill already charges $h$ writes and $h$
moves for this output. The net increase is $J=10h+8m+2$.

The [field reader](URMSerialField.lean) uses the end of the
accumulator to stop at the next field. It consumes one residue
bit per accumulator bit. [Successive prefixes](URMSerialRegions.lean)
therefore supply the fields in low-to-high order. For any suffix
the [sum](URMSerialCount.lean) after $j$ fields agrees with the
first $j$ selected contributions modulo $2^d$. A fork of the
selector initializes the accumulator. The pass costs $6d^2$
gates and $F(d)+d(3+A(d))+1=12d^2+23d+4$ additional units.
[Compare both scores](URMSerialFilter.lean) in both directions.
Only a live answer with two successful comparisons passes the
output mask. The [scalar result](URMSerialScalar.lean) adds
$S=70s+14d^2+48d+24$ including the transfers of score, selector,
input cell and answer word. Thus one [trial](URMSerialTrial.lean)
adds $rC+J+S$ and returns the same code and original bank.

The marker and allowed mask each require a fork, the required
mask two, and the cleared mask one. Two [paired passes](URMSerialZip.lean)
prepare the candidates. Use separate copies for the probe so
the [pending words](URMSerialMasks.lean) survive to the two
output switches. These phases add $124m+19$ and $28m+4$.
For [subtraction](URMSerialIndex.lean) retain a copy of the
original index to select it on a borrow. This costs
$6d+F(d)+2A(d)=48d+7$. A masked offset addition instead uses
$6d+A(d)=18d+2$. The [downward](URMSerialDown.lean) and
[upward](URMSerialUp.lean) loops preserve the earlier patch
gate count. Both [return empty marker and target tapes](URMSerialWalk.lean).
The extra per decision outside its trial is $M=200m+78$ for
unranking and $M=170m+43$ for ranking.

The [serial session](URMSerialSession.lean) keeps the shared
solve and [solver laws](URMSerialSolver.lean). Its [extra charge](URMSerialExact.lean)
is zero on guard rejection and $(m+1)rC+m(J+S+M)$ otherwise.
The arithmetic uses the same ordered ports, score width and
outer loop extents as the earlier interface.

### Comparing encoded keys (PARTIAL, Lean UNVERIFIED)

The [fields](URMKeyBitsFields.lean) preserve endpoint orientations
and every token rank. For $b$ slots, $u$ private names and $v$
occurrences, the [key](URMKeyBitsRow.lean) starts with the two
dimensions in unary, each terminated by a zero. Then come both bag
masks, the endpoint pairs, occurrence flags and token ranks. With
$w=1+\lfloor\log_2\max(7b+1,b+u+v+1)\rfloor$ the length is
$u+2v+2b+2+(b+3v)w$. For $u,v\le 3b$ this is at most
$$
 K_b=11b+2+10b(1+\lfloor\log_2(7b+1)\rfloor).
$$
The [equality predicate](URMKeyBitsEquality.lean) uses
$2\min(i,j)+1$ gates for strings of lengths $i,j$. It combines
the XORs with the mismatch at the first list end. The final XOR
complements that result. The incoming key alone suffices to bound
the gates by $L_b=2K_b+1$.

The [right fold](URMKeyBitsGather.lean) accepts this decision
procedure and retains the same book, ordered rows and comparison
count. The counter uses the ordered keys of the actual suffix table
at each insertion. The [root scan](URMKeyBitsScan.lean) returns the
original source and adds at most one full table scan. Thus the
[comparison gates](URMKeyBitsBudget.lean) satisfy
$P_{\rm key}\le (p+S)L_b$. The [transfer sum](URMSequentialCost.lean)
is quadratic with leading coefficient $(\ell+1)(1+c)$. Applying
the same scaling estimate as for $\Phi_a$ yields the
[combined bound](URMKeyBitsTotal.lean)
$$
 2g+P_{\rm key}+\Phi_a(r)+X_\ell(r)
 \le 2|V|^2+\big((D+1)L_b+\Phi_a(3D)+X_\ell(3D)\big)2^{2A}.
$$
This prices one initial prefix check and one index walk, including
its initial solve. It aggregates gates, tape length and specified
list transfers. This estimate assumes the input and key encodings
are available.

### Canonicalization from a raw payload (PARTIAL, Lean UNVERIFIED)

Fix $b,u,v,w$ as above. The [row reader](URMCanonPins.lean)
separates the masks, endpoints, flags and ranks by fixed wire
positions. The raw payload has $d_{uv}=2b+v+(b+3v)w$ bits.
For one incidence, the two endpoint mismatch flags cost $4w$
gates. Complementing their conjunction costs two more. For one
comparison use the carry of the second rank plus the complement
of the first plus one. Conjoin the result with the two live bits.
The [expanded summary](URMCanonRead.lean) therefore costs
$$
 R_{uv}=v(b+u)(4w+2)+(b+v)^2(6w+2).
$$
It includes the masks and selection flags by projection. Each
summary feeds every permutation test.

For each of the $N_{uv}$ [raw rows](URMRows.lean) in the given
dimensions, test all $u!v!$ pairs of permutations. The
[field test](URMCanonTests.lean) ORs the XORs starting at false
and complements the result. The [five tests](URMCanonOrbit.lean)
use $I_{uv}=2b+v(b+u)+v+(b+v)^2$ positions. With five complements
and four ANDs their cost per permutation pair is $T_{uv}=2I_{uv}+9$.
OR these results starting at false. This accepts exactly the
presentations of the input summary. The
[selector](URMCanonSelect.lean) folds from the right, switching
the whole payload on every hit. The first passing row in field
order wins, including when several orientations or rank values
present the same summary. The input itself passes.

[Canon.writeKey_spec](URMCanonKey.lean) identifies the tagged
result with the existing canonical encoding. With one input
decoder and one decoder per candidate, the gate count is
$$
 \Gamma_{uv}=R_{uv}+N_{uv}\big(R_{uv}+u!v!(T_{uv}+1)+3d_{uv}\big).
$$
The dimension tags are fixed constants. The price is independent
of the payload. The value comparison assumes an encoding of a row.

[Raw emissions](URMCanonRaw.lean) use the existing child tables.
The [ordered correspondence](URMCanonIncoming.lean) holds before
collection, since bindings change the values alone and a carried
key is already canonical. [Insertion](URMCanonInsert.lean) now
compares bit strings directly. The [fold](URMCanonGather.lean)
recovers the original book, table in encoded form and test count.
[Pairing the raw fields with operations](URMCanonNode.lean) loses
no positions under the order invariant. The
[five node cases](URMCanonStep.lean) establish this invariant
for the jobs from the existing assembler. The
[root step](URMCanonRoot.lean) includes the query key and recovers
the same output reference and program.

For $u,v\le3b$ let $Y_b$ denote $2R_{uv}+T_{uv}+1+3d_{uv}$
evaluated at $u=v=3b$. Both $N_{uv}$ and $u!v!$ are bounded by
$S$. Their product is at most $2^A$, so the
[per-row price](URMCanonCost.lean) is at most $Y_b2^A$.
The [schedule bound](URMCanonTotal.lean) charges every emitted
row including repeats, plus the root query. The added term is
$P_{\rm can}\le (D+1)Y_b2^{2A}$, giving
$$
 P_{\rm can}+2g+P_{\rm key}+\Phi_a(r)+X_\ell(r)
 \le 2|V|^2+\big((D+1)(Y_b+L_b)+\Phi_a(3D)+X_\ell(3D)\big)2^{2A}.
$$
The reference recurrence supplies the raw fields and the assembler
supplies the operations. The sum covers one local key circuit per
emission. It does not charge for evaluating the reference functions,
generating and testing local branches or constructing the constant
lists. The following draft adds input layout and selector gates.

### Edge layout and binary operands (PARTIAL, Lean UNVERIFIED)

Let $Z=|V|^2$, $v_*=1+\lfloor\log_2\max(1,|V|)\rfloor$ and
$w_*=2v_*$. Use the increasing vertex index. For each of the
$f\le D$ introductions compare both endpoint words and select
the smaller-first concatenation. The [carry test](URMDenseEndpoint.lean)
costs $6v_*$ and switching the two words costs another $6v_*$.
The [list of occurrences](URMDenseIntroductions.lean) retains
duplicates. The graph has $m$ distinct introduced pairs.

Use $P\le Z$ input records, one per possible unordered pair
including the diagonal, in [sorted order](URMDenseOrder.lean).
Each supplies a code, a socket of $2+s$ bits and two additional
mask bits. The shape gives the lengths $m$ and $g$ of the present
and absent arrays. For each record [compare](URMDenseMembership.lean)
its code to all $f$ introductions and OR the answers. Each trial
uses $2w_*+1$ equality gates and one OR. Share the resulting
membership bit among all fields.

The [compaction circuit](URMDenseCompact.lean) uses fixed switches
from right to left. Given a buffer of capacity $k$, select at
every position between the previous buffer and the one obtained
by prepending this record and dropping the last entry. The first
$k$ matches in the suffix stay in order, also when fewer than $k$
matches occur. The [column lemmas](URMDenseColumns.lean) apply this
to the introduced pairs and, after one XOR per record, to the
required bits of absent pairs. [Partitioning](URMDenseBank.lean)
and [packing](URMDenseLayout.lean) recover the ordered tags, guard
prefix, original bank and extra masks. Excluding orientation, the
cost is
$$
\Lambda(P,f,g)=P\bigl(f(2w_*+2)+1+3(m(w_*+2+s+2)+g)\bigr).
$$

Use $\eta=1+\lfloor\log_2(3D)\rfloor+A$ bits per register address.
The [capacity bound](URMSelectorCost.lean) uses $r\le 3D2^A$.
For each [binary operand](URMSelectorPins.lean) take a literal,
two enable bits and the two addresses. A [decoder](URMSelectorCodes.lean)
compares each address to every candidate and ANDs with its
enable. The edge candidates come from the packed array. The
register candidates are the numbers below the current instruction
count. An unused address contributes zeros regardless of its value.
The [stream proof](URMSelectorStream.lean) reconstructs the whole
tape with two operands per instruction and one final operand.
The exact selector cost is
$$
\Sigma(r)=(2r+1)m(2w_*+2)+r^2(2\eta+2).
$$

[Dense.encoded_spec](URMDenseStream.lean) gives both streams and
[Dense.solver](URMDenseSolver.lean) gives the same conclusions
as `checked_program`. For $\ell=m$, the [combined bound](URMDenseTotal.lean)
and [orientation cost](URMDensePrepare.lean) give
$$
\begin{aligned}
 &12v_*f+\Lambda(P,f,g)+\Sigma(r)+P_{\rm can}+2g+P_{\rm key}
   +\Phi_a(r)+X_m(r)\\
 &\quad\le 12v_*D+\Lambda(Z,D,Z)+2Z\\
 &\qquad+\bigl(\Sigma(3D)+(D+1)(Y_b+L_b)
    +\Phi_a(3D)+X_m(3D)\bigr)2^{2A}.
\end{aligned}
$$
The gate count includes unused selectors and repeated trials.
The list charges cover one tape, the guard and one walk with its
initial solve. These circuits start from encoded inputs of the
specified shape. We next account for generating the register
references and reading descriptions of the local actions.

### Binary register assembly (PARTIAL, Lean UNVERIFIED)

The [branch description](URMLinkScript.lean) has no register
fields. For a unary node there is one action list per child row.
For a join there is one list per pair, grouped first by the left
row, then by the right. The lists include empty groups. The
separate raw row list has the same emission order. The [actions](URMLinkSeeds.lean)
are literals, skips and takes. Each carries two flags, an edge
word and the signed score and residue wires. The compiler attaches
the references from the child tables. At a join the left table
is retained while the right subtree adds instructions.

The [strict capacity bound](URMLinkCounter.lean) gives
$r\le 3D2^A<2^\eta$. At each [write](URMLinkWrite.lean), keep
the current counter $j$ as an absolute reference and a tag for
the selector bank. Advance the counter at a cost of $5\eta$ gates.
When using a [stored source](URMLinkOperand.lean) with register
field $i$, add $j$ to the complement of $i$ with zero carry in.
The full sum is $2^\eta+j-1-i$. The carry out tests $i<j$.
AND this bit with the enable and use the result to mask the
low word. The displacement is $j-1-i$ for a live reference.
The reference encoding disables out-of-width sources.

[Local products and skips](URMLinkJobs.lean) and
[competitions](URMLinkTable.lean) each convert both operands.
The [fold](URMLinkGather.lean) starts at the last emission.
[Linker.assemble_spec](URMLinkTree.lean) gives the reference
records, ordered absolute references, key charges and register
work throughout the traversal. [Linker.produce_spec](URMLinkRoot.lean)
includes the final pin. [Selector generation](URMLinkTags.lean)
uses the prefix of the stored tags as the possible displacement
words, dropping the last tag when moving to the previous record.
The [stream](URMLinkStreams.lean) and [solver](URMLinkTotal.lean)
drafts recover the preceding results with an extra gate cost
$$
\Delta_\eta(r)=(2r+1)(7\eta+1)+5\eta r\le \Delta_\eta(3D)2^A.
$$

### Reading a description once per walk (PARTIAL, Lean UNVERIFIED)

The [field readers](URMLinkFields.lean) use a unary list length
terminated by zero. Every raw row begins with its two unary
dimensions. The [tree reader](URMLinkReader.lean) uses two bits
to determine arity before reading children, payloads and actions.
The node count bounds its depth. For encoded inputs it leaves any
suffix unchanged and charges one read per bit.

Take $W=S^2C\le 2^A$ and action width $d_*=2+w_*+s+k$.
The [raw list](URMLinkGroups.lean) costs at most $1+W(1+K_b)$
bits since canonicalization preserves dimensions. Each action
group uses at most $1+C(1+d_*)$ bits. Applying $x\mapsto 1+S(1+x)$
twice more covers both levels at a join. Including arity, the
[per-node bound](URMLinkSize.lean) is
$$
4+2S+2S^2+W(K_b+d_*+2)\le W(K_b+d_*+10).
$$
[Template.replay_bounds](URMLinkReplay.lean) adds at most
$(D(K_b+d_*+10)+\Delta_\eta(3D))2^A$ to the previous bound for
either direction. At this interface key construction and comparison
are counted once in the assembler.

### From slot operations to the guarded walk (PARTIAL, Lean UNVERIFIED)

The [external reader](URMProducerInput.lean) has five dimensions
$t,B,D,q=|V|,m$ and one list of bits. A [preorder code](URMProducerReader.lean)
uses `00` for a leaf, `01` for a join, `100` and `101` for a vertex
addition and removal, and `11` for an edge. Give one slot index
for either vertex operation, two for an edge, then both endpoint
words for an edge in their original order. Each slot uses its
index in ones and a terminating zero. The [length bound](URMProducerLength.lean)
uses at most $b$ bits per slot and $D$ nodes of recursion fuel.

Read a socket and both extra mask bits for each pair. The
[counter](URMProducerTags.lean) emits the vertex words before
incrementing, with the unused final value $q<2^{v_*}$.
Concatenate each word with each member of its suffix, including
itself. This [triangle](URMProducerTriangle.lean) is strictly
lexicographic and covers precisely the sorted endpoint pairs.
The [dense reader](URMProducerDense.lean) thus obtains every tag
from the position of its record and the guard length $g=P-m$
from the record count. Its only new gate charge is $5v_*q$,
with free wiring. The total external reads are bounded by
$$
 I=D(2+2b+2v_*)+Z(s+4).
$$

The [producer](URMProducerTree.lean) traverses the tree from the
leaves up. Each [group](URMProducerGroups.lean) contains local
actions, one per raw success, before multiplication by any child
value. [Each layer](URMProducerLayers.lean) concatenates the
raw rows in action order and nests the actions by child key,
retaining the empty lists. A join iterates the right keys inside
each left key. The two edge trials distinguish skip from take.
One orientation of the original endpoint words serves the whole
layer.

The next layer needs only the ordered keys. [Selection](URMProducerSelect.lean)
returns a row from the same sorted bank used by the canonical
circuit. Encoding it gives the same bits at the same price.
[Collect](URMProducerTable.lean) from the right, keeping the table
unchanged on the first equal key and appending on a miss. A
competition preserves the key in its old position, so forgetting
values commutes with this insertion. Induction gives the [whole
reference description](URMProducerSchedule.lean) without running
the weighted table. The [extra collection](URMProducerCost.lean)
charges one canonicalization and at most $S$ comparisons for each
of at most $2^A$ emissions per node. It makes no final lookup.

On reference inputs [run_spec](URMProducerInput.lean) preserves
any suffix and recovers the linked streams and guard. The
[solver](URMProducerSolver.lean) carries over the guarded optimum
and histogram for a valid nice tree and weights of magnitude at
most $2^B$. Both inverse laws require the extra mask sets to lie
in the introduced edge set. No check of malformed inputs is claimed.

Let $T=D(K_b+d_*+10)2^A$ bound the temporary description length.
Compared with [linked_bounds](URMLinkTotal.lean), the
[walk bounds](URMProducerBudget.lean) add at most
$$
 I+2T+D(Y_b+L_b)2^{2A}+12v_*D+5v_*q.
$$
This includes both the write and the read of the description.
Relative to `replay_bounds` only one $T$ is new. Both the
producer and input layout pay for orientation. The initial solve
and one complete walk share the resulting program.

The allowance of $D2^A$ candidate visits includes the full
pre-filter code spaces. The slotted bound counts each visit as
a unit. The trial gate counts below measure part of its bit cost.

### Two orders from the same emissions (PARTIAL, Lean UNVERIFIED)

A [writer](URMStreamWriter.lean) for $x$ returns $(xs,|x|)$
on any suffix $s$, with juxtaposition denoting concatenation.
The composite for $xy$ applies the writer for $y$ first, then
the writer for $x$, adding both charges. For a framed list
keep one writer for a string of ones and one for the bodies.
The first writer receives one bit per item. Insert a zero
between their outputs to close the frame.

Each [successful trial](URMStreamTrials.lean) supplies a stack
push, a raw field and a seed. An [edge](URMStreamEdges.lean)
distinguishes skip and take even if the keys coincide. Merging
[two blocks](URMStreamBlock.lean) concatenates the raw and
action frames in order, with one shared delimiter per completed
list. The stack composition runs the left pushes and then the
right pushes, putting the last emission at the head. Closing
a child group turns its action frame into one item of the next
level. A pair of groups with zero and two successes has one
flat count $110$ and action lengths $110,0,110$ in that order.

A [node](URMStreamNode.lean) executes its stack writer on one
stop, drains the stack and returns the resulting representative
table. It also returns a description writer with the node marker
first, then the child writers in order, then both closed frames.
The [tree induction](URMStreamTree.lean) identifies this writer on
all suffixes and preserves every counter. The root executes it
once. There is no later traversal of a typed raw list or action
tree to generate the description.

#### Five local stacks and a shared description stack (PARTIAL, Lean UNVERIFIED)

Process the [admitted codes](URMSpoolCodes.lean) and the rows in
the [return passes](URMSpoolScan.lean) in right-fold order. A join
threads the actual restored right tape through the left scan.
An occupied insertion slot can suppress the group immediately.
The earlier allowance still pays for those trials. For an edge,
[handle take first](URMSpoolTrials.lean), so the description
retains skip before take. Rejections produce no fields.

In the [local bank](URMSpoolBank.lean), the raw pile and the two
bodies store each bit $x$ as $1,x$ in pop order. A zero ends the
stack. The other two stacks hold plain unary marks. A bit transfer
and its head movement cost two units. Testing a marker adds one.
Thus [reversing](URMSpoolBits.lean) $j$ data bits onto a tagged
destination costs $9j+3$, onto a plain destination $7j+3$.
The [two-head model](URMSpoolHead.lean) also covers unary transfer
at $7j+3$ before putting the output stop in the account. The
[first stop](URMSpoolExtent.lean) comes on iteration $j+1$ even
if old cells remain beyond either head.

For a key of $u$ bits and seed of $v$ bits, put a record marker
on the pile. Push each key bit both there and onto a temporary
in one pass. Reverse that temporary onto the raw body and use it
again for the seed. Two marks complete the success. The cost is
$17u+13v+18$. For each nested group put a zero on the action
marks before processing its children. To [close](URMSpoolGroups.lean),
prepend a tagged zero to the action body, then a tagged one for
each consumed mark. Pop the local stop and add an enclosing mark.
This takes $11+7j$ including the opening stop, for $j$ children.

Let $X,Y$ be the accumulated body lengths and $x,y$ the pending
mark counts. The block allowance $17X+16Y+9(x+y)$ is additive.
Replacing $y$ marks by one while adding $y+1$ bits to the action
body raises it by $7y+25$. Put $R=X+x+1$ and $S=Y+y+1$.
The [node charge](URMSpoolArchive.lean) adds ten for initial stops,
$7(x+y)+14$ to seal the top lists, $9(R+S)+6$ to append them to
the archive and $7(R-1)+5$ to reverse the pile onto a plain stop.
The total is at most $33(R+S)$. The [word collector](URMSpoolLayer.lean)
takes its input from this last transfer.

The [tree traversal](URMSpoolTree.lean) deposits both arity bits
before the children at cost eight. Each child leaves the old
archive prefix in place. Just before final reversal the archive
has $2L_{\rm desc}+1$ live cells. Add two for initialization and
$7L_{\rm desc}+3$ for release onto any suffix. The new charge
is $W_{\rm put}\le40L_{\rm desc}+5$. This price starts when each
field bit is delivered to the writer.

#### Linking the emitted description (PARTIAL, Lean UNVERIFIED)

The [linker](URMStreamLink.lean) processes each subtree as it
reads it. It sends the incoming buffer to the first child and
at a join the returned buffer to the second child. It then reads
the local fields and assembles that node. Induction on the depth
limit gives the same result, suffix and reads as separate parsing
and assembly, including their fallback on short strings.

For the [framing tests](URMStreamFields.lean) set
$$
 \mathcal L_f(X)=|X|+1+\sum_{x\in X} f(x)
$$
with multiplicity. Use $f(u,v,\ldots)=u+v+2$ on a payload and
$f=2$ on an action. Apply $\mathcal L$ once to the raw sequence
and once at each level of the nested actions. Add the two results
and two arity bits at each node. The [sum](URMStreamPrice.lean)
$F_{\rm desc}$ counts just the framing decisions on valid named
inputs. Each charged bit is read once, so
$F_{\rm desc}\le |\text{description}|\le T$. The earlier
$2T$ covers both transfers. No weight or mask changes this
surcharge.

### From a named tree to the measured bound (PARTIAL, Lean UNVERIFIED)

Use the same five dimensions, markers and dense records. The
[preorder reader](URMAllocationReader.lean) now expects a vertex
word at each vertex marker and two words at each edge marker.
There are no slot numbers. It reads at most $D(2+2v_*)$ tree
bits, leaving the dense fields and any suffix in place.

Each entry of the [bank](URMAllocationBank.lean) contains a live
bit and a $v_*$-bit word. Word equality takes two gates per bit and
a final complement. AND with the live bit to test occupancy by
this vertex. For a vacancy, complement only the live bit. Starting
with a zero output, scan the $b$ entries backwards. A passing test
switches the output to the unit vector for this slot. A write uses
each vector bit to switch the corresponding entry to the broadcast
word and live bit. The three gate charges are
$$
F=b(2v_*+2+3b),\qquad H_0=b(1+3b),\qquad U=3b(v_*+1).
$$

The [invariant](URMAllocationLookup.lean) requires every bag
vertex to have its exact word at its assigned live position and
every live position to come from the bag. Word injectivity gives
uniqueness. When descending through an introduction, look up the
vertex and clear its slot. It cannot occur in the child bag. At
a forget, validity bounds the parent bag by $b-1$, so the first
free position exists. [Filling it](URMAllocationUpdate.lean) agrees
with `Program.restore`. An edge uses two lookups. Both join
children start with the very same bank. The [address scan](URMAllocationTag.lean)
turns position $i$ into $i$ ones and a zero using $i+1$ probes.
Induction gives the [exact slotted prefix](URMAllocationCorrect.lean).

If $a_+,a_-,f$ count introductions of vertices, forgets and
introductions of edges, the [traversal](URMAllocationTree.lean)
uses $(a_++2f)F+a_-H_0+(a_++a_-)U$ gates. Let $L$ be the
length of the entire named input string. The [input and walk bounds](URMAllocationBudget.lean)
give $L\le D(2+2v_*)+Z(s+4)$. The extra charge over the slotted
walk in either direction is at most
$$
D(2+2v_*)+D\max(2F,F+U)+2bD+D(2+2b+2v_*).
$$
The last term pays for writing the slotted prefix once. Its read
is already in the slotted bill. [Allocation.run_eq](URMAllocationInput.lean)
and [named_solver](URMAllocationSolver.lean) transfer the full result
and both inverse laws on valid encodings. The weight bound and mask
restrictions are unchanged.

The [growth rules](URMGrowthRules.lean) use a polynomial base
$S_0=t+B+D+q+m+2$. The degree of a sum is at most one plus
the larger degree, the degree of a product is at most the sum,
and the binary logarithm at positive arguments is bounded by
its argument. The convention at zero is zero. Apply these rules to
the [field prices](URMGrowthFields.lean) and to the [interpreter and
layout](URMGrowthExecution.lean) after removing the factor $2^{2A}$.
In particular the two quadratic prices are evaluated at $3D$.
[Growth.limit_eq](URMGrowthTotal.lean) identifies the resulting
numeric expression with the walk bound plus $D2^A$ visits.
Taking the sum of the two directional bounds gives a single
degree $k$ for which each is at most $S_0^k2^{2A}$.

The [input lower bound](URMGrowthInput.lean) uses the markers for
$D$ and the pair records for $q+m$. The diagonal includes every
vertex, every introduced edge has a record, and each record has
at least two bits. Therefore $D+q+m\le L$ and
$S_0\le (L+B+2)2^b$. With $\ell=\lfloor\log_2(b+1)\rfloor$,
$2A=(74b+10)\ell+236b+34\le270b(\ell+1)$ for $b\ge1$.
[Growth.uniform_walks](URMGrowthUniform.lean) thus bounds the sum
of gates, transfers, address probes and visits by
$(L+B+2)^k2^{(k+270)b(\ell+1)}$.

### Charging the forest scan (PARTIAL, Lean UNVERIFIED)

Use the [stable order](URMForestPriority.lean) on numbered
occurrences. A larger score comes first. Among equal scores the
smaller identifier comes first. These priorities are distinct.
By [earlier_iff](URMForestEarlier.lean), occurrence $i$ is retained
exactly when its endpoints are disconnected in the graph of all
earlier occurrences. A rejected occurrence is spanned at its
priority, so the spanning path is strictly earlier. Conversely,
replace each edge of an earlier path by its spanning path. All
those paths avoid $i$, contradicting the bridge property if $i$
were retained.

For $r$ occurrences use $2r$ endpoint positions and $d$ bits per
endpoint and rank. The [word](URMForestScore.lean) for rank $a$
has value $2a+u$ with $u=1$ for an unselected occurrence and zero
otherwise. Enable $j$ for query $i$ by comparing its word to that
of $i$ with $\ge$ if $j<i$, or by complementing the reverse
comparison otherwise. Identifiers are fixed wire positions.
[Initialize](URMForestMask.lean) all ordered pairs of positions
by endpoint equality, shared between queries. For each query
process every $j$ in decreasing index order. If $e$ is its enable
bit and $L,R$ its positions, the [new matrix](URMForestMatrix.lean)
reads only the old one, with
$$
C'_{xy}=C_{xy}\lor(e\land((C_{xL}\land C_{Ry})\lor(C_{xR}\land C_{Ly}))).
$$
An [additional enabled edge](URMForestPath.lean) merges at most two
components. The two orientations suffice even on a cyclic graph.
Complement the entry for the endpoints of $i$ for its retained bit.

With free wiring, constants and fan-out, [test_gates](URMForestGuard.lean)
counts the complete mask and the bit asserting no selected loss at
$$
P(r,d)=(2r)^2(2d+1)+r\bigl(r(6(d+1)+1)+5r(2r)^2+1\bigr)+4r+1.
$$
There are $2d+1$ gates per initial entry, a carry comparison and one
XOR per ordered pair of occurrences, five gates per updated cell
and one complement per retained bit. Two NOTs, AND and OR per
occurrence accumulate the losses. The last complement costs one
gate even for an empty scan.

On reached trials $r\le6b+1$, the vertex count is at most $7b+1$
and the ranks are at most $b+r$. Hence the [numbered circuit](URMForestNumbered.lean)
uses $d=1+\lfloor\log_2(7b+1)\rfloor$. The [slot wrapper](URMForestSlots.lean)
widens the words on oversized states. [Emission](URMForestEmit.lean)
uses the exact retained identifiers for compression and still takes
the initial values for the projection sign from the full input.
Each [forget and edge trial](URMForestUnary.lean) and each [join
code](URMForestJoin.lean) therefore has the same rejection or signed
result, including when several results coincide.

### Generating and applying compression commands (PARTIAL, Lean UNVERIFIED)

The [initial frame](URMForestCompress.lean) has $v$ vertex positions,
$r$ occurrence positions and $d$-bit names. Fan out the pass bit to
the vertices. Use $r$ ANDs to gate the retained mask by the pass bit.
Keep all original endpoint words. The circuit uses $v$ rounds, even
on failure. The [reference log](URMReduction.lean) specifies which
names should be generated.

For each vertex [form its incidence mask](URMForestDegree.lean) by two
port equalities, OR and AND with the live occurrence bit. Each pair
takes $4d+4$ gates. Counting enabled names strictly below $r$ costs
$rC_d$ gates with $C_d=6d+1+5(d+1)$. The count fits in $d+1$ bits.
Test whether it is at most $\min(2,r)$ at cost $6(d+1)$. This
constant also fits for $r=0$ and $r=1$. A complement and two ANDs
require a live nonterminal and a successful degree test.

The [vertex circuit](URMForestCandidate.lean) uses a [name encoder](URMForestFirstName.lean).
OR all eligibility bits and switch in the enabled names in decreasing
order starting with a zero word. Thus the least enabled name wins.
A mask of extent $n$ takes $n(1+3d)$ gates to encode. [Recompute
incidence](URMForestCommand.lean) at the selected word, with an
extra AND per occurrence using the vertex enable. Otherwise an
idle could contract an occurrence at vertex zero.

For each occurrence $i$ test every $j$ as a possible challenger.
The [comparator](URMForestScore.lean) accepts scores at least that
of $i$ when $j>i$. Otherwise complement the reverse comparison.
Thus equal scores favor the **largest** identifier, reversing
the scan priority. Include one XOR for polarity, one AND with
the new incidence bit of $j$ and one OR per pair. Complement
the accumulated bit and AND with the incidence of $i$. The
[unbeaten occurrences](URMForestStrongest.lean) form an empty
mask at isolation or idle, and a singleton at the strongest
incidence otherwise. Encode this mask by the same switches.

The total for generating the commands over $v$ rounds is

$$
\begin{aligned}
 K_d(v,r)=v\bigl[&v\bigl(r(4d+4+C_d)+6(d+1)+3\bigr)\\
                 &+(v+r)(1+3d)+r(4d+5)\\
                 &+r\bigl(r(6(d+1)+3)+2\bigr)\bigr].
\end{aligned}
$$

A [command](URMForestDelete.lean) has a vertex and an occurrence
word with independent enables. Clear the two matching positions
by an equality test, an AND with the enable and a complemented
hit ANDed with the current mask. The occurrence hit array drives
two $d$-bit selectors. If the first endpoint equals the removed
vertex, choose the second, otherwise the first. At every port
[replace](URMForestRedirect.lean) the removed vertex with this
other endpoint when the occurrence command is enabled. Even
disabled ports are updated. The four terms below pay respectively
for clearing, reading the chosen occurrence, finding the other
endpoint and updating the ports over all rounds.

$$
U_d(v,r)=v\bigl((v+r)(2d+4)+6rd+(5d+1)+2r(5d+2)\bigr).
$$

Each [round](URMForestRound.lean) feeds the generated names directly
to the updates. For every $k$, [compressRounds_prefix](URMForestRounds.lean)
identifies both the frame after $k$ rounds and the next command.
The frame agrees with [replay](URMForestReplay.lean) of the reference
prefix. Beyond the log both enables and both words are zero. The
[log length](URMSearchCost.lean) plus the final vertex count equals
the initial vertex count. Hence $v$ rounds cover the entire log.
[The result](URMForestReduction.lean) supplies both computed masks
and the full endpoint function to projection, ranking and gathering.
A rejected scan starts empty and stays idle. Including initialization,
the [compression price](URMForestCompress.lean) is
$r+K_d(v,r)+U_d(v,r)$.

### From the rank words to the signed row (PARTIAL, Lean UNVERIFIED)

Set $V_*=7b+1$ and $R_*=6b+1$. Use $v$ vertex positions, including
private ones, and $r$ occurrences, including an appended edge.
The rank inputs are $d$-bit words in $[0,V_*]$. The following
circuits use different masks even though they have the same inputs.

| Purpose | Vertex sources | Occurrence sources | Repetitions |
|---|---|---|---|
| Exposed values | Old active terminals | All | One hit per value |
| Surviving values | New active terminals | Compressed names | One hit per value |
| Row index | Every bag slot | Compressed names | One hit per strictly smaller token |

For each $k=0,\ldots,V_*$ test [membership](URMForestPresence.lean)
twice. Equality takes $2d+1$ gates. AND with the enable bit, then
OR into the appropriate chain. Join the vertex and occurrence
chains by one OR. Complement the surviving bit and AND with the
exposed bit. [XOR](URMForestParity.lean) this loss into a running
parity initially zero. After $j$ steps it represents the sign of
the losses in $[0,j)$. The [final parity](URMForestProjection.lean)
therefore represents the actual integer projection factor at cost
$$
Q_b(v,r)=(V_*+1)\bigl(2((v+r)(2d+3)+1)+3\bigr).
$$
Even the loss of several copies of a value has no effect if some
pin still carries it. This includes a segment carrying the rank
of a forgotten terminal.

For each target of rank $y$, the [counter](URMForestRankCount.lean)
tests every source rank $x$ by adding $y$ to the complement of
$x$ without an incoming carry. The carry out tests $x<y$.
AND it with the enable bit and feed the result into an addition
of zero to the count. No prefix can overflow since
$v+r\le 2V_*<2^{d+1}$. The [parallel array](URMForestRankArray.lean)
has cost
$$
J_d(v,r)=(v+r)^2\bigl(6d+1+5(d+1)\bigr).
$$
The output token map is injective and has the enabled positions as
its image. Restricting to the smaller sources proves that
[reading the counters](URMForestRankRow.lean) gives the exact
rank field. This includes the numerical effect of inactive slots.
For example, ranks $0,2,2$ with the first slot inactive have live
indices $1,1$. The [image bijection](URMRankLoss.lean) identifies
the distinct count even after restriction to an arbitrary list of
pins. Equal indices reflect equal original ranks by order reflection
in both directions. The projection theorem for a successful join
then counts the surviving live classes after resizing.

### Gathering the row after compression (PARTIAL, Lean UNVERIFIED)

For each mask of extent $n$ count the enabled identifiers strictly
below a target name. Use the widened counters above with the source
ranks fixed to $0,\ldots,n-1$. A target costs $nC_d$ gates for
$C_d=6d+1+5(d+1)$. The [address table](URMForestAddress.lean)
runs this on every original position and on $n$ itself for the
length. The increasing enumeration maps the first $j$ indices
bijectively to the enabled predecessors of the $j$th name. Thus
the enabled addresses run from zero through the length minus one.

Build those tables on the whole bag and on the surviving occurrences.
For the private block subtract the bag mask from the surviving vertex
mask with one complement and one AND per position. Count its length
separately. At each port compute the [two possible addresses](URMForestPorts.lean)
by counting below its word in both vertex masks. Test membership
in the bag and use the bit as both the tag and the selector of the
corresponding count. Every retained port belongs to one block.

Each [gather](URMForestGather.lean) uses $n$ destinations and
$n$ switches per destination, starting from zero. Compare the
$(d+1)$-bit source address with the destination, AND the equality
bit with the source enable, then switch the $w$ payload bits.
There is a unique hit below the length and no hit in the padded
suffix. Thus $G_d(n,w)=n^2(2(d+1)+2+3w)$ gates suffice.

| [Column](URMForestColumns.lean) | Extent | Width | Payload in low-to-high order |
|---|---|---|---|
| Bag | $v$ | $d+3$ | Activity, coverage, index |
| Occurrence | $r$ | $d+2$ | Complement of low score bit, index |
| First endpoint | $r$ | $d+2$ | Bag tag, address |
| Second endpoint | $r$ | $d+2$ | Bag tag, address |

The [typed reader](URMForestReadColumns.lean) interprets valid
prefixes. Each occurrence's selection, index and two endpoints
come from the same name. The [entry](URMForestGatherEntry.lean)
takes its varying dimensions from the private and occurrence length
words. The total charge includes the two address tables, the private
count, both ports at every original name and all four gathers.

$$
\begin{aligned}
 Z_d(v,r)={}&2v+r+(v+2)vC_d+(r+1)rC_d\\
 &+2r\bigl(2vC_d+v(2d+3)+3(d+1)\bigr)\\
 &+G_d(v,d+3)+3G_d(r,d+2).
\end{aligned}
$$

### Collecting and reading representative keys (PARTIAL, Lean UNVERIFIED)

Put one continuation bit before each [tagged key](URMKeyBitsRow.lean)
and end a list with a zero. Start a [stack](URMTableStack.lean)
and a table with one stop each. Push every raw record as it occurs
in the local action list. On a pop, use the dimensions and payload
to render the canonical key and insert it in the table. If the
stack already contained work, all new records are processed first.
Induction on the pushes gives the right fold, since the first
record pushed is processed last. The linker still gets the separate
list of actions and uncollected emissions in their original order.

[Insertion](URMTableSearch.lean) now starts by [staging](URMTableBuffer.lean)
the $q$ query bits, excluding the marker. Push the renderer's
output onto scratch, then pop it onto a query stack. The two
passes use $3q$ transfers and $2(q+1)$ exhaustion tests.

On a one marker, push it onto table scratch and clear a difference
flag. The [general reader](URMTableProbeFrame.lean) takes two unary tags
and then exactly the fixed width specified by them. Each
[step](URMTableProbeBit.lean) pushes the current table bit onto
scratch. If a query bit is available, transfer it to separate
query scratch and OR the XOR of the pair into the flag. If the
query is exhausted, set the flag and finish reading the record.
Set the flag also if the record ends with query bits left over.

For a marked record of length $j$ the reader pairs $m=\min(q,j-1)$
bits. The flag agrees with the [list comparison](URMTableQuery.lean)
by induction on the bits after the marker. Complementing it gives
the [equality bit](URMCanonInsert.lean) at the same cost of $2m+1$
gates. Popping the saved query bits above any unread tail restores
the whole query. The [split proof](URMTableProbeSplit.lean) shows
that the input prefix consumed is independent of both the query
and the previous scratch contents. On truncated input the reader
still makes progress since it consumed the marker. Correctness
and prices for insertion concern complete encodings.

A hit drains the restored query. At a stop, read it and
write a new stop above the unread suffix, shift the query twice
onto that stop and add a marker. Finally pop the [table scratch
stack](URMTableScratch.lean) one bit at a time. Saving a prefix
$P$ leaves its reversal on scratch, so popping restores $P$ ahead
of the remaining bits. The [ordered table and gates](URMTableInsert.lean)
agree with first-hit list insertion, even with arbitrary trailing bits.

The [probe](URMTableProbe.lean) transfers $4j+4m$ bits including
restoration. For dimensions $(u,v)$ and $k$ fixed bits,
$j=1+(u+v+2)+k$. The $u+v+2$ tag tests and $k+1$ fixed loop
tests sum to $j$. Testing the query once per body bit and once
at the end also takes $j$ tests. The marker and hit take one
each, query restoration takes $m+1$ and the successful table
pops take $j$, for $3j+m+3$ in all. Including staging, the last
empty-stack test and any work at a stop, the additional cost per
insertion is

| Outcome | Transfers beyond the probes | Tests beyond the probes |
|---|---:|---:|
| Hit | $4q$ | $3(q+1)+1$ |
| Miss | $7q+3$ | $4(q+1)+2$ |

On a miss the final shift writes the table body. Only the fresh
marker and the stop read and write are extra transfers.
The [balance identity](URMTableBalance.lean) gives $2I+L'$ total
transfers for collection. Here $I$ counts all reads including
those from the query and raw stacks, and $L'$ is the resulting
table length. Each stored bit is
an unmatched write. All transfers through scratch balance.

With $r$ raw emissions and $p$ probes, the [collection bound](URMTableCollection.lean)
uses $1+2r+p$ positions. One covers the two initial writes and
the final raw stop read. A raw record uses a push and pop at one
position and reserves another for the costs in the table above.
Each probe takes one position. The dimensions survive
canonicalization. Since $m\le j-1$, a probe takes at most $4j+2$
decisions. With $j,q+1\le K_b+1$ allow
$8(K_b+1)$ transfers and $C_{\rm tab}=4(K_b+1)+2$ decisions
per position. All intermediate tables have at most $S$ keys.
Hence $p\le rS$ and $r\le 2^A$ give $1+2r+p\le 4\cdot 2^{2A}$.
These charges add to the earlier gate count, which already
includes rendering and comparison.

The [insertion identities](URMTableProbePrice.lean) give an
independent way to recover the [collection totals](URMTableTotals.lean).
Let $R$ count the initial raw bits, $C_0$ their marker and tag
tests, $a$ the final number of keys and $G$ the comparison gates.
Sum the marked lengths of probed records, including hits,
to get $H$. Before adding the raw countdown below, the collection
transfers $F$ and control tests $J_0$ satisfy

$$
\begin{aligned}
 F+2p+4r+6 &= 6R+4H+2G+3L',\\
 2J_0+8 &= 2C_0+5p+6H+G+6R+2r+2L'+2a .
\end{aligned}
$$

Indeed $G=2\sum m+p$, so doubling the probe tests gives
$6H+G+5p$. The query lengths sum to $R-r-1$ and the lengths
of just the misses to $L'-a-1$. With no raw rows the formulas
give three transfers and one test. Eliminating $H$ gives a check
using the reference collector's statistics, the lengths and
framing, and the measured transfers.

$$
4J_0+4G+6R+5L'=3F+4C_0+16p+16r+4a+2 .
$$

There is also a [space bound at every pop boundary](URMTableSpace.lean).
Split the raw sequence as $XY$. After draining $Y$, the stack
holds the reverse of $X$ and the table holds the representatives
of $Y$. A hit leaves the table size unchanged and a new record
has the same marked length as the one just popped. The two lists
therefore occupy at most $2+W(1+K_b)$ bits together, including
both stops. Indeed the initial marked stack has exactly the size
of the [raw series](URMLinkGroups.lean), with a marker per record
instead of a unary length prefix. The [same bound during a
search](URMTableLive.lean) applies at every probe boundary.
Replace the popped row by its marked canonical query. The
[bound inside a probe](URMTableProbeSpace.lean) holds after
any bit. Query bits are split between the unread suffix and
the saved prefix. Moving a table prefix onto scratch reduces
the unread length by exactly the number of bits saved, even
after the query ends. At a miss the query reserve accommodates
the new marked key. No probe holds a second copy of the body.
The allowance counts logical stack contents and excludes scalar
counters, the flag, call frames and the separate script.

The [loop counts](URMTableProbeCounts.lean) identify the number
of saved query bits after $i$ body bits as $\min(q,i)$. They
also identify the frame tests with the two tag lengths plus
$k+1$. On a good key $u+1+v+1+k\le K_b$, so either dimension
and the remaining width each fit in $h=1+\lfloor\log_2 K_b\rfloor$
bits. The comparison loop dispenses with both dimension counts.

#### Computing the fixed length during the comparison (PARTIAL, Lean UNVERIFIED)

Write $d=1+\lfloor\log_2(7b+1)\rfloor$. The bounds $u,v\le3b$
give $b+u+v+1\le7b+1$. Even for arbitrary fixed bits the
[frame length](URMKeyBitsRow.lean) is bounded by $K_b$, and
the fixed part has length

$$
k=2b+2dv+v+(b+v)d=b(2+d)+v(1+3d).
$$

The [word reader](URMTableWordLoops.lean) compares and saves
the first tag without counting it. Start an $h$-bit register
at $b(2+d)$. For each one of the second tag add $1+3d$. All
partial sums fit since $k\le K_b<2^h$. The step constant fits
whenever used. At $b=0$ the second tag is just zero.

After that delimiter, [add the all-ones bus](URMTableCounter.lean)
before consuming a fixed bit. At a positive remainder $x$,
$x+(2^h-1)=2^h+(x-1)$. The carry enables consumption and the
low word replaces the register. At zero, discard the low word
and stop on the zero carry, leaving the suffix intact. Only
one mutable length register is needed alongside the difference
flag. This gate count omits constant buses and wiring. Each adder uses
$5h$ gates, including the call that fails the last test.
The carry decisions are the $k+1$ tests already included in $J$.

The [exact additional gate charge](URMTableWordFrame.lean) is

$$
5h(v+k+1)=5h(j-u-2)\le \rho_b=5h(K_b-(3b+1)).
$$

Replace $u$ by $3b$ in the length bound. This leaves $k$
unchanged and gives $3b+1+v+1+k\le K_b$. For each allowed $u$,
the bound is attained exactly at $v=3b$. It concerns frames and does not
assert reachability of every pair of dimensions in the solver.

The [probe](URMTableWordProbe.lean) preserves the comparison
state and suffix on stored keys. Even on malformed input a
one marker gives strict progress. The [search](URMTableWordSearch.lean)
adds the width charges up to and including a hit. A stop has
no width charge. The [stack fold](URMTableWordStack.lean)
therefore adds the sum over those prefixes on the successive
collected suffixes. Its inner tally, including the bits of the
ordered table, is unchanged. The [node bound](URMTableWordPrice.lean)
for the probes is $p\rho_b\le 2^{2A}\rho_b$.

#### Reading raw rows before rendering (PARTIAL, Lean UNVERIFIED)

On each raw pop the renderer needs the two dimensions as well
as the fixed bits. Renaming leaves $u,v$ unchanged, so the
canonical label supplies $u,v\le3b$. The [unary loop](URMTableRawTags.lean)
counts each dimension in its own $d$-bit word. After $i$ ones
of the second tag the two active registers hold $i$ and
$b(2+d)+i(1+3d)$. Each step increments the count and adds
the stride to the length. Neither update overflows, since
$3b<2^d$ and $k<2^h$. Each delimiter costs one read and test.

The [carry loop](URMTableRawFixed.lean) returns the $k$ fixed
bits in order, consuming none of the suffix even on its last
failed carry. The [payload theorem](URMTableRawFetch.lean)
covers any such fixed bits, including fields that cannot denote
a row. The counts determine the type of the buffered fields.
The direct reader below uses this buffer as a reference and
selects the layout before consuming any fixed bit.

The [logical buffer](URMTableRawRoom.lean) holds at most
$W_*=5b+10bd$ bits. Indeed $k=2b+v+(b+3v)d$, with equality
to $W_*$ exactly at $v=3b$. Hence the maximum number of raw
carry tests is $W_*+1$, independent of the first tag. On a
short source the fixed loop still returns a prefix and uses
one more adder and carry test than bits read. This statement
concerns the loop alone. It does not validate a truncated row.

The [additional gates](URMTableRawPrice.lean) per raw pop satisfy

$$
5d(u+v)+5h(v+k+1)\le \sigma_b=5d(6b)+\rho_b .
$$

The length term attains its bound at $v=3b$. The dimension
term requires $u+v=6b$ for equality, so exactly the pair
$u=v=3b$ attains the combined bound. This is a statement
about bounded frames. A zero-slot record uses one final adder.
There is no charge for arithmetic at a stack stop.

The [raw drain](URMTableRawStack.lean) reads the emitted bits,
renders each payload and inserts it using the word probe.
Induction over the pushes gives the same right fold on any
pending stack, with raw charges summed over every emission.
The marker and tags together take $1+(u+1)+(v+1)$ decisions.
Adding $k+1$ carry tests gives $j+1$ decisions on a marked
record of length $j$. This fits $C_{\rm tab}$ at its original
position. Including the stop, the raw reader uses
[exactly](URMTableRawTotals.lean) $R+r$ decisions. Substituting
$J=J_0+R+r-C_0$ gives a check that uses neither tag lengths nor $H$.

$$
4J+4G+2R+5L'=3F+16p+20r+4a+2 .
$$

The [emission bound](URMTableRawVisits.lean) holds before
duplicate elimination. A leaf gives one row, each forget gives
at most one and each of the two edge choices gives at most one.
An insertion can emit the inactive row and one per admitted code.
For a join, filtering the ordered pair's codes can only reduce
their count. Summing at each child position and then over the
tree charges at most $J_{\rm vis}\sigma_b$ gates for the raw pops.

#### Writing unary row dimensions (PARTIAL, Lean UNVERIFIED)

For $x<2^d$, the [writer](URMTableTagWriter.lean) adds the
all-ones word, emits the carry and continues with the low
word only on a one. The low word then represents $x-1$.
At zero the final addition emits the delimiter. Induction gives
$x$ ones and a zero before any suffix, within a fixed allowance
of $2^d$ steps. Both tags together take $s=u+v+2$ decisions
and $5ds$ gates. The [field construction](URMTableTagFields.lean)
uses the row width parameter, equal to $d$ on producer rows.
For [gathered lengths](URMTableTagColumns.lean), restrict each
$(d+1)$-bit word to its low $d$ wires. Induction on the width
identifies the low digits. The two counts are bounded by the
input vertex and occurrence counts, both below $2^d$. Hence
these wires supply the same inputs locally.

At emission the [two writers](URMStreamBlock.lean) capture
the same raw bits. Regenerate the tags once when [rendering
the insertion key](URMTableWordStack.lean) and reserve one
more generation for the [linker](URMStreamTagLink.lean).
Its fold renders only pairs of payloads and tasks. Charging
every payload suffices even for a shorter task list. The
[description sum](URMStreamTagReserve.lean) counts each raw
row once, with duplicates and with each child of a join charged
once. The final root lookup uses the two constant zero tags.

The dimensions do not change under normalization. The three
charges add $3s$ decisions to the reader and insertion accounting
above, per emission. Thus the [raw position](URMTableCollection.lean)
pays for $j+1+3s=4s+k+2\le4K_b+2\le C_{\rm tab}$ decisions.
The transfer counts already include the output bits. The
[gate allowance](URMTableTagPrice.lean) is $J_{\rm vis}\theta_b$
where $\theta_b=15d(6b+2)$. The allowance assumes dimension words
available at the writer. Routing and physical storage are separate.

The [five batch cases](URMStreamWordBatch.lean) identify the
stack writers and their output tag counts for the raw emissions. The [node](URMStreamWordNode.lean)
runs the width calculation directly on the resulting bits and
passes on the original description writer. The [traversal](URMStreamWordTree.lean)
constructs both children once. Only the child scans repeat.
The [input reader](URMForestWordInput.lean) uses this traversal
between slot assignment and linking. On arbitrary input it adds
the raw, probe and child gates, the raw and child carry tests
and the three tag charges for each emission of the decoded tree. The program, unread suffix and transfers are unchanged.

#### Reading stored tables (PARTIAL, Lean UNVERIFIED)

The [stored table](URMTableStore.lean) consists of the bits and
a prefix proof. Each parent uses the following scan before the
separate temporary record for a code generator.

The [reader](URMTableTape.lean) inspects one bit. A zero returns
the initial value of the fold and leaves the suffix intact. A one
starts a [payload fetch](URMLinkFields.lean). Read the two unary
dimensions $u,v$ and then the fixed fields. Neither tag reader
nor the fixed fetch increases the remaining length. Thus removing
the first marker guarantees progress even at zero width.

On an encoded prefix the two [endpoint words](URMTableFields.lean)
give indices below $b+u$, with private names following the bag.
Split each index at $b$ and preserve pair orientation. Read each
rank word at the corresponding bag or occurrence address. The
proof of origin supplies the bounds, including for inactive ranks.
The resulting row reproduces the payload bit for bit.

Induction gives the right fold on the original rows, with the same
suffix, for any row operation. List construction as the operation
recovers both the rows and suffix. Consequently both are uniquely
determined by the input string. [Group generation](URMForestAcross.lean)
prepends the head emissions and keeps its action group even on
failure. This preserves the nested actions, order, multiplicities,
visits and group costs without an intermediate decoded table.

The [reference fold](URMTableRewind.lean) uses two passes.
Start each [pass](URMTableTurn.lean) above a fresh stop and move
whole records in their original bit order. The first pass reverses
the row sequence and consumes the source stop. Start the second
above the original suffix, applying the group operation to each
row as it returns. This visits the last row first and reconstructs
the original bits. At a record boundary the two stacks together
need one additional stop relative to the initial record sequence,
apart from their suffixes.

For $a$ keys of lengths $k_i$ and dimensions $(u_i,v_i)$ write

$$
\begin{aligned}
 L_X&=1+\sum_i(1+k_i)\le 1+a(K_b+1),\\
 C_X&=1+\sum_i(3+u_i+v_i)\le 1+a(6b+3).
\end{aligned}
$$

The producer has a stronger invariant than a prefix of encoded
rows. The stored keys are canonical and their dimensions are
bounded by $3b$. This holds after consuming each row and after
reversal. The [word pass](URMTableChildTurn.lean) uses this
proof to feed the same dimension counters and fixed countdown
as for a raw pop. During each increment it [retains a one](URMTableRelay.lean)
for the corresponding tag. The two tags with their terminating
zeroes precede the fixed bits copied on the same pass. No further countdown
is needed for the output. Both passes preserve the fixed bits, including inactive
fields, and the second restores the table above the exact suffix.

Put $w_i=k_i-u_i-v_i-2$. Each pass reads and writes $L_X$ bits,
including the stops, tests $C_X$ markers and unary bits, and
makes $w_i+1$ carry tests for row $i$. Reversal preserves all
three sums. The [two passes](URMTableChildRewind.lean) cost

$$
\begin{aligned}
 \text{transfers}&\quad 4L_X,\\
 \text{decisions}&\quad 2\Bigl(C_X+\sum_i(w_i+1)\Bigr)=2(L_X+a),\\
 \text{gates}&\quad 2\sum_i\bigl(5d(u_i+v_i)+5h(v_i+w_i+1)\bigr)
       \le 2a\sigma_b .
\end{aligned}
$$

Since $2(K_b+2)\le C_{\rm tab}$, the [original positions](URMTableChildCost.lean)
cover the new control count. The empty table uses four transfers,
two decisions and no gates.

The [group reader](URMStreamChildGroups.lean) returns the rebuilt
table as well as the batch. At a [join](URMStreamChildPairs.lean) the left return pass carries the
current right table in its accumulator. Each left row scans the
right table and passes its restored bits to the next iteration.
For each full cost $F$ the exact total on tables $X,Y$ with
$a,c$ rows is $F(X)+aF(Y)$. There are $2((a+1)+a(c+1))$ marker
tests, including two stops per empty right scan. An empty left
table triggers no right scans.
The [join identity](URMStreamChildPairs.lean) cancels the inner
batch costs. For the scan transfers $F_s$ and decisions $J_s$,
it gives $2J_s=F_s+4(a+ac)$. Indeed twice the decisions exceed
the transfers by four per scanned row. This check needs neither
the dimensions nor the lengths of the two tables.
The [position bound](URMTableCost.lean) per node is
$(S+1)^2\le4S^2\le4\cdot2^A$, since $S\ge1$ and $S^2C\le2^A$.
The [two counts](URMTableBudget.lean) are independent of the visits
to proposals, so an empty table still pays for its stop.

#### Charging repeated scans (PARTIAL, Lean UNVERIFIED)

When $c=0$, a join can have $a$ left rows and no local visits.
Count rows on a whole subtree. Write $U_s$ for scanned rows,
counting the two passes together as one occurrence and including
every repeated right scan. Let $Z$ be the sum of all stored
table sizes in rows, $z$ the root size and $Z_R$ the sum of the
sizes of right children of joins. Let $P$ sum $ac$ over joins.
Every non-root table other than a right child is scanned once.
Each right table contributes $ac$ scanned rows in place of its
$c$ stored rows. The [row identity](URMTableChildVisits.lean) is

$$
 U_s+z+Z_R=Z+P .
$$

Collection gives at most one stored row per emission, so
$Z\le J_{\rm vis}$. Each pair has at least the zero candidate
code, even if none passes admission. Thus $P\le J_{\rm vis}$
and $U_s+z\le 2J_{\rm vis}$. Multiplying by $2\sigma_b$ per
scanned row gives [at most](URMTableChildPrice.lean)
$4J_{\rm vis}\sigma_b$ gates for child scans. The raw pops add
at most $J_{\rm vis}\sigma_b$. No assumption on the sizes of
the two tables relative to each other is needed.

#### Dispatching a row before its fixed fields (PARTIAL, Lean UNVERIFIED)

At a [fork](URMDispatchTree.lean) the low bit chooses one of
the families $i\mapsto f(2i)$ and $i\mapsto f(1+2i)$. At a
leaf use $f(0)$. Induction on word width gives the handler
labelled by the unsigned value. Nest a second such tree at
each first-word leaf. A [pair of paths](URMDispatchPorts.lean)
uses $2d$ bit tests. Only the chosen handler receives the
width register and source. No variable index into stored bits
is needed for this choice.

Raw and description reads share the direct handler. The
[child handler](URMDispatchCopy.lean) also saves each bit for
the opposite stack. Both agree with the reference countdown
through the final test. A short stream leaves remaining ports
zero. A longer countdown can save more bits than fit the ports.
[Erasing the saved bits](URMDispatchSuffix.lean) gives the
direct readout even on wrapped registers. A missing delimiter
can be supplied in the saved tag, so exact input copying uses
the complete frame hypothesis.

Let $E$ count emissions including repeated keys. Trace the
[two marked passes](URMDispatchMarked.lean) over a table and its
reversal, and the raw pops over the emitted stack. In the
description use the [marks from the header](URMDispatchHeader.lean)
to count the same emissions. The [total](URMDispatchCount.lean)
is $T_{\rm sel}=4d(E+U_s)$, at most $12dJ_{\rm vis}$.
Each test takes a read and advance in addition to the branch.
Only the raw and child [port writes and advances](URMDispatchTraffic.lean)
are new, costing $P_{\rm row}\le2W_*(E+2U_s)$.
The [site count](URMDispatchSize.lean) per controller is
$F_d=2\cdot 2^{2d}-1$. It counts forks and entry points only.
As $2^d\le 2(7b+1)$ the [bound](URMDispatchBudget.lean) is

$$
 2F_d+3T_{\rm sel}+P_{\rm row}
 \le 4[2(7b+1)]^2+D(36d+10W_*)2^A .
$$

#### Operating the table registers (PARTIAL, Lean UNVERIFIED)

Give the [serial adder](URMCounterPass.lean) two low-bit-first
words of width $w$. Mark each left bit by a preceding one and
end this track with zero. With the carry in control, test the
marker, read both bits and push a marked sum bit. The five gates
of the full adder are already counted. Three reads, two writes,
five moves and a branch cost eleven more. The [return sweep](URMCounterReturn.lean)
removes the marks and reverses the sum onto an arbitrary output
suffix. Its two reads, one write, three moves and test cost
seven. The two stops and the initial scratch zero cost eight.
The input and scratch suffixes survive and the outgoing carry
is the ripple carry for either incoming bit.

At [ordered ports](URMCounterPorts.lean) reserve $6w+2$ for
loading and $2w$ for readout. The [adapter](URMCounterAdapter.lean)
bypasses width zero, so the surcharge is $e(0)=0$ and
$e(w)=26w+10$ otherwise. In either case $e(w)\le8(5w)$.
For a fixed field of $k$ bits the [record charges](URMCounterRows.lean) are

$$
 \begin{aligned}
 C_{\rm probe}&=e(h)(v+k+1),\\
 C_{\rm row}&=e(d)(u+v)+C_{\rm probe},\\
 C_{\rm tags}&=3e(d)(u+v+2).
 \end{aligned}
$$

Sum the first over inspected records through the first hit,
the second over raw pops, both child passes and description
reads, and the third over emissions for the three tag reserves.
The [subtree sum](URMCounterTree.lean) and [input comparison](URMCounterInput.lean)
bound the surcharge by eight times the framed preparation gates.

#### Constructing both width words (PARTIAL, Lean UNVERIFIED)

Use [fixed blocks](URMWidthSeed.lean) to seed two unary words.
The first has $b$ blocks of $2+d$ ones. The second has one
extra one and three blocks of $d$ ones. During a [pair pass](URMWidthHalf.lean)
push one per pair onto a fresh stop. The delimiter leaves
the source tail intact and determines the low bit from the
unpaired remainder. Exchange stacks and repeat for $h$ bits.
At length $n$ a pass costs $3(n+1)+2\lfloor n/2\rfloor+4$
including the new stop and parity output. Hence with two
units per seed bit, the [two words](URMWidthBank.lean) cost at most

$$
 U_h(n)=2(n+1)+h(5n+7),\qquad
 U_b^*=U_h(b(2+d))+U_h(1+3d)
$$

where $U_h$ bounds one word. Truncation is valid even at
$b=0$, when the unused stride four becomes zero. The
[call count](URMWidthCalls.lean) is $2(E+U_s)$ plus the
number of comparisons in collection. This gives at most
$7D2^{2A}$ calls. No sharing of the two words is assumed.

#### Reading rows in the branch description (PARTIAL, Lean UNVERIFIED)

In the [description list](URMStreamFrameRows.lean) the length
precedes all rows. The first bit of each row belongs to the first
tag. Use the raw counters and fixed loop directly on this suffix.
The two words supply $u,v$ and the selected ports receive $k$ ordered
bits. Induct on the number of remaining rows. With no rows the
reader takes no more bits. Otherwise each call leaves the exact
suffix for the next row, including when $k=0$.

The [postorder reader](URMStreamFrameNode.lean) uses the first
child's buffer to start the second child at a join. Induction on
the script gives the same assembled output, inner gate count,
read length and suffix as the reference, for any incoming buffer.
It assumes sufficient depth and $u,v\le 3b$ at every row.
The [generated description](URMStreamFrameCost.lean) satisfies
these inequalities by the canonical labels of its raw emissions.
The list and stack read the same rows in opposite orders at each
node. Hence their arithmetic sums agree before deduplication.
The additional charge per row is
$$
 5d(u+v)+5h(v+k+1)\le\sigma_b .
$$
It adds at most $J_{\rm vis}\sigma_b$ gates to the preceding
five allowances. The two tags already appear in $F_{\rm desc}$.
Let $C_{\rm desc}$ count the $k+1$ extra carry tests per row.
Since $k+1\le u+v+2+k$, the [linker bound](URMStreamFrameLink.lean)
gives $C_{\rm desc}\le L_{\rm desc}$ for description length
$L_{\rm desc}$. This includes the failed carry on an empty field.

#### One tape for all unary list lengths (PARTIAL, Lean UNVERIFIED)

The [header reader](URMStreamMarks.lean) pushes a zero and then
one bit for every one in the header. It pops a bit before reading
each item and returns on the first zero. The [field rules](URMStreamMarkFields.lean)
recover the original list, read count and suffix for bounded
payloads and for actions nested up to three levels. No numeric
length is used to control this loop.

The [head](URMStreamMarkHead.lean) points to the cell after the
live prefix. Pushing writes under the head and steps right.
Popping steps left and reads. Thus after the parent pops a one,
an inner list may overwrite the cell that held it. The [device
invariant](URMStreamMarkDevice.lean) allows any live prefix and
any contents to the right. The inner list restores the head
position and the live prefix. A list of zero items also restores
them, with one push and one pop of its stop. Only the scratch
tape is modeled here. The later streaming pass uses this same
header discipline without returning lists of payloads or actions.

Write $H_{\rm desc}$ for the number of list header bits in a
description, including all stops. Each mark and stop contributes
a framing test, a write, a read, two head moves and one pop test.
The framing test already belongs to $F_{\rm desc}$. All
$C_{\rm desc}$ carries fit on the payloads alone, so the
[disjoint bound](URMStreamMarkCost.lean) is
$C_{\rm desc}+H_{\rm desc}\le L_{\rm desc}$.

For a node with $e$ raw emissions the payload header costs $e+1$.
If the action lists contain $g$ groups below the outermost list,
their headers cost $e+1+2g$. The [group proof](URMStreamMarkGroups.lean)
counts a parent mark and a stop for each inner group. Thus $g=0$
at a leaf, $g=a$ at a unary node and $g=a+ac$ at a join on tables
of sizes $a,c$. This counts an empty right list for each left
row if $c=0$. Summing over the tree with $E_s$ raw emissions gives
the [exact identity and bound](URMStreamMarkVisits.lean)
$$
 H_{\rm desc}=2(D+E_s+U_s),\qquad
 4H_{\rm desc}\le8D+24J_{\rm vis}.
$$
Indeed $E_s\le J_{\rm vis}$ and $U_s\le 2J_{\rm vis}$. The four
units per bit count the scratch transfers and head steps.

The [scratch extent](URMStreamMarkSpace.lean) is the number of
allocated cells to the right of the restored head, counting the
cell under the head. For items requiring $f(x)$ cells, set
$$
 P_f([])=1,\qquad
 P_f(x::X)=\max\{|X|+2,\ |X|+1+f(x),\ P_f(X)\}.
$$
Starting with $r$ available cells, reading a list $Y$ leaves
$\max\{r,P_f(Y)\}$ available. Filling the header uses $|Y|+1$
cells. The first pop frees one of them, so only $|X|+1$ cells
remain live while reading $x$. Its released scratch is available
to the reader of $X$. This gives the recurrence even when
$r$ is already larger than the whole requirement.

For [payloads and individual actions](URMStreamMarkPeak.lean)
take $f=0$. At a join use the flat list requirement, then apply
$P$ twice. Each peak is bounded by the header sum in that field.
At one node $e,a,ac\le2^A$ by the local visit bound for emissions,
stored child rows and join pairs. Thus $e+1+2(a+ac)\le 5\cdot 2^A+1$.
The [maximum over the whole description](URMStreamMarkBudget.lean)
satisfies this same bound. The scratch can be reused because the
two fields at a node follow the children and run in sequence.

### Traversal and waiting operands (PARTIAL, Lean UNVERIFIED)

The [return loop](URMStreamReturnStep.lean) reads the two-bit
marker of the next node on descent and a two-bit tag on return.
The [head](URMStreamReturnTape.lean) writes a pair in reverse order
so that the first left step reads the first dispatch bit.

| Tag popped | Next action |
|---|---|
| $00$ | Halt with the result and the unread suffix |
| $01$ | Read the unary fields and return the assembled result |
| $10$ | Save the operands, push $11$ and descend with the left buffer |
| $11$ | Recover the operands, read the join fields and return the assembled result |

Push $00$ initially, $01$ for a unary child and $10$ for the
left child at a join. A leaf consumes its lists immediately.
The [subtree statement](URMStreamReturnRun.lean) ends just before
the caller's pop. For $d$ nodes this takes $2d-1$ transitions.
There is one descent per node and one return per internal edge.
The two calls at a join use the same cells for their tags, with
the right child starting on the left child's returned register
buffer. Both the caller's live bits and its waiting operands
survive. The result, charges and suffix agree with recursive
assembly after adding the new stack costs. A halted state cannot
later reach the pre-pop state. Thus the [first halt](URMStreamReturnStop.lean)
is at $2D$ transitions. The supplied count bounds the observation
of the loop and the dispatch rule never reads this count.

From $r$ free cells the [return tape](URMStreamReturnSpace.lean)
ends with $\max\{r,2\delta\}$ free, where $\delta$ counts the
nodes on a longest root-to-leaf path. Including the stop, there
are $D$ pushes and $D$ pops, hence $2D$ reads, $2D$ writes, $4D$
moves and $2D$ tests. The [linker](URMStreamReturnLink.lean)
reserves the two arity bits per node in the second copy of the
transfer bound. The first already pays the framing tests. Thus
$$
 C_{\rm desc}+H_{\rm desc}+2D\le L_{\rm desc},\qquad
 4H_{\rm desc}+8D\le16D+24J_{\rm vis}.
$$

The [saved block](URMStreamSavedFields.lean) contains the left
operands in row order. Attachment uses only the second component
of each entry, so blank keys give exactly the same jobs. For $s$
score bits, $w$ edge bits and $\eta$ register bits the operand
width is $W_{\rm op}=1+s+(m+1)^2+(1+w)+(1+\eta)$. The fields
are a value cell and two flagged words. Neither flag changes
the width. For $j$ rows prepend the unary count and then the
records as a single block of $P=j+1+jW_{\rm op}$ bits. A nested
join pops only its own block. The parallel list of gate counts
is an annotation and never determines a data bit or branch.

The [extra meter](URMStreamSavedCost.lean) charges $2P+6(j+1)$
for the two block transfers, two scratch transfers and two head
moves per header bit, and two tests per header bit. Insertion
adds at most one row per zipped job, so $j$ is at most the number
of left payloads and hence at most $2^A$. Even an empty table
has a stop. Over the joins this gives $S_{\rm op}\le(16+2W_{\rm op})D2^A$.
The [input bound](URMForestSavedInput.lean) uses the second
component of the same measured run that gives the program.
This provides a comparison charge for a physical tape.

### Interleaved markers on the waiting tape (PARTIAL, Lean UNVERIFIED)

The [writer](URMOperandWrite.lean) starts with zero and takes
each operand in row order. Write its $W_{\rm op}$ bits from first
to last and then a one. Move right after every write. To
[restore](URMOperandRead.lean), move left and read the marker.
A one starts a [fixed-width read](URMOperandWord.lean) in which
each successive bit is prepended. Prepend the resulting operand
to the accumulated list. The next marker is now exposed. This
stops on the initial zero, with the original rows in order and
the caller's entire live prefix intact. Only the scratch contents
on the free side can have changed.

There are $P$ reads and $P$ writes, each with a move. There are
$j+1$ stream tests and $j+1$ marker tests. Thus
$$
 S_{\rm tape}=\sum_{\rm joins}(4P+2(j+1))\le2S_{\rm op}.
$$
This covers an empty table at cost six. At each join let $H_l$
and $H_r$ be the extra extents of the children in evaluation order.
The left result determines both $P$ and the right child's starting
buffer. The [extent](URMOperandSpace.lean) is $H=\max(H_l,P+H_r)$.
It is unchanged at a unary step and zero at a leaf. Starting with
$f$ free cells, we end with $\max(f,H)$. The [right turn bound](URMOperandDepth.lean)
is $H\le\rho(1+2^A(1+W_{\rm op}))$ for at most $\rho$ descents
into right children on a single path.

The [loop](URMOperandStep.lean) saves on return code $10$ and
restores on $11$. Its [subtree identity](URMOperandRun.lean)
preserves the caller's tag, live operands, gate annotations and
input suffix. Its [first halt](URMOperandStop.lean) remains at
$2D$. The [linker](URMOperandLink.lean) uses the restored values
in the jobs and the [input comparison](URMOperandInput.lean)
applies even when unused bits follow the named input.

### Reversing local jobs on two stacks (PARTIAL, Lean UNVERIFIED)

[Consume](URMJobPairs.lean) the payload and task streams together,
stopping at the end of either one. For each pair, put a zero and
the marked canonical key on one stack. Start the other stack with
a single zero for the node. For each job push its insertion code,
then its multipliers from outermost to innermost, then its load
or skip. For each [instruction](URMJobCode.lean) with an operand,
push the word in forward order before pushing the opcode.

| Bits in pop order | Action of the [loop](URMJobLoop.lean) |
|---|---|
| $0$ | Finish the node |
| $100$ | Restore a key and insert the current result |
| $101$ | Append a product with the stored operand on the left |
| $110$ | Set the current operand to the recovered word |
| $111$ | Append a skip with two copies of the recovered edge operand |

Induct on the task with any pending bits below it. The loop
produces the same current operand, register contents and clock
as recursive execution. At insertion the marked key is reversed
into a plain buffer. Induction on the paired prefix recovers
the original right fold. Normalization gates can be added when
pushing and comparison gates when popping.

A pair with $u$ key bits and $r$ words costs
$$
 22+11u+(17+4W_{\rm op})r.
$$
The key costs $4u+2$ to store and $7u+3$ to recover. The
insertion opcode takes six units to write and nine to read,
including moves and three tests. Allow two input tests per pair.
Each word adds the same opcode operations, two constructor tests
and $4W_{\rm op}$ for the word transfers and moves. The final
input tests and the node stop add seven per node. Each pair
occupies [exactly](URMJobSpace.lean) $4+2u+(3+W_{\rm op})r$
cells before the drain. One seed and at most two attachments
give [$r\le3$](URMJobArity.lean). Use $u\le K_b$ and at most
$2^A$ payloads per node. The [tree sum](URMJobTree.lean) satisfies
$$
 S_{\rm job}\le(80+11K_b+12W_{\rm op})D2^A.
$$
The [metered run](URMJobMeter.lean) returns both the state and
the cumulative job price. Splitting the tape traversal at child
returns [identifies the second projection](URMJobTrace.lean)
with this sum. At a join the left return costs zero for jobs.
The right return uses the operands recovered from the waiting
tape. The root stop and further observations add zero.

### Access to the linker's table (PARTIAL, Lean UNVERIFIED)

The [loop](URMIndexLoop.lean) retains the table as bits across
all jobs at a node. Its [format](URMIndexFormat.lean) has no
dimension dispatch. Every row starts with one and encodes each
key bit $y$ as $1y$. A zero ends the key, then the operand
occupies $W=W_{\rm op}$ bits. A zero instead of another row
ends the table.

Let $q$ be the incoming key length, $u$ the stored length,
$p=\min(q,u)$ and $j=2u+2$. The [probe](URMIndexProbe.lean)
moves the marked key to scratch and saves and restores the
paired query prefix. It always tests for unmatched bits. The
[search](URMIndexSearch.lean) continues past unequal keys,
moving their operands to scratch. On equality [write](URMIndexWrite.lean)
the competition result in place of the first equal operand,
leaving that key unchanged. At the stop push the new marked key
and operand onto scratch and replace the stop. Rewind scratch
onto the remaining table. This restores even a prefix containing
many copies of the same key.

Write $V=9j+9p+2u+5$. Each transfer between two stacks costs
four, including both moves. Rewinding adds a test per marked
bit. Each paired query bit incurs a restore test. The remaining
tests are the row marker, $u+1$ key delimiters, $u+1$ query
tests, end of query scratch and the hit flag.

| Branch | Additional work including the row probe |
|---|---:|
| Unequal, continue | $V+9W$ |
| Equal, stop | $V+4W+3q+2$ |
| Table stop after all unequal rows | $21+17q+7W$ |

A hit discards the query for $3q+1$ and the rewind ends with
one test. A miss pays five for the old stop, $7q+5$ to put the
marked new key on scratch, $2W$ to write the operand and
$5(2q+2+W)+1$ to rewind the new row and finish. The final
[drain](URMIndexDrain.lean) charges $12u+7+2W$ per row and three
at the stop. It releases the keys in plain order, with the
operands on fixed ports. The initial stop costs two.

Let $E$ be the [number of bits](URMIndexExtent.lean) above
the stop. One insertion costs at most $15E+21+17q+7W$ and
increases $E$ by at most $2q+2+W$. Since every task supplies
at least one word, $E$ is bounded by the price $a$ of the
processed pairs. A new pair of price $d$ therefore adds at most
$15(a+d)$. Use $a^2+a+d\le(a+d)^2$ for $d\ge1$ and the drain
bound $6E+3$. Including the seven units of job overhead in
$J$, the [local bound](URMIndexBound.lean) is $15J^2$.

The [gather invariant](URMIndexGather.lean) permits arbitrary
bits below the table. It preserves the right fold on paired
inputs even if their lengths differ. Each [transition](URMIndexStep.lean)
returns the same state and job count together with its table
charge. [Summing](URMIndexRun.lean) over the observed steps
bounds the charge by $15S_{\rm job}^2$.

On the final plain rows [stage the root query](URMIndexLookup.lean)
and [compare](URMIndexQuery.lean) up to the first hit. Pay
$8q+2$ to stage, $4u+9p+5$ per row, one final input test on a
miss and $3q+1$ to discard. This is at most $11q+4+7E$.
The [catalog](URMIndexRoot.lean) has the original terminal
operand and clock. The root extent is bounded by $S_{\rm job}$.
The [execution](URMIndexExecute.lean) and [link](URMIndexLink.lean)
give both prices on the same run as the program and guard.

### Feeding jobs from child operands (PARTIAL, Lean UNVERIFIED)

The [cursor](URMAttachFeed.lean) stores the unconsumed payloads
and the two job stacks. At each visited action it sends the next
available pair to the stacks. For any initial cursor, handling a
concatenation is equivalent to handling the first part and passing
the resulting cursor to the second. A [single group](URMAttachSeeds.lean)
uses zero, one or two operand ports. In the last case the right
operand multiplies the seed and the left multiplies their product.
Taking the projections of the resulting bank gives the previous
job and table run without building a task list.

At a join [push](URMAttachStage.lean) a marker followed by each
right word and reverse the stack once. Match the restored left
operands with the outer groups. Each [inner pass](URMAttachScan.lean)
reads one right word per matched group and saves its marker and
bits on scratch. Rewind scratch upon exhausting either stream.
With an arbitrary initial scratch prefix, the result is that prefix
reversed followed by the original stack. Thus the [outer pass](URMAttachJoin.lean)
can reuse the right stack without consulting a child list again.
For $r$ right rows the [live contents](URMAttachSpace.lean) have
$r(1+W)$ bits across the two stacks, excluding the ports.

An [insertion](URMAttachKeys.lean) changes the ordered key list
exactly as the producer does. A hit keeps the suffix and a miss
appends. The [group lengths](URMAttachGroups.lean) add under
concatenation. Thus the generated descriptions have the same
number of child rows and groups at both levels of every join,
even for empty groups. Each action has a payload and the
[cursor ends empty](URMAttachFull.lean). The [induction](URMAttachAligned.lean)
applies to any initial buffer. The [released bits](URMAttachReleased.lean)
recover these keys with arbitrary trailing data.

Let $a$ count actions visited, $u$ matched unary groups, $l$
matched outer groups and $p$ matched inner groups. On unequal
inputs an action still costs four tests after the payloads run
out. Each action list adds a final test. A unary or left load
costs $2W$ plus two input tests, with two last tests per loop.
Staging costs $(3+2W)r+1+5r(1+W)+1$. On a right pass pay two
tests per matched pair, $4(1+W)$ to save the word and marker and
$5(1+W)$ to restore them. The final two input tests and the last
scratch test cost three. The totals are

| Node | Added work |
|---|---:|
| Leaf | $1+4a$ |
| Unary | $2+(3+2W)u+4a$ |
| Join | $4+(8+7W)r+(5+2W)l+(12+9W)p+4a$ |

The [local bound](URMAttachAllowance.lean) uses $12+9W$ per
action field bit. Each unary header already has one bit per
item and a stop. Staging additionally needs two tests covered
by the node marker, and at most eight times the right table
extent. Reserve this amount for every returned table. The
[subtree induction](URMAttachBound.lean) gives

$$
S_{\rm attach}+8E_{\rm out}\le (12+9W)L_{\rm desc}+8S_{\rm job}.
$$

The right reserve pays for staging once. The local job price
covers the new output extent. The [transition](URMAttachStep.lean)
preserves the previous state and charges on every [prefix](URMAttachRun.lean).
The new [counter](URMAttachTrace.lean) sums these visits in the
same traversal used by the [linker](URMAttachLink.lean).

### Writing the two stacks directly from the fields (PARTIAL, Lean UNVERIFIED)

The payload field precedes the action field. The [first pass](URMFusedBank.lean)
pushes normalized keys. The second pushes an insertion opcode
and the words of each task. For a key of length $u$ the first
pass keeps the old $4+4u$ allowance, including both input tests.
The second pass uses $6+(8+2W)r$ for a task of $r$ words.
Increasing the initial work reading by $d$ increases the final
one by precisely $d$, by induction over the task. A key push
therefore commutes with a job push including the work reading.
Move the first job push through the later key pushes. Equal
lengths let us remove the first pair and induct. Both tapes
grow monotonically, so [every completed prefix](URMFusedSpace.lean)
of either field uses at most one quarter of the whole node's
job allowance for the two stacks.

A [field consumer](URMFusedSink.lean) updates an accumulator
without retaining the decoded item. The [header loop](URMFusedFold.lean)
applies these updates in input order. Induct on the remaining
live marks, allowing arbitrary free cells on the right. On a one,
the item restores the live prefix and returns the actual free
cells for the next iteration. On a zero, return the accumulator.
The result agrees with a left fold, down to the read suffix,
scratch, moves, gates and decisions.

Use the [seed writer](URMFusedSeeds.lean) at the innermost level.
At a [unary node](URMFusedUnary.lean) load the operand before
starting the group. At a join carry the unread right bits, saved
bits and job bank through the [inner loop](URMFusedRight.lean).
At its end rewind the saved bits. The [outer loop](URMFusedJoin.lean)
uses the restored right tape and the next left operand. Thus
the [completed bank](URMFusedReady.lean) has exactly the code,
keys and meters of paired delivery. The previous upper charges
still include the availability tests.

The [new transition](URMFusedStep.lean) replaces just the three
cases executing a node. Split the [trace](URMFusedTrace.lean)
before and after each child. The [subtree induction](URMFusedPrefix.lean)
uses the equal group lengths from the generated script. This
restriction matters because a truncated zip need not agree
with the two independent passes. A short observation is a prefix
of a longer one, and repeated observations after halt are stable.
Thus [every observation](URMFusedExecute.lean) agrees on generated
bits with arbitrary suffix. Any outside input goes through the
producer, so the [input equality](URMFusedInput.lean) does not
need a validity hypothesis. The [solver](URMFusedSolver.lean)
retains its graph, weight and mask hypotheses.

The [port loop](URMFusedPorts.lean) decrements the remaining
length before reading each bit, with one final failed carry.
Every successful read supplies the next available lane.
Discard excess bits if the declared width is too small and pad
unused lanes with zeroes. Induction on the input proves agreement
with indexing the consumed prefix for every countdown. On a
bounded [payload](URMFusedPayload.lean) the dimensions give exactly
the available width. The key writer takes this bus directly.
At a seed the fixed reader supplies both flags and all data bits.

Let $P$ be the total number of these data and seed bits, and
$T_{\rm dim}$ the dimension bits including both stops on every
row. [Split each list](URMFusedWidth.lean) into its header and
items, including on empty groups. The [delivery charge](URMFusedDelivery.lean)
counts one input advance per bit in addition to the earlier read,
then a write and an advance per port. On completion the reader
reports exactly the length used here.

$$
L_{\rm desc}=2D+H_{\rm desc}+T_{\rm dim}+P,\qquad
S_{\rm ports}=L_{\rm desc}+2P\le 3L_{\rm desc}.
$$

### Transferring a completed table (PARTIAL, Lean UNVERIFIED)

Leave the table on its [insertion stack](URMHandoffStop.lean)
when the program reaches its stop. An operand instruction leaves
the bits alone. Search returns the encoding of the updated table
with its old stop. Thus [complete rows](URMHandoffShape.lean)
are available at each return even though the loop carries only
bits. [Reading a row](URMHandoffPop.lean) removes a one, reverses
the marked key twice and loads a fixed word. A consumer receives
the same entry as the head of the reference drain. The remaining
bits decode to its tail. Induct on the initial bit length to
[iterate this step](URMHandoffFold.lean) with an arbitrary
accumulator and an early exit. On a root hit the
[terminal search](URMHandoffRoot.lean) needs no further rows.
Reserve the [full traversal price](URMHandoffReserve.lean) at
the writer's stop. This is an observation of the completed stack.
No control decision uses it.

For a [unary return](URMHandoffUnary.lean) consume one word
per group. A [left return](URMHandoffBranches.lean) writes the
waiting tape directly. On the right return, [pop](URMHandoffRestore.lean)
each saved word into fixed scratch, load its ports and write the
word to a fresh stack followed by a one. The last word arrives
first, so the first word and its leading marker are on top in
pop order. With $l$ left words these bits occupy exactly
$l(1+W)$ cells, one fewer than the waiting block. Stage the
right words directly from the completed right table. The
[two operand stacks](URMHandoffSpace.lean) fit above the old
table stops, excluding the fixed fields and job bank.

The [join reader](URMHandoffJoin.lean) pops the next left word
before the inner groups. Rewinding the right words restores the
same suffix and bank as in the earlier group reader. Both uses
of the [field loop](URMHandoffFields.lean) agree on every
accumulator update. Compare [states](URMHandoffState.lean) by
draining their tables only in the specification. Each
[transition](URMHandoffStep.lean) commutes with this comparison,
so [every finite observation](URMHandoffSample.lean) agrees,
including on a short input. This compares two versions of the
streaming reader. The earlier comparison with paired jobs still
requires aligned fields. The [stack invariant](URMHandoffInvariant.lean)
then gives the [exact final encoding](URMHandoffExact.lean) on
a generated description with enough steps. It includes the final
stop, has no trailing bits and occupies at most $S_{\rm job}+1$
cells. [Sealing](URMHandoffLink.lean) uses the clock and operand
of the same run.

Count two units per operand bit at all table outputs, even if
the root stops early. These pay for a write and advance at the
receiving port. For $l$ left operands and $p$ pairs add
$(6W+5)l+2W(l+p)$ at a join. For each left word the scratch
read and port load cost $4W$, writing the marked word costs
$2(W+1)$, and reading, advancing and testing the marker cost
three. The final term pays for port loads in both group loops.
The [local inequalities](URMHandoffCost.lean) use actual group
counts including empty seed lists. With $S_{\rm hand}$ the sum
of these charges, the [subtree induction](URMHandoffTree.lean)
gives

$$
S_{\rm hand}+6E_{\rm out}\le 8S_{\rm job}+S_{\rm attach}.
$$

Every row occupies at least $W+2$ bits, enough at rate two for
the output ports and at rate six for the possible left rewrite.
Use the left reserve once at the join. The earlier attachment
price covers the group term in this inequality. The node's
local job price bounds the new extent. The program never needs
to compute this structural sum.

### Generating and testing rank codes (PARTIAL, Lean UNVERIFIED)

Let $p$ count the pins of a proposal, $h$ its padded length and
$N_p=(p+1)^p$. The [coordinate list](URMCodeLayout.lean) starts
with all $b$ slots and skips inactive labels when assigning
digits. At an insertion it continues with the new pin and the
old occurrences. At a join it continues with the left and right
occurrence blocks. Each pin has a unique inverse address.

At the start of each group [emit and fetch](URMCodeSource.lean)
one untagged child record. For a join concatenate both rows
before the fetch. In [row order](URMKeyBitsRow.lean) a child
with $m$ occurrences supplies two $b$-bit masks, $m$ pairs of
endpoint words, $m$ selection flags and $b+m$ rank words.
On reached states the width is $d$ because the private and
occurrence counts are each at most $3b$. Thus a child costs

$$
W_b(m)=2b+m+(b+3m)d\le W_*=5b+10bd
$$

bits in each direction. Let $U$ be the sum of the one or two
widths. The fetch recovers every bit and leaves any suffix
intact. The [payload projections](URMCodePayload.lean) use the
given dimensions to recover the left activity mask for generation
and to supply both tests with the original fields.

The [counter](URMCodeClock.lean) starts with the bag activity
bits followed by constant enables. A $d$-bit adder adds the
enable at each position into a running count. The resulting
word is $p$ since $p\le h\le V_*<2^d$. It costs $5hd$ gates.
Start with zeroes at all $h$ positions. Emit before advancing,
with carry one entering at the right. At a [register](URMCodeWheel.lean)
with enable $a$, digit $x$ and carry $c$, set

$$
i=a\land c,\qquad z=i\land[x=p],\qquad c'=z\lor(c\land\neg a).
$$

Add $i$ to the digit. A switch clears the sum on $z$ and $c'$
goes left. Even at $p=2^d-1$ the discarded overflow cannot
change a digit. The comparison, controls, sum and switch use
$2d+1+5+5d+3d=10d+6$ gates. Blanks pass the carry unchanged.
A digit receiving no carry holds its value.

The [suffix trace](URMCodeCycle.lean) ends with the suffix back
at zero and its only outgoing carry. A leading live position
therefore visits $0,\ldots,p$ in order, one suffix run per
digit. A leading blank simply prefixes zeroes. The empty suffix
emits once. The resulting [trace](URMCodeTrace.lean) agrees with
the strictly ordered [Cartesian product](URMCodeProduct.lean)
position by position. The product, digit bank and generator with
$(2^d)^h+1$ steps now serve as references.

The [reference writer](URMCodeWriter.lean) tests a phase flag that
starts clear. A clear flag contributes a one and $hd$ payload bits.
The first carry out contributes a zero and terminates the run.
For a phase on the [trace from reset](URMCodeRaw.lean) the least
number of advances to the stop flag exists. With a clear flag
this number is positive, and the tail of a shortest trace proves
strict decrease. The measure occurs only in the proof.

The [counter bank](URMCodeBank.lean) stores the top digit in
$d$ bits, the flag in one bit and the $h$ registers in $d+1$
bits each, enable first. Induction on the strip gives exact
readback over any suffix. Its width $B_d(h)=d+1+h(d+1)$ is
unchanged by an advance. The [loop](URMCodePump.lean) loads the
initial bank and then the bank returned by every advance, using
the fetched values for the next phase. The last reload delivers
the set carry. There are $(N_p+1)B_d(h)$ reads and as many writes.

Generation and [filtering](URMCodeFilter.lean) used separate
traversals in the reference. The producer now writes one raw
record to an empty tape and immediately consumes it. A [single
fetch](URMCodePacket.lean) provides both the original payload
and the projections onto its words. The terminal phase writes
and reads only a zero.

For the [rank test](URMCodePadded.lean) keep all $h$ words.
At each target count strictly smaller enabled sources. By the
[address bijection](URMCodeMasked.lean) this counts each pin
once, even among ties. Compare the count to the fetched word
extended by a high zero. Complement the target enable and OR
with equality before the running AND. For example the live
digits $(0,0,2)$ pass, independently of any blank words.

The [child test](URMCodeSides.lean) compares all ordered pairs
of its $l$ padded positions, including the diagonal. The common
bag comes first. Skip the new pin at insertion or the other
occurrence block at a join. Two carry comparisons, masking by
the tested child's own activity, XOR and complement cost
$6(d+1)+(6d+2)+2$ per pair. Guard each column result before
the inner conjunction and each row result before the outer
conjunction. Use the first child's activity for both axes and
both children. Each guard with its AND costs three gates. Thus

$$
\begin{aligned}
A_d(h)&=h(hC_d+2(d+1)+4),\\
H_d(l)&=l(l(12d+13)+3).
\end{aligned}
$$

Charge $5hd+N_p h(10d+6)$ for generation. For each of the $N_p$
proposals charge $A_d(h)+H_d(l)+1$ for insertion or
$5b+A_d(h)+H_d(l)+H_d(r)+3$ for a join with $r$ padded right
positions. At each slot five gates check agreement and exclude
double coverage, including the running AND. The [prices](URMCodeGates.lean)
hold on all input bits, even with incompatible rows.

The [writer and filter costs](URMCodeBitCost.lean) also hold
on child payloads which encode no row. The left mask determines
$p$. With $L_0=N_p(hd+1)+1$ and $L_1$ the actual filter output
length, there are $N_p$ tests, $2(N_p+1)B_d(h)+2L_0+L_1$
transfers and $3N_p+2$ decisions before draining the stack,
excluding the initial child transfer. Copying only successes gives
$L_1\le L_0$. This cost statement does not assign a matching
interpretation to malformed rows.

For encoded children [acceptance](URMCodeAccepted.lean) means
that exactly one admitted code has the given live words.
Indeed each passing digit equals a lower count and hence fits
the alphabet. Its unsigned value determines the unique digit,
and the child tests give the required restrictions. Conversely
agreement on live words suffices because the guards exclude all
other positions. The actual writer pads with zero. Thus
[admission](URMCodeAdmission.lean) gives exactly the reference
lists in order. Equal trial outputs are still charged separately.

Start the [stack](URMCodeStack.lean) with a zero. Push the marked
record with all padding on a successful test. A failure leaves
the stack unchanged. Induction on the [phase sequence](URMCodePumpTrace.lean)
identifies the stack with the passing subsequence in reverse
order. The proof allows previously pushed records, a stop and
any suffix below the new records.

For $M$ successes and $j=hd+1$, the [space bound](URMCodeRoom.lean)
on this stack together with the temporary raw record is
$1+\min\{N_pj+1,Mj+j\}$ bits. The leading one pays for the
stack stop. At a raw write the previous successes and the
current record use at most $N_p$ records. The final raw stop
requires one more bit. An alternative allowance is $M$ records
and one temporary record. A push reuses the space released by
consuming the temporary record. The separate bank, projection
wires and local values are outside this logical bound.

The [reader](URMCodeDrain.lean) uses the [range and membership
proof](URMCodeBounded.lean) on each pop. The digit already fits
the alphabet, so its unsigned value determines the original
word without a remainder. Each one consumes at least the marker,
even for $h=0$. The final zero leaves any suffix unread. The
[trial fold](URMStreamCodes.lean) updates its accumulator before
the next pop. It runs the last passing code first, giving the
right fold of the [reference sweep](URMCodeSweep.lean). Neither
the counter loop nor this fold retains a pending operation per
proposal. The writers for successful trials have separate costs.

The child record, bank, raw tape and stack together cost
$U+(N_p+1)B_d(h)+(N_p+M)(hd+1)+2$ writes and as many reads,
including both stops even for $M=0$. Separately charge one unit
to branch on a bit already produced or read. The phase flag,
raw marker, test result and compact marker contribute

$$
(N_p+1)+(N_p+1)+N_p+(M+1)=3N_p+M+3\le7N_p .
$$

This uses $M\le N_p$ and $N_p\ge1$. Equality holds for a
compatible join with no pins.

### Common trial allowance (PARTIAL, Lean UNVERIFIED)

Let $S_b(v,r)=P(r,d)+r+K_d(v,r)+U_d(v,r)+Q_b(v,r)+J_d(v,r)+Z_d(v,r)$.
On rejection the surviving masks are empty and the entry is
discarded. On acceptance [signedFinish](URMForestEmit.lean)
returns the gathered entry with the projection sign.

| Trial | Gates in the additional counter |
|---|---|
| [Active insertion](URMForestActivate.lean), per admissible code | $J_d(b,r)$ for $r$ old occurrences |
| [Forget](URMForestUnary.lean) | $S_b(v,r)+r+2$ |
| [Join](URMForestJoin.lean), per admissible code | $S_b(v,r)+r+b$ |
| [Edge](URMForestUnary.lean), per decision | $S_b(v,r)+6(d+1)+3d+r+(2d+1)+6+2b$ |

At an introduction all $b+r$ output tokens are enabled. The rank
of the new pin is at most $b+r+1$. There are at most $3b$ old
occurrences. The unchanged branch copies its row. Forget tests
inactivity or coverage, and join ORs the two coverage arrays.
For a new edge the [minimum](URMForestMinimum.lean) uses a comparison
with a common low zero bit and $d$ switches. Each [score word](URMForestFeed.lean)
costs one complement for its low bit. The [edge guard](URMForestMatching.lean)
tests equality, activity and permission to take. Its six gates
besides equality compute one activity AND, a two-gate NOR of
the coverage bits, an AND with equality, a complement of the
decision and an OR. There are two further gates per updated slot.
An inactive skip copies the input with sign one. A failed matching
guard still incurs the full charge.

The [trial bound](URMForestTrialCost.lean) and the additional
[admission allowance](URMCodeAllowance.lean) per visit are
$$
\begin{aligned}
\Gamma_b&=S_b(V_*,R_*)+6(d+1)+3d+R_*+(2d+1)+6+2b,\\
\Xi_b&=5V_*d+V_*(10d+6)+5b+A_d(V_*)+2H_d(V_*)+3.
\end{aligned}
$$
The [insertion groups](URMForestInsertBatch.lean) include all
admissible codes even at an occupied slot. The [other groups](URMForestGroups.lean)
charge every forget, both edge decisions and all admissible joins.
The full unfiltered code space pays for the mask count even
when no proposal passes. The raw tape and stack each use at
most $N_p(V_*d+2)$ bits each way since $M\le N_p$ and $N_p\ge 1$.
The bank adds at most $4N_pB_d(V_*)$ transfers, using $N_p+1\le 2N_p$.
Writing and reading the child record adds $2U\le 4W_*$ transfers
once per group. Thus the transfer allowance per visit is
$T_b=4W_*+4B_d(V_*)+4(V_*d+2)$.

[Forest.build_all_carries](URMForestProducer.lean) reserves
room for the raw reader, all three tag generations and both
passes over each child table. [Stream.wordProduce_bound](URMStreamWordTree.lean)
charges the arithmetic and control of the readers and tag writers. The
[input reader](URMForestFrameInput.lean) adds the description
arithmetic, framing, carry tests, list and return traffic and pop tests. With $J_{\rm vis}$ visits and
$P_{\rm tab}=4D(2^A+2^{2A})$ positions for scanning and collection,
the three additional bounds before adding $S_{\rm op}$ are

$$
\begin{aligned}
 \text{gates} &\quad J_{\rm vis}(\Gamma_b+\Xi_b+6\sigma_b+\theta_b)+D2^{2A}\rho_b,\\
 \text{traffic} &\quad J_{\rm vis}T_b+8P_{\rm tab}(K_b+1)+16D+24J_{\rm vis},\\
 \text{decisions} &\quad 7J_{\rm vis}+P_{\rm tab}C_{\rm tab}+F_{\rm desc}+C_{\rm desc}+H_{\rm desc}+2D.
\end{aligned}
$$

The two description transfers are already in the earlier bound.
On a valid named input each costs exactly the length of the
description. Combining them with the decisions gives the
[bound](URMForestFramePrepare.lean) $7J_{\rm vis}+P_{\rm tab}C_{\rm tab}+4T$.
Indeed $F_{\rm desc}\le L_{\rm desc}$ and
$C_{\rm desc}+H_{\rm desc}+2D\le L_{\rm desc}\le T$. Scratch transfers
and head movements are in the traffic line.

Forget and edge nodes scan their tables even though they have
no code loops. The loop requires the supplied count to cover the
nodes of the decoded outline. Under that hypothesis use the
decoded node count for $D$ and the actual description transfers
as an allowance for its tests. On valid named inputs
[the supplied node count](URMForestFramePrepare.lean) suffices
and equals [the decoded size](URMForestInput.lean).
The [solver laws](URMForestSolver.lean) are unchanged.
An initial solve and either walk pay once, with $J_{\rm vis}\le D2^A$.
The probe allowance uses $D2^{2A}$. Raw arithmetic, child scans
and code loops use $D2^A$. With $H_b=4(8(K_b+1)+C_{\rm tab})$, the
coefficient of $D2^{2A}$ is $H_b+\rho_b$ and that of $D2^A$
is $\Gamma_b+\Xi_b+T_b+7+H_b+6\sigma_b+\theta_b+40$ before adding
$S_{\rm op}$. The $40$ uses $16D+24J_{\rm vis}\le40D2^A$.
Both coefficients are polynomial in $b$, using $\rho_b\le 5hK_b$.
The additional operand coefficient $16+2W_{\rm op}$ is polynomial
in the five dimensions by the address and value field bounds.
Each directional bound includes both description transfers.
In the sum of these bounds the other direction's reservation covers
the framing, carry and pop tests of the chosen walk. Only one walk is executed.
The allowances in `Forest.uniform_scans`
and the actual three totals plus $S_{\rm op}$ in [Forest.uniform_metered](URMForestUniform.lean)
therefore fit $(L+B+2)^k2^{(k+270)b(\ell+1)}$ for a common $k$.

[The released description](URMSpoolInput.lean) yields the same
program, guard and unread suffix. The [solver laws](URMSpoolSolver.lean)
therefore apply to the new traversal. Keep the preceding measured
sum $Z$ as an allowance, even where its writes overlap the new
charge. Since $Z\ge2L_{\rm desc}$,
$Z+W_{\rm put}\le21Z+5$. In [uniform_spooled](URMSpoolUniform.lean)
five extra powers of $L+B+2\ge2$ suffice for both walks.
The [new solver](URMOperandSolver.lean) uses the program returned
by the traversal with all three new stacks. Since
$2L_{\rm desc}+S_{\rm op}\le Z$ and $S_{\rm tape}\le2S_{\rm op}$,
the [replacement](URMOperandUniform.lean) keeps the same $21Z+5$
bound. For $S_{\rm job}$ the [coefficient](URMJobInput.lean)
is polynomial in the five dimensions. Take the larger degree
of the two bounds and add five to cover the sum in
[uniform_jobs](URMJobUniform.lean).

For the linker table and root use $F=(80+11K_b+12W_{\rm op})D$.
The [new allowance](URMIndexBudget.lean) is
$$
 15F^2 2^{2A} + 11K_b+4 + 7F 2^A.
$$
Its three coefficients are polynomial in the five dimensions.
Apply the degree argument again for [both walks](URMIndexUniform.lean).
The [reader](URMIndexInput.lean) supplies the same program,
guard, suffix and previous charges. The [solver](URMIndexSolver.lean)
retains the optimum, size histogram and inverse maps under the
same input assumptions.

For seed width $d$ use $L_{\rm desc}\le D(K_b+d+10)2^A$.
The [attachment allowance](URMAttachBudget.lean) adds at most
$((12+9W_{\rm op})D(K_b+d+10)+8F)2^A$. The coefficient is
polynomial in the same five dimensions. The [reader](URMAttachInput.lean)
returns the previous program and charges together with this
counter. [Both directions](URMAttachUniform.lean) have a common
degree, and the [solver and suffix](URMAttachSolver.lean) keep
their specifications.

The [two field passes](URMFusedUniform.lean) preserve the measured
sum. The [delivery allowance](URMFusedBudget.lean) is at most
$3D(K_b+d+10)2^A$. Its coefficient uses the same five dimensions.
[Both walks](URMFusedTotal.lean) pay this additional term just once.

The [direct reader](URMHandoffInput.lean) preserves the guard,
program, suffix and all previous counters. Its
[solver](URMHandoffSolver.lean) uses the same hypotheses.
The [extra charge](URMHandoffBudget.lean) increases the total
to at most nine times the previous bound. [Both directions](URMHandoffTotal.lean)
therefore fit the same form with five more powers of $R$.

The [dispatch bound](URMDispatchTotal.lean) adds a polynomial
and a polynomial times $2^A$. The [serial counter bound](URMCounterTotal.lean)
then increases this total by at most a factor of nine.
The [width allowance](URMWidthBudget.lean) adds at most
$7DU_b^*2^{2A}$. Its coefficient is polynomial in the same
dimensions. The [common bound](URMWidthTotal.lean) includes
all three charges once before either walk on a valid named input.

The [returning interpreter](URMHeadTotal.lean) increases the
previous total $Z$ to at most $13Z+1$. The [position tape](URMPulseTotal.lean)
then adds at most four times the walk gates plus four. Each
step fits five more powers of the input factor. The [joint
solver](URMPulseUniform.lean) uses that same degree on both guard
branches and both walks.

The serial costs $C$ and $S$ fit thirteen times their original
gate counts. The [walk bound](URMSerialBudget.lean) uses
$M\le15(6m+9d)$ for unranking and $M\le15(6m+6d)$ for ranking.
Consequently the arithmetic and mask additions fit $15G$.
The net bank increase $mJ$ fits twice the earlier evaluator
surcharge by $h\ge m$ and positivity of the evaluation charge.
These bounds draw on separate terms. The [combined estimate](URMSerialUniform.lean)
increases the previous total by at most a factor of sixteen.
Five more powers of $L+B+2$ cover this in either direction.

**Conditional memory bound.** Let $Z$ be the measured total after
the serial charges and $R=L+B+2$. For a [valid trace](URMMemoryTrace.lean)
of $N$ accesses on $H$ bits put $D=\sum i$ over the addresses.
Encode each access as $1^i0$ followed by the write flag and data.
The [interpreter](URMMemoryScan.lean) saves the prefix, pushes the old
bit for either mode, switches in the new bit on writes and restores
the prefix. Its price is $13D+18N+1$. The [total](URMMemoryPass.lean)
adds $2H+2(D+3N)$ to supply the input, $5N+1$ to put the old
bits in chronological order and $2H+2N$ for both output tapes.
For $H,N\le U=(R+Z)^{p+1}$ it is at most $52U^2$, using $D\le HN$.
The sum including $Z$ fits $53U^2$. The [degree calculation](URMMemoryGrowth.lean)
first absorbs $R+Z$ by increasing the previous degree $k$ by ten.
The power $2(p+1)$ and the constant give degree
$(k+10+270)2(p+1)+10$ in the [common estimate](URMMemoryUniform.lean).
This covers a supplied trace alongside either walk. The correspondence
between any remaining solver operations and such a trace, the size
hypotheses and the generation cost still need proofs.

**Generating a local trace (PARTIAL, Lean UNVERIFIED).** Consider
one complete key $w=1^u0\,1^v0\,x$ followed by any suffix.
The private and edge counts satisfy $u,v\le3b$. Put

$$
N=7b+1,\quad d=\lfloor\log_2 N\rfloor+1,\quad
k=|x|=b(2+d)+v(1+3d),\quad h=|w|\le K=11b+2+10bd.
$$

The [width identity](URMTableWordFrame.lean) holds for every
payload of that length. The [caller](URMFrameSupply.lean)
renews a unary slot tape for $7b+1$ and supplies its second copy
to the reader. [Seeding](URMFrameSeed.lean) saves $b$ marks and
creates both a terminated unary $N$ and $N$ fuel marks for
$33b+7$. For each positive word of length $z$ before the stop,
[halving](URMFrameDepth.lean) uses one fuel mark, produces a
depth mark and costs $3(z+1)+2\lfloor z/2\rfloor+10$. The
discard at the end costs $3(N-d)+4$. Thus the reader's
[initialization](URMFrameCapacity.lean) costs
$I\le33b+7+N(5N+16)+4$. The fuel bound follows by induction,
since halving any positive $z$ reduces it by at least one.

Save the two tags, copying the $v$ ones of the second.
Each [clock pass](URMFrameClock.lean) rebuilds the depth tape.
Append $2+d$ marks for each slot and $1+3d$ for each edge.
Discard the depth tape and take one bit for each clock mark.
The [capture and reversal](URMFrameReader.lean), including
initialization and excluding slot renewal, cost

$$
I+5(u+v+2)+2v+b(7d+8)+1+v(3(7d+1)+5)+1
+3d+1+7k+1+5h+1.
$$

For the saved word the [generator](URMFrameCursor.lean) has
three destinations for every mark of the old unary address.
Write it to each command stack and to the next cursor, which
starts with one mark. At position $i$ add a blank cell and
the respective trailers $01w_i$ and $000$. This takes $9i+22$
per position and a stop test. Reverse the read stack, then
reverse the write stack onto it. With $F=\binom h2$, the two
[tracks](URMFrameTracks.lean) contain $2F+6h=h^2+5h$ bits in
total. Including both reversals the price is $19F+52h+3$.
The [trace induction](URMFrameTrace.lean) writes a blank
interval and reads the resulting word while preserving both
margins. For the whole memory $H=h$, the $2h$ accesses have
address sum $2F$. [Replay](URMFrameReplay.lean) costs
$30F+66h+2$ and yields memory $w$ and old contents $0^hw$.
The last cursor drops the first $h$ answers for $5h+1$.
Thus [generation through readback](URMFrameTransfer.lean)
costs $49F+123h+6$. Including the reader and slot renewal,
the [per-call bound](URMFrameBounds.lean) is
$A_b=64K^2+224K+32+(7b+1)$.

The [interface](URMFrameInterface.lean) identifies the bit
results with the earlier fetch and relay for a good key.
[Insertion](URMFrameInsert.lean) compares the readback and
uses only the prefix through the first hit. [Reverse popping](URMFrameRaw.lean)
recovers the collected table, including its old counters. The
[child return](URMFrameReturn.lean) restores the packed rows
and suffix. The [counted group](URMFrameSeries.lean) applies
the consumer in order and returns the suffix. The new cost
measures the invocations inside these loops. Write $E$ for
raw emissions including duplicates, $S$ for child rows seen
before doubling for return, and $J$ for inspected insertion
records. Count repeated right scans at a join in $S$. With
$D_0$ nodes and $A$ the previous attempt exponent, the
[tree bound](URMFrameTree.lean) is

$$
W\le [2(E+S)+J]A_b\le7D_0 A_b 2^{2A}.
$$

The first term counts both raw passes, both child passes and
the actual search prefixes. The [uniform estimate](URMFrameUniform.lean)
adds $W$ once to either previous serial total. Only these local
transfers have generated traces. Conversion back to dependent
fields, application of the consumer and the other actions of a
controller are outside this additional charge.

**Recovering the instruction count (PARTIAL, Lean UNVERIFIED).**
Let $n$ be the score exponent and $m$ the edge count. With
$P=n+1+(m+1)(m+2)$ the program length for $r$ instructions is

$$
T(r)=r^2+2r+(2r+1)P,\qquad T(j+1)-T(j)=2(P+j)+3.
$$

From unary $n,m$ use the slot clock with $m+1$ iterations of
width $2+m$ on $n+1$ initial marks. The [initial pin and
countdown](URMExtentSeed.lean) each contain $P$ marks, at cost
$I'=7m+1+4+(m+1)(7m+8)+1+3m+1+7P+1\le16P$.
The [scan](URMExtentScan.lean) saves all code bits. After
$T(j)$ bits, a further bit makes one instruction mark. Copy
the pin twice into the countdown, append two more marks and
increase the pin by one. The current bit accounts for the
third extra position. These are differences of total lengths,
so the scan need not recognize opcodes. On an exact tape the
[last countdown](URMExtentExact.lean) is empty, including when
$r=0$. With $T=T(r)$, [restoration and recovery](URMExtentRead.lean)
cost

$$
C_T=I'+8T+\sum_{j<r}\bigl(14(P+j)+8\bigr)
+1+3(P+r)+1+5T+1\le39T+3.
$$

Here the sum fits $7(T-P)$ and $P+r\le T$. The
[named handoff](URMExtentNamed.lean) supplies the exact length
identity. On guard rejection the [session](URMExtentThread.lean)
skips the scan. Otherwise split the $m$ edge marks for $7m+1$.
Use one copy for recovery. The other controls the chosen
[decision loop](URMExtentWalk.lean) for $3m+1$, including
the final stop test. One mark moves per [block](URMExtentDrive.lean),
rebuilding the instruction counter for $5r+1$ per solve.
The [probe](URMExtentReuse.lean) returns the clock, program
and original bank. Both [unranking](URMExtentDown.lean) and
[ranking](URMExtentUp.lean) pass those three results to the
next step. Induction on the remaining decision marks gives
the earlier serial trace, the three restored input tapes and
an increase of $j(5r+1+3)+1$ for $j$ remaining probes.

The [increment](URMExtentPrice.lean) for the passing branch
is $C_T+(m+1)(5r+1)+10m+2$. It fits 39 times the old serial invoice
plus three, since that invoice includes $T$ and $(m+1)(r+2)$.
Two further increases of five in the common degree cover the
increment [in either direction](URMExtentUniform.lean). The
[meter](URMExtentMeter.lean) projects the final counter of
the chosen walk and gives zero on rejection. Its [bound](URMExtentMetered.lean)
therefore holds with the row charges and the full earlier invoice.
The [solver statement](URMExtentSolver.lean) assumes a valid
rooted nice decomposition and absolute edge weights at most
$2^B$. For the restricted inverse laws both masks are subsets
of the introduced edges. The scan assumes the length identity
and supplies no syntax check. The typed port layout, rewind and
release in that version use natural lengths.

**Recovering the guard and port timers (PARTIAL, Lean UNVERIFIED).**
Write $n=\lfloor\log_2m\rfloor+1+B$ with zero logarithm at
$m=0$, $c=n+2+(m+1)^2$, $H=m(n+3)$ and $I=g+H$.
[Assembly](URMRibbonNamed.lean) supplies both the input length
$I$ and the earlier program identity for $T$. Only the weight
precision $B$ arrives as a separate unary word. The mask and
histogram selector arrive on ordered ports.

[Measure](URMRibbonMeasure.lean) the force mask by copying it
with a constant-one map, returning the original mask and $m$
marks. Keep a copy of the marks. For $m>0$ make fuel and a
terminated copy, and append one mark to the precision word
per [halving](URMRibbonScore.lean). At zero append one mark
directly. The new word has length $n$. The splits and halving
cost $C_s\le5m^2+35m+10$. Split this word twice for instruction
recovery, the cell seed and the socket. Split $m$ five times
for recovery, decisions, edge selectors, the two factors of the
square and repetition of the socket width. [Copying](URMRibbonTile.lean)
an inner word of $b$ marks $a$ times costs $a(7b+4)+1$ and
returns the width. Append the square to the $n+2$ cell seed.
Keep the socket timer after making the bank timer. The
[width charge](URMRibbonSizes.lean) satisfies $C_w\le64c+7H$.

Count the input and return its bits. [Pair off](URMRibbonGuard.lean)
one input mark with each bank mark, renewing the bank timer.
The surplus times the guard scan. For $F(x)=18x+3$ the
[setup charge](URMRibbonGate.lean) is

$$
S=4m+F(m)+C_s+C_w+F(I)+7H+1+5g+1
\le128c+32H+23g+18.
$$

On rejection cancel $n+2$ marks against the cell timer.
[Fill](URMRibbonZero.lean) the histogram positions with zeros,
push the bias bit and then $n+1$ zeros. This includes the
live bit. [Duplication](URMRibbonReject.lean) gives the answer
and its ordered readout. The extra charge fits $36c$.
On success the earlier instruction recovery uses the two
reserved timers. Neither recovery nor guard extraction validates
the input syntax.

**Field and register execution (PARTIAL, Lean UNVERIFIED).**
A [field read](URMRibbonSlice.lean) consumes and renews each
mark once. Save only genuine source bits, but put a zero
on the output scratch stack at every missing position.
Reverse scratch on exhaustion. After $j$ iterations the
[total length](URMRibbonSpace.lean) of the source and return
stack is unchanged, the two halves of the timer keep the
original timer length and scratch has gained $j$ bits.
[Adjacent reads](URMRibbonSplit.lean) give exactly the two
projections of the combined draw with the same final cursor.

The [pins](URMRibbonPin.lean) contain a cell followed by two
selector lists. The [block](URMRibbonInstruction.lean) reads
both flags, then both pins. The past marks determine the
length of each register list. [Visit](URMRibbonSweep.lean)
every socket and register selected for inspection, consuming one
selector bit per record, regardless of its value. Only the first
set selector wins, with [a fresh lock](URMRibbonPlug.lean) for
registers. [Copy](URMRibbonIssue.lean) the left edge list before
use to support the third socket scan for skips. Run the previous
arithmetic and both switches. [Reverse twice](URMRibbonOutput.lean)
to prepend the result to the file. Only then add a past mark.
[The last pin](URMRibbonFinish.lean) returns the timer for the
next solve. Rewind and release run to exhaustion. The [replay](URMRibbonPlay.lean)
agrees on the answer, unread suffix, both restored inputs,
released stack and original counters even for short tapes.

At a [pause](URMRibbonBoundary.lean) after $j$ of $r$ blocks
a complete program and bank occupy, including their saved bits,
registers and indicated timers,

$$
 T+jc+H+(n+3)+c+m+j+(r-j)+H\le4T+2H.
$$

The file fits the code prefix, the final pin occupies $c+m+r$
and $n+3\le c$. The [continuation](URMRibbonCapacity.lean)
agrees with an uninterrupted run. This count excludes the
surrounding walk and scratch inside the arithmetic.

The [probe](URMRibbonBank.lean) reads and restores $H$ bank
positions. The two masks drive [flag updates](URMRibbonRelay.lean).
The socket timer, less its first two marks, times the score
copy. The [reverse layout identity](URMRibbonExact.lean)
shows that the entire padded field can be reencoded unchanged,
so the [raw update](URMRibbonPatch.lean) agrees with the old
bank operation. The probe releases the conditioned bank and
returns the renewed timers. The [marker](URMRibbonMarker.lean)
starts with a one before $m$ zeros. Each decision borrows the
edge timer, reads a complete marker prefix, rewinds and pushes
one zero. Its [retirement](URMRibbonRetire.lean) consumes
$2m+1$ bits. The marker allowance is
$M=7m+3+m(24m+5)+3(2m+1)+1\le24c$.

For each solve let $A'=T+(3r+1)H+r^2c$ and $W'=(r+1)c$
be the [read and write totals](URMRibbonTraffic.lean).
There are $O=(3r+1)m+r^2$ offers. Count $7r+3+O$ fields
and $5r+2$ sweeps. In the written operation account, each
field uses at most 17 per position for timing, saving, scratch
and reversal, plus two stops and up to two per position for
delivery. Each offer adds six for the selector and lock.
Allow a stop per sweep, five per real bit on rewind and
a stop for each sweep and the program. The [loop budget](URMRibbonReserve.lean)
is therefore

$$
\begin{aligned}
&17A'+2(7r+3+O)+2A'+6O+(5r+2)+5A'+(5r+3)\\
&\quad{}+11r+(18rm+3r)+(5r+1)+12W'+2(r+1)+3W'+1\\
&\le U=64(A'+W'+r+2).
\end{aligned}
$$

The second line includes flag timers, edge copies, past marks,
cell pushes and release. Use $rm\le O\le A'$. The bank
read, return, renewal and release fit $64(H+1)$ per probe.
The [session](URMRibbonSession.lean) adds the setup and disabled
answer on rejection or $S+M+U+m(U+64(H+1))$ on success.
Both [walks](URMRibbonWalk.lean) compute the allowance from
the same returned tapes as the answer. The [solver](URMRibbonSolver.lean)
inherits the hypotheses and conclusions above.

The evaluation and probe allowances fit 128 times the earlier
head charge by its closed formula. That charge covers $2c$ in
the passing branch. The disabled output already receives $2c$
in the other branch. Thus the [new charge](URMRibbonPrice.lean)
fits $204Z+32H+18$ for the previous serial invoice $Z$.
The dense input covers $H$ by the pair count. Including the
input and applying the factor bound twice gives a [common
degree](URMRibbonUniform.lean) increased by twenty for the
sum with the earlier frame, extent and serial charges.
The proofs compare counters and allowances. A physical
execution trace for the entire computation remains open.

**Six incoming words (PARTIAL, Lean UNVERIFIED).** Start at
[Handoff.readInput](URMHandoffInput.lean) with the named input
and its dimensions. For each word generate the write and read
tracks, run the memory scanner, retain the chronological
readback and [release the spare memory](URMDeliveryRelay.lean).
A $d$-bit transfer costs $D(d)=49\binom{d}{2}+126d+7$. The
last $3d+1$ is the release. With $T$ program bits, $g$ guard
bits and $H=m(n+3)$ bank bits the six charges sum to

$$
D(B)+D(T)+D(g+H)+2D(m)+D(m+1)+4(3m+1).
$$

The last term covers both endpoints of the two masks and
selector. The [typed interface](URMDeliveryRun.lean) reads
those ports back into buses. The [raw interface](URMRawInput.lean)
leaves the words on tapes and retains the same allowance.
The request itself is an index or matching on a separate
input tape. Only one direction runs.

Let $R$ be the named input length plus $B+2$ and $Y$ the
previous sum including the ribbon charge. The [program and
guard](URMDeliveryLedger.lean) fit the serial invoice together
on either branch, and $H+1\le R$. All six lengths fit $u=R+Y$.
The [transfer estimate](URMDeliveryBounds.lean) is therefore
$150u^2+768u+42$. The square estimate gives room for $53u^2$
and the next factor of 21 absorbs delivery plus $Y$ since
$u\ge2$. For previous degree $k$ this gives
[degree $2(k+280)+15$](URMDeliveryUniform.lean).

**Field heads and socket batches (PARTIAL, Lean UNVERIFIED).**
The [field machine](URMSpindleHead.lean) uses the live and
vacated portions of six stacks. Gathering moves one timer mark,
returns a fresh mark and saves a real source bit when present.
Put the bit, or a padding zero, on scratch. The second phase
moves scratch onto the ordered stack. The [trace](URMSpindleTrace.lean)
has $2d+2$ transitions on $d$ marks. At source length $a$ the
[exact cost](URMSpindleExact.lean) is $17d+2-4\max(0,d-a)$.
The four units saved per padded position come from replacing
a pop and a push by a failed observation. The [potential](URMSpindleSpace.lean)
adds four times the unread timer length and the scratch length
to the number of physical cells. It never increases. With fresh
heads each prefix fits $5d$ cells plus the original cursor
contents. [Reuse](URMSpindleReuse.lean) permits arbitrary stale
bits on the free sides.

For a [probe](URMRawProbe.lean) copy the required mask and
process one socket per copied bit, including zero bits.
[Exchange](URMSpindleCycle.lean) the two timer heads and
turn each ordered field onto a common stack. The [batch](URMSpindleBatch.lean)
accumulates the padded input prefix in reverse. [Rewind and
turn](URMSpindleSettle.lean) to restore the entire original
bank and deliver that prefix above any destination suffix.
The [result](URMSpindleReplay.lean) for $j$ rows of width $d$
costs at most $j(32d+6)+3$ and adds at most $7jd$ cells at
exit. The row tape retains its capacity. The [bank reader](URMRawLoad.lean)
specializes this to $j=m$ and $d=n+3$. Including the row copy
gives $32H+24m+6$. The [update](URMRawBank.lean) takes the
returned socket timer and ordered prefix, keeping the full-bank
timer parked. Adding $5H$ for renewal and $3H+1$ for release
still fits $64(H+1)$. The earlier serial fee for changing the
two flags and copying the weight remains.

**Execution on words (PARTIAL, Lean UNVERIFIED).** The
[session](URMRawRequest.lean) takes only the six strings and
the tagged request. Numerical counters do not drive it.
[Measure and recover](URMRawSetup.lean) as before, returning
the disabled cell and no index word on rejection. A successful
[block read](URMRawParse.lean) yields two flags and two raw
triples. Each triple holds a cell, edge selectors and register
selectors. A [latch](URMRawLatch.lean) retains the first hit
during a full file sweep. [Resolve](URMRawSelect.lean) that row
once. On a socket hit replace the live bit and score, keeping
the seed histogram. A fresh [register sweep](URMRawLookup.lean)
can replace the entire cell. The bypass uses the required bit
and the saved seed data. This works for multi-hot words and
for padding since [re-encoding](URMRawRecord.lean) preserves
every pattern.

The [physical latch](URMRawStore.lean) holds a bit and a
stack. On the first set bit [turn the ordered word onto the
stack](URMSpindlePickTurn.lean). Drain it in every other case.
The bit records whether any hit occurred, even for width zero.
The [per-row bound](URMSpindlePick.lean) is $22d+9$, allowing
three operations each for the selector pop and lock logic.
The [scan](URMRawScan.lean) empties the selector head while
preserving its capacity. For $j$ rows, [rewind and deliver](URMRawFind.lean)
on the returned heads. The stored word and saved source each
have length at most $jd$. Thus the two turns and last selector
test add at most $10jd+3$, giving $j(32d+9)+3$ in all.
At exit the increase in physical cells is at most $7jd$.

[Remove two marks](URMRawParts.lean) from a socket timer copy
to read the score just after the live bit. The remaining
suffix supplies the histogram. [Run both alternatives](URMRawBypass.lean)
on the three strips, reassemble and switch. Separate copies
of the left seed and edge selectors support the [bypass](URMRawIssue.lean).
The [loop](URMRawStep.lean) and [terminal pin](URMRawPlay.lean)
preserve answer bits, source suffix, program, bank, timers,
reads and writes. [Suffix length](URMRawExtent.lean) is the
excess over $T$, hence zero on an assembled program.

Extract the target from a copy of the first answer. At each
decision [read the marker](URMRawShift.lean), [stage the
masks](URMRawMasks.lean), test the exclusion branch, and
[subtract or accumulate](URMRawIndex.lean). The [unrank](URMRawDown.lean)
and [rank](URMRawUp.lean) loops thread the restored inputs
through the probes. The [comparison](URMRawSession.lean)
identifies the result words with the earlier maps and the
paid counter with the previous ribbon allowance. The
[solver](URMRawSolver.lean) states the optimum, histogram and
restricted inverse laws on valid named inputs with the same
weight and mask hypotheses. It makes no validation claim for
arbitrary word shapes.

[Sum](URMRawSum.lean) the field charges at the actual block
states. There are $7j+3jm+j(j-1)$ program and file fields
before the last pin after $j$ blocks. Including the last pin
gives at most $17A'+2(7r+3+O)$, within $U$. This excludes the
extra score splits. For a second sum replace the file field
charges by [five physical passes](URMRawPickCosts.lean) in
each block and two in the last pin. The two stops per program
field give $14r+6$ and the fixed tests add $3(5r+2)$.
The [combined charge](URMRawBill.lean) for program reads and
selections is at most $32A'+9O+29r+12\le U$, with no repeated
field charges. Write $F(d)=18d+3$ and set

$$
\begin{aligned}
L(d)&=F(d)+4+(17d+2)+3(3d+1)+6,\\
J&=5L(n+3)+5F(c)+6(12c+4)+8(3c+1)+20.
\end{aligned}
$$

In the written account $L$ covers a clock copy, two removals,
a score field, three drains and flag handling. Allow five such
operations, five copies, six assembly passes, eight releases
and fixed control per block or terminal pin. This includes
slack for target and selector copies and the initial zero
rank. The [extra allowance](URMRawCharge.lean) is
$(r+1)J+3A'+2O+(32A'+9O+3(5r+2))\le9U$, since
$J\le512(c+1)$ and $O\le A'$. This retains the earlier
disposal and latch tests and conservatively allows for
all selection passes again. Acceptance
uses this allowance $m+1$ times, rejection zero. A further
factor of 21 gives [degree $2(k+280)+20$](URMRawUniform.lean)
for both directions with the earlier terms retained.
The full interpretation of these allowances as physical
operations remains written only. The six delivery traces
and local head traces still need to be composed with the
rest of the solver.

### File access, selector control and score ports (PARTIAL, Lean UNVERIFIED)

The [initial state](URMStorageDeck.lean) copies the socket and cell
clocks and opens a bank file and an empty register file. Each
file has the six field heads and a stack for the selected row.
[Fixed control](URMStorageControl.lean) adds the selector and
destination heads and two Boolean flags. On selector $b$ it
retains the row exactly when $b$ is true and the old lock is
clear, then sets the lock to its disjunction with $b$.
The [field path](URMStorageControlRead.lean), [row loop](URMStorageControlRows.lean)
and [two final transfers](URMStorageControlTurn.lean) include
the tests that change phases. No numeric bound is given to the
controller. With $j$ selectors left, use [levels](URMStorageControlOrder.lean)
$3j+3$ for the next test, $3j+5$ for a field in progress and
$3j+4$ for retaining or discarding its bits. Popping a selector
decreases $j$ before the field starts. Rewind, output and halt
use $2,1,0$. At the same level the remaining field steps or the
length of the stack being emptied [decreases](URMStorageControlDecrease.lean).
The [terminating loop](URMStorageControlRun.lean) gives the
[earlier capture](URMStorageControlPick.lean) including the
two timer roles, free cells, hit status and cumulative work.

Let $d=n+3$. The [parser](URMStorageParser.lean) returns the
instruction, next cursor and charge. Each [block](URMStorageIssue.lean)
runs a bank and register pass for each pin, then a third bank
pass for the bypass. Two [reversals](URMStoragePush.lean)
through the empty register hit stack prepend one cell, preserving
every earlier register. Each such write costs $10c+2$ and adds
at most $2c$ cells. The [driver](URMStorageDrive.lean) consumes
one future mark and adds one past mark per block. The terminal
pin scans each file once and writes to the answer head.

For a bank string $b$ put $P_0=|b|+d+c$. At [boundary $j$](URMStoragePrefix.lean)
the fourteen file heads have at most
$P_0+7(3jH+j(j-1)c)+2jc$ cells. This sums $3H+2ic$ positions
for each block $0\le i<j$ and includes vacated cells. The
[exit bound](URMStoragePrice.lean) adds the answer head and
allows $P_0+7((3r+1)H+r^2c)+2W'$ cells. The bounds exclude
other tapes, transient heads and the peak within a block.

[Rewind](URMStorageReturn.lean) moves only the saved part of
the program. The suffix in the statement is observed before
rewind and vanishes at the assembled length. The [result](URMStoragePlay.lean)
agrees with the previous evaluator for arbitrary program and
bank bits with the specified clocks. The first charge for a
solve satisfies

$$
\begin{aligned}
 &F(d)+F(c)+(32A'+9O+29r+12)+10W'+2(r+1)\\
 &\quad{}+(5r+1)+(5A'+1)+(3rc+1)\le U .
\end{aligned}
$$

The terms cover opening copies, program reads and lookups,
ordered writes, step marks, program rewind and register release.
Use $d\le c$, $O\le A'$ and $W'=(r+1)c$.

The [four-head fork](URMSpindleFork.lean) restores the source
including its free side. It uses a Boolean function of the
last-position flag and bit. Work on $a$ bits is $F(a)$ plus
the function gates, with at most $3a$ extra cells at exit.
A [score split](URMSpindleSplit.lean) copies the socket clock,
clips two marks, pops the live bit and reads the score. Draining
the saved bits and renewed timer leaves the histogram on its
source. The work is at most $F(d)+23\max(d-2,0)+15\le L(d)$,
with at most $7d+1$ additional cells at exit. On a [socket
hit](URMStoragePorts.lean), discard the required bit and prepend
the allowed bit and new score to the histogram. Release the old
flag and score. A miss drains the clock copy. Both cases fit
$E=L(d)+(12c+4)+2(3c+1)$ including that copy.

After the register pass [test the latch](URMStorageRetire.lean).
On a hit, deliver the register word and drain the displaced
cell through its final stop. Either case fits $E'=E+3c+2$
per pin. The bypass tests its socket latch, pops the seed flag
and writes the inverted result. On a hit, pop the required bit
for the inversion and drain the remaining socket. The cost is
seven on a miss and $3d+8$ on a hit.

The [second charge](URMStoragePortBill.lean) counts the left
seed and selector copies, two socket choices, two operand
splits, both [assemblies](URMStorageArithmetic.lean), the
cleanup above and [two switches](URMDecisionSwitch.lean). Each
assembly prepends the score then the flag, costing ten times
their combined length plus four. Switch between the two
assemblies, then between the bypass and this result. The
per-block bound is
$$
F(c)+F(m)+2E'+2L(d)+2(12c+4)+(3d+8)+2(17c+2)\le J.
$$
For the last pin and
[answer extraction](URMSpindleSplitTarget.lean) or
[probe filtering inputs](URMSpindleSplitProbe.lean) use
$E'+L(d)+2F(c)+3c+2\le J$. This gives
[$(r+1)J\le8U$](URMStorageLedgerEnd.lean) per solve.

Each [evaluation](URMStorageLedger.lean) returns both charges
with the answer. The [initial call](URMStorageWalkStage.lean)
keeps a copy for the root output. Each [probe](URMStorageWalkProbe.lean)
returns the renewed tapes and adds the bank load, $5H$ for
renewal and $3H+1$ for release to the first counter. The
[unrank](URMStorageWalkDown.lean) and [rank](URMStorageWalkUp.lean)
loops carry these totals through the actual branch choices.
The [session](URMStorageWalkSession.lean) includes screening
and the marker allowance. Rejection uses screening and the
disabled output alone. For the earlier session price $p$ the
first total is at most $p$ and the second at most $8p$.

The [delivered receipt](URMStorageWalkInput.lean) agrees with
the earlier answer, payment and transfer charges. The
[solver](URMStorageSolver.lean) retains the same input and mask
hypotheses. The [uniform estimate](URMStorageUniform.lean)
keeps the earlier extra routing allowance of at most $9p$ even
where it overlaps, so the sum is at most $18p$ and still fits
the same factor of 21. The earlier terms for arithmetic,
switching, dimensions, delivery and production remain.

### Decision passes and the outer interpreter (PARTIAL, Lean UNVERIFIED)

The [paired reader](URMDecisionTick.lean) uses a left and a
right head and an initially empty scratch head. It tests the
left input, reads both bits and pushes one output on scratch.
Exhaustion of the left input changes the phase. Turn scratch
onto the vacated left head. The [replay](URMDecisionReplay.lean)
has $2a+2$ transitions for $a$ left bits. With $b$ right bits
and $g$ gates per position its [price](URMDecisionPadding.lean) is
$$
(14+g)a+2-2\max(0,a-b).
$$
Allow six for the pops, two for a push, one for dispatch
and five for the return. Each failed right observation saves
two units. A zero enters the same logic at that position.
The [seven decision and switch settings](URMDecisionMode.lean) cover set, clear,
both switch settings, subtraction and both masked additions,
with gate costs $1,2,3,3,6,6,6$.

Let $C_i$ count live and vacated cells and $a_i$ the live
length on head $i$. The [space proof](URMDecisionCapacity.lean)
uses $\max(C_L,a_L+a_S)+C_R+C_S$, adding $a_L$ before the
turn. Popping the left input pays for scratch growth. On
the return the sum $a_L+a_S$ is constant. Left growth can
only reach this sum. Every prefix therefore fits the initial
cells plus $a$. With equal lengths, the [output](URMDecisionPair.lean)
has the specified bits and carry. The right and scratch heads
are empty and the left free side is restored exactly.

For a passing screen start the third counter with one for
the request tag. [Seed](URMDecisionSeed.lean) the marker by
reading the decision marks, renewing each one and pushing
one zero per mark. Finish with a one. This costs $7m+3$.
On ranking first fork the marks with a constant zero output
and add another zero, for $F(m)+2$. The [driver](URMDecisionDrive.lean)
uses a separate head for the ranking request and retains
vacated positions there and on the decision tape.

| Operation in a round | Work |
|---|---:|
| Pop the decision mark | $3$ |
| [Read and rewind the marker](URMDecisionShift.lean), push a zero | $22m+5$ |
| [Stage the masks](URMDecisionMasks.lean) with five forks, set and clear | $121m+19$ |
| Commit the two masks with switches | $34m+4$ |
| [Unrank only](URMDecisionIndex.lean), copy, subtract and switch | $55(m+1)+7$ |
| Rank only, pop a bit and add the gated count | $20(m+1)+5$ |

A shorter marker would save nine per missing bit. Here the
initial length $m+1$ only grows. The probe uses separate
copies of force and cleared permit. It contributes to the
two previous counters. Subtraction starts with a carry of
one and the complemented count. The final carry selects both
the next index and the masks. On ranking the popped request
bit drives both addition and commitment.

The complete round adds $232m+93$ on unranking or $197m+56$
on ranking. At exhaustion, pay the failed decision test,
drain the marker of length $2m+1$, drain permit and release
either the unused index or force. These endings cost $12m+10$
and $12m+7$. Across $m$ rounds the third counter is exactly
[$232m^2+112m+14$](URMDecisionDown.lean) or
[$197m^2+93m+16$](URMDecisionUp.lean). It is zero on rejection.
The [bound](URMDecisionCost.lean) uses $c=m^2+2m+n+3$,
$U\ge64m^2+112m+16$ and $m^2\ge m$. Each probe allowance
is at least $192m$, so either sum fits $p$.

The [machine](URMDecisionMachine.lean) starts with the named
input, dimensions, unary precision, size selector and request.
Production returns the program and input fields for delivery.
The next transition runs the six transfers. Screening either
halts or performs the first evaluation and opens the walk.
Each [walk step](URMDecisionTrace.lean) executes one round or
closes the walk. The [phase order](URMDecisionOrder.lean)
with the unread mark count as tie breaker gives a
[terminating interpreter](URMDecisionInterpret.lean).
No list of intermediate tapes or step bound is supplied.

The [trace](URMDecisionTransport.lean) sums delivery and
the three returned counters. The charged differences at walk
steps are nonnegative. The producer's work remains in the
earlier account, contributing zero to this trace sum. The
trace takes three transitions on rejection or $m+4$ on
acceptance. Allow one unit per transition, at most the third
counter plus three. The [combined bound](URMDecisionUniform.lean)
before delivery and the other separate terms is $19p$ for
the counters and extra routing, then at most $20p+3$ including
these transitions. The existing amplification by 21 with five
additive units suffices.

The [solver](URMDecisionSolver.lean) now gives an interpreter
return, trace and common exponent alongside the optimum,
histogram and restricted inverse laws. The named decomposition,
weight and mask hypotheses are unchanged. These transitions
invoke entire subroutines. A complete trace of individual bit
operations for the whole solver remains open.

### The six-head product (PARTIAL, Lean UNVERIFIED)

The [controller](URMMillControl.lean) begins with a $u$-bit base $X$
and a $v$-bit multiplier $Y$, both low bit first. Four heads have
empty live sides. All six free sides may contain stale bits.
[Reverse the multiplier](URMMillSegment.lean) onto a digit head.
[Seed the accumulator](URMMillReturn.lean) by moving each base bit
to the saved head and pushing a zero on the output scratch head.
Turn both back together, restoring the base and giving $Z=0$.

For each high-first digit $b$, sweep the base and accumulator
low bit first. Keep two carries $h,l$, initially zero. A column
reads $x,z$ and evaluates

$$
(a,h')=\operatorname{adder}(z,z,h),\qquad
(t,l')=\operatorname{adder}(a,b\land x,l).
$$

Push $x,t$ to scratch. The [row induction](URMMillRow.lean)
matches the two ripple sums with arbitrary initial carries.
Discard final carries and turn both heads back. This gives
$Z'=(2Z+bX)\bmod 2^u$. The [product induction](URMMillProduct.lean)
leaves an arbitrary suffix on the digit tape, so the low bit
can wait there throughout the high part. After the last test
drain the base. Only the accumulator remains live. The result
agrees with the packed histogram product at width $(m+1)^2$.

| Phase | Dispatches | Work before dispatch |
|---|---:|---:|
| Reverse the multiplier | $v+1$ | $5v+1$ |
| Seed and return | $2u+2$ | $17u+2$ |
| Pick a digit, add and return, per digit | $2u+3$ | $31u+5$ |
| Last digit test and base release | $u+2$ | $3u+2$ |

The [command generator](URMMillCode.lean) emits a pop, push,
gate or exit to a dispatch state. [An action](URMMillAtom.lean)
costs three for a successful pop, one for an empty test, two
for a push and one for a gate or dispatch. Exits identify the
next dispatch. Each column uses two pops, two pushes and eleven
gates. Each return position uses two pops and two pushes.
The [trace](URMMillTrace.lean) adds $2uv+3u+4v+5$ dispatches
to $31uv+20u+10v+5$, for
$P(u,v)=33uv+23u+14v+10$. At equal positive widths this fits
the earlier product transfer allowance.

[Enumerate](URMMillCatalog.lean) all three outcomes of a pop.
Both gate operands are already fixed at a command, so the
gate has one successor. Counting repeated exits and branches
gives 6 commands for reversal, 8 for seeding, 22 for return,
4 each for digit selection and cleanup, 1 for halt and 88
for each of eight digit and carry settings. This [list of 749
occurrences](URMMillTable.lean) contains the [current command
at every prefix](URMMillFinite.lean). The interpreter dispatches
directly. It never scans this certificate or reads a width.

For [termination](URMMillOrder.lean), let $i,j$ be the remaining
source and digit lengths. The first rank is $3i+2j+4$ during
reversal, $2j+3$ during seed, addition and return, $2j+2$ at
the digit test, one during cleanup and zero at halt. Break ties
in a forward pass by twice the unread base length plus the saved
length plus one. Use the saved length on return and the remaining
base length during cleanup. For an elementary command use
[the next dispatch](URMMillFuture.lean) to read this rank pair
and append the work to reach it. The pair drops on dispatch.
Inside a group the pair stays fixed and the work drops.
The [elementary interpreter](URMMillInterpreter.lean) agrees
with the [grouped run](URMMillRun.lean) on the final state and
returns the combined price. Both ranks are confined to proofs.

[Reserve](URMMillCapacity.lean) $v$ cells on each multiplier
head and $u$ on each other head, retaining larger existing
capacities. The multiplier live lengths sum to at most $v$.
The base and saved lengths sum to at most $u$, the pending
output length is at most the saved length, and the accumulator
length is at most the live base length until cleanup.
These [invariants](URMMillSpace.lean) keep each push within the
reserve. Occupied cells, including the free sides, [never
decrease](URMMillPeak.lean). Thus the [peak](URMMillBounds.lean)
at every elementary action fits the starting cells plus $3u+v$,
or $4u+2v$ on fresh heads. This is local to one multiplication.

### Both cell outputs (PARTIAL, Lean UNVERIFIED)

The [paired reader](URMMillPasses.lean) also performs plain
addition for $19s+2$ on $s$ bits and addition with two independent
enables for $21k+2$ on $k$ bits. The [score computation](URMMillScores.lean)
uses $s=n+1$. Each operand has four forks. Two additions with
a last-position fork between them supply the biased sum.
Two comparisons retain the carries and drain the differences.
Three switches select the larger score and apply both bypasses.
With $k=(m+1)^2$ these [costs](URMMillCore.lean) are

$$
\begin{aligned}
9F(s)+2(19s+2)+2(23s+3)+3(17s+2)&=297s+43,\\
4F(k)+P(k,k)+(21k+2)+2(17k+2)&=33k^2+164k+28.
\end{aligned}
$$

The second line covers both histogram results. A tie enables
both summands. Two flag pops, two gates and two pushes add
twelve. Thus $C=33k^2+164k+297s+83$ is the cost of both
outputs on the split ports, even when the bypass wins.
The [block observation](URMMillObserve.lean) uses the actual
input pins after the preceding steps. The [sum](URMMillTotal.lean)
over $r$ blocks is $rC$ on any program and bank with these
clocks. The terminal pin uses no core. For any sequence of
$m+1$ banks this gives $(m+1)rC$ on acceptance, and the
empty sequence costs zero on rejection.

### From paired gates to packed fields (PARTIAL, Lean UNVERIFIED)

The [generator](URMShuttleLogic.lean) uses the following numbers
of binary gates per position. Retain the mode separately.

| Operation | Settings | Gates $g$ |
|---|---:|---:|
| Set | 1 | 1 |
| Clear | 1 | 2 |
| Switch | 2 | 3 |
| Subtract | 1 | 6 |
| Masked credit | 2 | 6 |
| Add | 1 | 5 |
| Gate both summands and add | 4 | 7 |

The [interpreter](URMShuttleRun.lean) pops the left bit and
dispatches on the mode, bit and carry. Each root pops the right
bit. Both an exhausted head and a zero bit supply zero. Perform
one gate per action, push the result to scratch and retain the
carry. After the left stop, alternate a scratch pop and a left
push until the failed scratch test. For $a$ left and $b$ right
bits the [path](URMShuttlePath.lean) has $(6+g)a+2$ actions.
Its cost is $(14+g)a+2-2\max(0,a-b)$. The two failed tests
contribute two even if $a=0$.

For each setting the [catalog](URMShuttleCatalog.lean) includes
four roots. Each right pop has three responses, each with
$g$ gates, a push and a destination label. The sum of $28+12g$
over the settings is 1,056. Adding 14 outer controls gives 1,070
entries including duplicates. The [termination measure](URMShuttleOrder.lean)
uses the maximum remaining branch length before a right pop.
It does not guide execution. At [every prefix](URMShuttlePrefix.lean)
the control occurs on the list. The two input capacities stay
fixed and scratch needs at most the larger of its initial
vacant capacity and $a$. This follows from monotone occupancy
and the [final scratch size](URMSieveReuse.lean). The two
whole-cell switches and the mask and index operations also
use this interpreter.

Put $w=m+1$, so $k=w^2$. [Fork the selector](URMSieveTally.lean)
to create a zero accumulator. Its live width delimits every
pass through the packed head. A [selector pop](URMSieveLoop.lean)
giving $b$ starts a paired addition with zero carry, the
accumulator enabled and the right operand enabled by $b$.
One pass leaves the [suffix](URMSieveField.lean) intact.
After $i$ fields the accumulator is the sum of the enabled
fields among the first $i$, modulo $2^w$. The [induction](URMSieveRead.lean)
retains the unused suffix and tracks the vacated cells.

At a stopped pair the next action pops a selector. A failed
pop halts the scan. Order the states by remaining selector
length plus one, zero on halt, breaking ties by the paired
rank. With $j$ selectors the [trace](URMSieveLoopTrace.lean)
takes $j(13w+3)+1$ actions, including short right inputs.
If $jw$ packed bits are available the charge is $j(21w+5)+1$.
The [control list](URMSieveLoopControl.lean) needs at most
$2\cdot1070+1$ entries, allowing both enable values and halt.
Throughout a full scan, [physical space](URMSieveLoopSpace.lean)
fits the initial selector, accumulator and packed capacities
plus the larger of $w$ and the initial scratch capacity.
Fresh heads need at most $w^2+3w$ cells for the scan alone.
With $j=w$ the initial fork and scan cost $21w^2+23w+4$.

The [filter](URMSieveFilter.lean) always reads the live bit,
forks both scores, compares in both directions, drains the
differences and combines the carries and live bit with two
ANDs. The output fork masks the tally with $w$ ANDs and drains
the original. Missing and suboptimal cells undergo the same work.

$$
\begin{aligned}
Q_{\rm filter}
 &= 3+2F(s)+2(23s+3)+2+(21w^2+23w+4)+(22w+4)\\
 &= 82s+21w^2+45w+25 \le 2(70s+14w^2+48w+24).
\end{aligned}
$$

### The arithmetic charge of the actual walk (PARTIAL, Lean UNVERIFIED)

A [block step](URMSieveDeck.lean) produces the file update,
port charges and core cost together. Induction on the remaining
marks identifies both projections of a [single traversal](URMSievePlay.lean)
with the old evaluation and its core sum. The [probe](URMSieveProbe.lean)
runs this traversal on the conditioned bank and uses the filter
to return the exclusion count. The earlier probe specifies
the same reply and file and port charges.

The [outer step](URMSieveTick.lean) adds the opening or exclusion
cost to the old step price and preserves the next state. Its
[event list](URMSieveEvents.lean) is a proof device. The
[interpreter](URMSieveRun.lean) takes neither a bank sequence
nor an event list as input. A [rejection](URMSieveScreen.lean)
has no arithmetic events. On acceptance the initial solve pays
$rC$. Each [successful mark test](URMSieveWalk.lean) pays
$rC+Q_{\rm filter}$ and the failed test adds nothing. The
[named sequence](URMSieveSession.lean) therefore gives
$(m+1)rC+mQ_{\rm filter}$, with just the opening when $m=0$.

The [solver](URMDecisionSolver.lean) includes this fourth
contribution with delivery and the previous three counters.
Since $C\le2(60k^2+155k+260s+83)$, the filter inequality above
gives [at most twice the earlier serial invoice](URMSieveInvoice.lean)
for the whole arithmetic contribution. The [uniform bound](URMDecisionUniform.lean)
retains the previous sum $R$ of recovery, preparation and invoice
terms in full. Before delivery, including one unit per outer
transition, the estimate is $20p+3+3R\le21(p+R)+5$.

### Copying and releasing words (PARTIAL, Lean UNVERIFIED)

A [fork](URMForkStep.lean) has 18 control points with six
settings. It can copy, fill with either Boolean, mark only the
last position for the [bias](URMMillScores.lean), or mask with
either Boolean. Each source pop feeds a mirror push, a test for
the last position and an image push, with an extra AND only for
a mask. Two turns restore the original and deliver the image.
For length $a$, put $h=1$ for a mask and zero otherwise.
The [run](URMForkStepRun.lean) takes $(8+h)a+3$ actions and
$(18+h)a+3$ work. The [peak](URMForkStepSpace.lean) is the
initial physical source size plus $\sum_{u\in(g,l,r)}\max(u,a)$
for the three initial vacant capacities, counting multiplicity.
This pays for the ANDs in the [output mask](URMSieveFilter.lean)
once. The subsequent drain gives $22a+4$ in all.

For a single [turn](URMForkStepTurn.lean) use four locations
and two heads, paying $5a+1$ for $2a+1$ actions. One role bit
allows [two turns](URMForkStepTurnRun.lean) to prepend in order,
including the empty case. With initial capacities $S,U,D$ for
source, empty scratch and destination and $v$ live destination
bits, the [peak](URMForkStepTurnSpace.lean) is
$S+\max(U,a)+\max(D,v+a)$. This counts the vacated source even
after the role change. [Register insertion](URMSieveDeck.lean)
uses the same transfer as [port assembly](URMStoragePorts.lean).

[Comparison](URMDrainStepRun.lean) keeps the final carry and
drains the difference in place. For $a$ left and $b$ right bits
it takes $13a+3$ actions costing $23a+3-2\max(0,a-b)$. Any right
suffix remains. The [space bound](URMDrainStepSpace.lean) uses
the two input capacities and the larger of $a$ and the initial
scratch capacity. The [control list](URMDrainStepControl.lean)
has 1,074 occurrences, including the two initial cleanup phases
and two halt cases. [Walk termination](URMDrainStepClose.lean)
pops the marker, permission and unused bits in sequence. For $H$
live bits in all, $H+3$ actions cost $3H+3$, before the separate
outer test.

### File capacity through the named walks (PARTIAL, Lean UNVERIFIED)

For file length $L$ and width $e$, the [six reader heads](URMRoomField.lean)
obey the following invariant. Each file head holds at most $L$
cells. Together they have at most $L$ live bits. Each of the
other four heads holds at most $e$ cells. The live clocks
together have length at most $e$, as do the remaining clock,
held bits and ordered bits together. When keeping a field,
[include the hit stack](URMRoomRow.lean) in the latter sum.
It was empty until the first hit. A renewed timer then becomes
the next clock. These inequalities let each push reuse a cell
or grow within its cap. During [selection](URMRoomPick.lean)
the space including $J$ selector cells and a fresh output is
at most $J+2L+6e$. At rest the pack costs at most $2L+5e$.
All these capacities count stale bits.

Set $d=2+(n+1)$, $A=md$ and let $c$ be the cell width.
[Selections](URMRoomFiles.lean) preserve the bank and register
caps. [Writing](URMRoomWrite.lean) raises the register limit by
$c$. Thus after $j$ blocks the [fourteen file heads](URMRoomDeck.lean)
use at most $F_j=2(A+jc)+5(d+c)$ cells, irrespective of the
number of scans. After release the files and answer use at most
$F_r+c$. At each [block boundary](URMRoomSolve.lean) add the
$T$ live program bits, $c+m+j+d$ live parser and socket bits,
and all $r$ mark cells, including spent marks. This gives
$F_r+T+c+m+2r+d$, within the [earlier reserve](URMRoomReserve.lean).
Occupancy does not increase the time charge. The [predicate](URMRoomWalk.lean)
follows the actual transitions of the [named session](URMRoomSession.lean)
from input production. Rejection makes no calls. Acceptance
covers the initial solve and every exclusion probe, in both
directions. This leaves global peak storage open.

### Selector actions and simultaneous storage allowances (PARTIAL, Lean UNVERIFIED)

The [elementary controller](URMRelay.lean) separates the first-hit
latch into NOT, AND and OR. It runs the six-head reader inside a
selection. Each successful transfer to the hit stack, source or
output takes a pop and a push. The [path expansion](URMRelayExpand.lean)
preserves the meter. The [terminating run](URMRelayRun.lean)
counts transitions separately. Each costs at least one unit, so
the [selector](URMRelaySelect.lean) needs at most $s(32e+9)+3$
actions for $s$ choices and row width $e$ on a linked file.
Allocated capacity is monotone along this run. Thus the old
$J+2L+6e$ bound for $J$ selector cells and file length $L$ covers
[every elementary pause](URMRelaySpace.lean), including stale cells.

Each [pin](URMRelayPin.lean) scans the bank and the registers,
passing on the updated files. Two pins and a bypass make up the
[five block scans](URMRelayBlock.lean). After $j$ existing registers,
another $r$ blocks and a terminal pin give $3r+1$ bank scans and
$v=2\sum_{i<r}(j+i)+j+r=(2r+1)j+r^2$ register visits. For $m$
edges, $A=md$ bank bits and register width $c$, the [sum](URMRelaySolve.lean)
of elementary selector actions is at most
$$
32((3r+1)A+vc)+9((3r+1)m+v)+15r+6 .
$$
The file work in the same solve pays for the actions. Starting
empty, the bound itself fits the reserve. The sum over any list
of banks of the screened call count fits the named session price.

For a complete solve from empty files, let $j$ now denote its
completed blocks. Put $P_j=c+m+j$ for the length of a pin,
$U=m+2A+6d$ and $V_j=j+2jc+6c$. A [field reader](URMSpanReader.lean)
of width $a$ fits $T+5a$ cells, including the whole program cursor.
Choose a pause independently for each of the seven instruction
fields and each of the [five selectors](URMSpanPicks.lean).
Include the boundary even when this repeats a head. The increment
over the boundary is at most $7T+5(2+2P_j)+3U+2V_j$. At the
terminal it is at most $3T+5P_r+U+V_r$. Both [joint bounds](URMSpanInterior.lean)
fit the former reserve using
$$
H=F_r+T+c+m+2r+d+7T+5(2+2P_r)+3U+2V_r .
$$
The [retention argument](URMSpanRetain.lean) sums one such footprint
per block and terminal and adds the released files and answer.
Each solve fits $(r+2)H$. Take $H=0$ on rejection. On acceptance
$r+2\le H$ and $(m+1)H$ fits the session price. Their product
therefore fits the [square of the price](URMRoomReserve.lean).
The [solver](URMDecisionSolver.lean) supplies a bound for each
call and the allowance for all calls together. These observations
do not trace every buffer across an entire physical execution.

### A generated test for child pairs (PARTIAL, Lean UNVERIFIED)

A [six-head reader](URMNeedle.lean) with eleven control points
can implement each field step with individual pops and pushes.
A real source bit takes five actions in gathering and two in
delivery. An absent bit skips the save, supplying zero. The
[result and work](URMNeedleRun.lean) agree with the earlier
synchronous reader, including the vacated cells. Each [prefix](URMNeedleSpace.lean)
fits the initial space plus $4b$ cells for a field of width $b$.
The same reader handles [block and terminal fields](URMStorageParser.lean)
and [score extraction](URMSpindleSplitRead.lean).
Two fields per child [supply activity and coverage](URMEmitPorts.lean).
A single renewed unary clock drives all four reads. Each child
costs at most $2(17b+2)+10b+1=44b+5$ including restoration.
With earlier heads parked, the [individual action bounds](URMEmitMotion.lean)
for the two fields and return add respectively $5b,9b,11b$
cells to that child's initial capacity.

For each of the $b$ marks the [writer](URMEmitProgram.lean)
pushes in reverse the five prefix instructions `00`, `01`, `10`,
`110`, `111`. The [machine](URMEmitMachine.lean) tests unequal
activity by XOR and simultaneous coverage by AND, disjoins
the failures, complements and folds by AND starting at true.
Writing takes $13b+1$ actions costing $27b+1$. [Execution](URMEmitReplay.lean)
takes $21b+1$ actions costing $53b+1$. It uses $5b$ gates and
at most $17b$ cells, including the spent program. Counting
[parked heads](URMEmitParked.lean) as well gives at most both
payload widths plus $33b$ during writing and execution.

One [compatibility result](URMEmitAdmission.lean) serves all
proposals of the pair. The component costs at most $168b+12$,
within 34 times the pair's gate tally since that tally is at
least $5b+1$. The [loaded pair](URMEmitChild.lean) keeps both
traffic charges. The [join writer](URMEmitSpool.lean) can use
this tape in the nested scan with unchanged output.

The [two scans](URMEmitStore.lean) count every pair occurrence,
including rejects. The [tree induction](URMEmitTree.lean) adds
both child sums and the local contribution. If the decoded tree
has $D$ nodes and the state bound is $S_b=(4b+2)^{15b+2}$, this
costs at most $D S_b^2(168b+12)$ overall. The sum also fits 34
times the gate tally of the original producer. On named inputs
that tally is included in the framed charge and hence in the
earlier preparation. The [solver estimate](URMDecisionJoin.lean)
adds the full sum, retaining even the original compatibility
gates. A factor of 35 suffices for that component alone.

### Loading the inputs at marked rows (PARTIAL, Lean UNVERIFIED)

Assume two positioned table heads and the unary parameter $t$
including its stop. A [fork](URMFeedPair.lean) restores this
$b=t+1$ bit word and makes $b$ marks in $18b+3$ units.
The [tag reader](URMFeedTag.lean) treats the marker as an extra
one in the first tag. For $n$ private names and $m$ occurrences
it consumes $h=n+m+3$ bits, paying six per bit to pop, save and
test. The [mask pass](URMFeedRow.lean) stages the two fields and
rewinds the payload. Returning the header takes another $5h+1$.
At any read the vacated cells are the reverse of the consumed
prefix followed by the original stale cells. Thus the [returns](URMFeedRestore.lean)
restore both sides of each head, including arbitrary suffixes.
With parameters $(k,j)$ on the other row the pair costs at most
$$
186b+17+11(n+m+k+j+6)\le318b+83
$$
including compatibility. Each parameter is at most $3b$ on a
valid row. Since $b\ge1$, the last bound fits $5(80b+2)$.
The [sum](URMFeedTree.lean) fits $D S_b^2(318b+83)$ and five
times the earlier compatibility sum.

To deliver the complete payload, [fork the tagged parameter](URMRosterDimensions.lean)
once per group and apply the [capacity construction](URMFrameCapacity.lean)
to the copy. Repeated unary halving of $7b+1$ gives the second
clock of length $w=\lfloor\log_2(7b+1)\rfloor+1$. Generating the
two clocks costs at most $18b+3+33b+7+(7b+1)(5(7b+1)+16)+4$.
For valid rows $w$ is the field width. Read the tags as above,
park the leading zero of the reversed header and use the next
run of ones as the occurrence count. A [copy and turn](URMFeedStride.lean)
writes $w$ marks for $23w+4$ units. Each bag position calls it
once and adds two literal marks. Each occurrence calls it three
times and adds one literal mark. The [timer](URMFeedClock.lean)
has length $W=b(2+w)+m(1+3w)$. It costs
$b(23w+21)+m(69w+27)+14\le64(W+1)$ with the three inputs restored.

The [payload reader](URMFeedCollect.lean) uses the header stack
as its save head. A single return puts the entire row back in
place. For one [full load](URMFeedLoad.lean) the bound is
$$
6h+64(W+1)+(17W+2)+5(W+h)+1
\le 86W+11(3b+m+3)+67 .
$$
The [filters](URMRosterLoaded.lean) receive one such word at
insertion and two at a join after the compatibility inspection.
This version uses fixed ports. The filter below recovers the
occurrence counts and builds the serial test inputs from the
delivered words.

### Scheduling the row calls (PARTIAL, Lean UNVERIFIED)

The [unary pass](URMFeedPass.lean) takes a packed table and a
unary slot tape. The [frame reader](URMFrameReturn.lean) reverses
the table and rebuilds it. On the return pass an independent copy
of each key receives a new marker. A [join](URMFeedNest.lean)
holds the deposited left key over an entire right round trip.
The outer accumulator threads the resulting right tape and its
slots into the next scan. Every pair receives two fresh markers,
even when the left key is unchanged. Empty tables issue no pair
calls. The [reader](URMRosterSupply.lean) supplies the words and
compatibility bit. Its [callback order](URMRosterSchedule.lean)
is the nested right fold over the two original tables, with
both packed tables and their suffixes restored.

Write $C(X)$ for the two frame passes on $X$. The [charges](URMRosterPassCost.lean)
for supplying the marked keys are $C(X)+2|X|$ at insertion and
$C(X)+|X|(C(Y)+4|Y|)$ at a join. The frame terms are already in
the earlier account. The new group allowances absorb the marker
writes. The [tree sum](URMRosterRoute.lean) also includes the
observed setup and load charges and the per-proposal allowances.
The bound uses the earlier costs for the two table passes.
Their grouped handoffs and the client calls still require a
uniform controller.

### Serial tests of aligned ranks (PARTIAL, Lean UNVERIFIED)

For each position, even when disabled, evaluate its predicate
and [write](URMRosterMask.lean) its enable and verdict on a stack.
The [interpreter](URMRosterStep.lean) pops two bits, complements
the first, disjoins the second and conjoins with the accumulated
result. Reversing the order gives the original right fold. The
writer never leaves a partial instruction. A missing second bit
rejects. The six control points and the number of live bits give
a decreasing rank. A complete pair costs four units to write and
nine to execute. Each fold adds two end tests.

At each of $h$ targets of width $d$, compare every source to the
target by subtraction without carry. Copy the inputs, drain the
difference and mask the carry by the source enable. Each such
[pulse](URMRosterPulse.lean) costs $59d+10$. Write and read it
for five units, then add a fresh zero with the pulse as carry for
$37(d+1)+5$, even when the pulse is zero. The result counts
strictly smaller enabled positions with multiplicity modulo
$2^{d+1}$. There is no overflow for $h<2^d$. The [target pass](URMRosterTarget.lean)
appends a high zero for $28d+7$, seeds a zero counter for
$18(d+1)+3$ and compares all bits for $8(d+1)+3$. With the
outer fold the [density charge](URMRosterDensity.lean) is
$$
R(h,d)=h\bigl(h(96d+57)+54d+54\bigr)+2 .
$$

The [restriction test](URMRosterSide.lean) uses all ordered pairs
of $\ell$ positions. Copy both old words of width $w$ and both
proposals of width $d$. Prepend a low zero to each proposal for
the non-strict comparison. The old comparison uses the tested
child's own enable bits. Two XOR gates check agreement. Each pair
costs $59(w+d)+49$. The two nested folds use the left child's
activity mask, also on the right restriction. The total is
$$
S(\ell,w,d)=\ell\bigl(\ell(59(w+d)+62)+15\bigr)+2 .
$$

Each [insertion test](URMRosterAdmission.lean) costs $R+S+1$.
Each join costs $R+S_L+S_R+8$, including a push and pop of the
cached bit and three conjunctions. Both fit 32 times the respective
circuit price. The [counted filters](URMRosterPump.lean) keep the
old charges and add their work for every proposal. The [raw
writer](URMRosterSpool.lean) receives the same admitted tape.
Traffic and control counts agree with the earlier ones.

### Building the test inputs (PARTIAL, Lean UNVERIFIED)

Add $1^t0$ before the old named input $x$. The [splitter](URMSlotMachine.lean)
seeds a stop and reads until the first zero. Each bit gives
one mark on each of two tapes. Each one also extends the new
parameter head. The result has [cost](URMSlotPrefix.lean) $10b$
in $5b$ actions and uses $3b$ new cells for $b=t+1$. The input
head retains the consumed prefix in reverse on its vacated side.
The [earlier decoder](URMSlotNamed.lean) gets the remaining input.
A [postorder traversal](URMSlotSweep.lean) passes both tapes
from left to right to parent. It supplies the same slot tapes
to all table scans and retains the tag for dimension generation.

For a valid child, $w=\lfloor\log_2(7b+1)\rfloor+1$ independently
of the private count. [Measure](URMAlignMeter.lean) the delivered
word by making a preserving copy, saving the first $b$ bits in
reverse and discarding another $b(1+w)$ bits. We need only the
length of the remainder. It contains $m$ strides of $1+3w$ bits.
The [countdown](URMAlignCount.lean) includes an allowance for
writing a mark at every step. The full charge is
$$
18W+3+(6b+1)+(4b(1+w)+1)+(6m(1+3w)+1).
$$
Measure both words at a join. Put $q=m+1$ at insertion or $m+j$
at a join with $j$ occurrences on the right. Push $q$ ones
and restore the reversed left mask in front of them. For
$3q+5b+2$ units the [generator](URMAlignStart.lean) gets all
$h=b+q$ enables for counting pins and initializing the bank.

For each proposal, [fan out and turn](URMOfferWord.lean) every
word of width $d$ three ways for $25d+4$ units. Include a word
test and four phase exits. The [packet reader](URMOfferPacket.lean)
costs $h(25d+5)+4$ even when parts of the output go unused.
The [density input](URMOfferPorts.lean) receives every word.
Each side gets the bag and its occurrences. The extra insertion
pin follows the bag and goes only to density.

For each child make another preserving copy. [Read](URMAlignChild.lean)
the activity three ways and skip $G=b+2mw+m$ bits for coverage,
endpoints and signs. Read $\ell=b+m$ old rank words, including
disabled ones. Restore each activity copy onto a block of ones.
With extensions $(q,m,j)$ on the left, taking $j=0$ for insertion,
the [charge](URMAlignPrice.lean) is
$$
\begin{aligned}
 &18W+3+(10b+1)+(4G+1)+\ell(25w+5)+1\\
 &\qquad{}+3(q+m+j)+15b+6 \le 16C+3(q+j)+12,
\end{aligned}
$$
where $C$ is the old side price. On the right substitute that
row's dimensions and use extensions $(0,j,0)$. Copy the left
restriction mask for $18\ell+3$. [Pair the words and enables](URMAlignMerge.lean)
for $4h+1$ at density and $8\ell+2$ per side at its own length.
For the right restriction take the fold mask from the left
and the old comparison mask from the right.

The [gate comparison](URMAlignGate.lean) applies to arbitrary
payload buses of the prescribed widths. The [packet loop](URMOfferFilter.lean)
[forks](URMOfferCommit.lean) the fetched bits before testing.
The fork costs $18hd+3$. Test one copy, then either turn the
second through an empty head onto the stack and push a fresh
marker for $10hd+4$, or drain the second copy for $3hd+1$.
Reserve $28hd+7$ per packet. This fits fourteen times the
density price plus seven. On good rows the [two filters](URMAlignFilter.lean)
preserve the old admitted tapes, traffic and control counts.
The [sweep](URMAlignRun.lean) supplies the admitted tapes in
nested right-fold order to an arbitrary consumer. Its tally is
the prefix cost plus the sum of frame, inspection, dimension,
marker, payload and full filter charges on the decoded tree.
Consumer work is separate. The [raw writer](URMAlignSpool.lean)
has a local output equality with the old writer when given
the typed trial context.

### Charging the sweep and retaining the tables (PARTIAL, Lean UNVERIFIED)

For $\ell=b+m$ the old side price $C$ is at least
$\ell(\ell(6w+13)+3)$. A full load fits $64C+100$, and [dimensions
and markers](URMRosterDimensions.lean) fit $43(C+1)$. Each group
budgets at least one proposal and the price includes one final
gate at insertion or three at a join. Thus [loads and serial
tests](URMRosterLoadFee.lean) fit 132 times the group price.
Add 43 for dimensions and markers, 16 for [measurement and
seeding](URMAlignSetup.lean), 32 for routing including the
packet fork and write or discard allowance, and one for the
original bank and gate tally. The [total factor](URMAlignCost.lean)
is 224. The [tree sum](URMRosterTree.lean) includes rejected
proposals and occupied insertion slots. The [frame account](URMSlotBudget.lean)
covers the round trips and split. Even reserving the prefix
separately beside inspection and groups, the [named allowance](URMDecisionAdmission.lean)
fits $1+5\cdot34+224=395$ times the earlier account. Including
the original work and compatibility gives $1+34+395=430\le21^2$.
Two amplifications add ten to the work degree.

The [load bound](URMPeakClock.lean) includes both tag scans,
clock writing and the field pass with return. Add $2H+b+3w+5W$
to the incoming source and dimension cells for $H=n+m+3$,
including stale cells. For $K=11b+2+10bw$ and $S_b=(4b+2)^{15b+2}$,
write
$$
F=2+S_b(K+1)+2b+K^2+14K,\qquad U=7(K+1)+2b+4w .
$$
Here $F$ includes the [live frame tapes](URMPeakTrip.lean)
without suffixes and the [copy interface](URMPeakFrame.lean).
The [reader](URMPeakServe.lean) keeps a spare delivered word
within $U$. For suffixes $X,Y$ and parameter head $a$ the
[unary and nested allowances](URMPeakNest.lean) are
$$
\operatorname{cells}(a)+|X|+F+U,\qquad
\operatorname{cells}(a)+|X|+|Y|+2(F+U)+1 .
$$
Keep all supplied tables for the $D$ nodes and allow an extra
copy of the active tables. For initial stale cells $f$ and at
most $r$ bits per suffix, the [observed cuts](URMPeakNamed.lean)
over the split and the tree fit
$$
|x|+|f|+D(1+S_b(K+1)+r)+4b+2(r+F+U)+1 .
$$
The [growth bound](URMPeakGrowth.lean) separates $|f|+(D+2)r$.
The [solver](URMDecisionSolver.lean) uses the maximum of the
work and storage degrees for the [same supplied tables](URMDecisionSweep.lean).

The same bound now includes two more observations. First, at
[dimension setup](URMInsideSetup.lean) keep each marked source
and allow $3b$ for a fork of the width head and $15b+3$ for
the initial slots, seed and fuel. On an active halving pass
of length $n$ the new quotient has $\lfloor n/2\rfloor+1$
cells and there is one more depth mark. [Keeping all spent
cells](URMInsideDims.lean) costs at most $3n$, since
$2+4\lfloor n/2\rfloor\le3n$ for $n\ge1$. With the initial
$7b+1$ this gives $39b+6$ in addition to the sources.

Second, [during inspection](URMInsidePair.lean) retain $3b$
for the fork, $H+8b$ on each [route](URMInsideRoute.lean)
and $17b$ for the compatibility writer. To see the slack,
a single delivery uses at most $3H+7W+2b+4w$. For good rows,
$H\le6b+3$ and $W\le b(2+w)+3b(1+3w)$. The sum of the two
maxima is $K+1$. Thus the delivery, another $H$ cells and
$18b$ fit $U$. The two sides cover both routes, the fork
and the writer. Use $2U+1$ with the verdict. The estimate
takes the maximum of the setup and subsequent observations.

### Generating the tables and the signed description (PARTIAL, Lean UNVERIFIED)

The [direct input](URMDirectInput.lean) combines the old named
bits with the unary prefix. The split supplies the actual decoder
suffix and both slot tapes. At each node of the decoded outline,
[generate](URMDirectTree.lean) the children first. Each child
returns a table made from the raw pile of its own writer.
Reading its [deposited keys](URMDirectKey.lean) recovers the
trial context. The equality to a good row lives in a proof field.
The [return pass](URMDirectBack.lean) calls the writer in reverse
scan order. It uses the other copy for table restoration.

For insertion and join, [fork the child word](URMReloadPorts.lean)
for measurement and every proposal. Carry the preserved head and
both vacant reversal heads, including their stale bits, through
[all exits](URMReloadPacket.lean). Each reversal head has at
most $W$ stale cells. Including the new copy adds at most $3W$
cells to the source at each elementary fork pause. The work
$18W+3$ is already in the [filter charge](URMReloadGroup.lean).
Pop the actual admitted stack into the [trial writer](URMDirectPop.lean).
An occupied insertion slot still pays for the filter. A left
row still [opens and closes a list](URMDirectPair.lean) if
there are no right rows.

For edge decisions, read the two original activity and coverage
bits using [unary tags](URMWireTap.lean). Read the two rank
words from separate copies and [compare](URMWireRank.lean)
them. This handles coincident endpoints. Take requires both
slots free and equal ranks when both are active. Update
coverage with the union of the selectors. Skip receives the
payload returned by take and its own tag copy. Forget checks
that an active slot was covered, then clears both masks there.
[Return](URMWireSpool.lean) the verdicts and masks to the
typed continuations with the same signed seeds and order.
A [single edge pass](URMWireCost.lean) costs at most $108W+51$.
Both passes with the tag fork fit $234W+105$. Forget fits
$80W+27$.

In the direct loop, [reload](URMDirectTags.lean) the recovered
field at each child row. This fork precedes the take and skip
fork. The loop carries the restored field and both reversal
heads including stale bits. For $T$ tag bits the outer fork
uses at most $4T$ cells at any pause and costs $18T+3$ per
call. Since $T\le b$ for forget and $T\le2b\le W$ for an edge,
the [charges including reload](URMWireTree.lean) are bounded by
$89W+30$ and $252W+108$, respectively. Each still fits twice
the frame payment.

[Settle the bank](URMDirectClose.lean) once. This extends
the description archive and supplies the raw pile. Renew the
first slot tape through each pop and each insertion probe.
For a join, [move the finished left table](URMDirectPark.lean)
onto a shared stack in reverse row order with a stop below it.
Visit the right subtree and use the recovered tape above the
first stop to restore left order. The rest is the original
suffix. For $d$ the largest number of right descents through
joins on any path, [waiting bits](URMDirectTrail.lean) at calls
and returns add at most $d(1+S_b(K+1))$ to that suffix.

For a [direct storage observation](URMDirectObserve.lean),
add the returned waiting maximum to the selected active reader
costs on the exact tables specified by the decoded tree. Include
the [two frame passes](URMDirectSpace.lean) up to the deposited
key for any edge or forget child. Also sample [both transfers](URMDirectMoves.lean)
at joins. With old suffix $s$, left table $L$ and right table
$R$, the moving heads use at most
$|s|+b+\mathrm{frameLimit}(b,|L|)+|R|$. This includes the
unused slot tape and keeps $R$ during recovery. Retain the
input and parameter heads. Taking the maximum across these
cases and prefix setup gives $|x|+|f|+d(1+S_b(K+1))+4b+2(F+U)+1$.
There is no external table argument. Since $d\le D$, the
solver can use the previous degree. The observation ends at
key delivery for the new guards and excludes their scratch.

Charge each move five units for the stop and for each key of
length $k$ its frame payment plus $12(k+1)$. The surcharge per
key fits its frame payment. Thus both moves fit ten plus twice
the original left round trip. In the [tree induction](URMDirectDelay.lean)
each leaf reserves ten units from raw work. A join spends one
child reserve and returns the other. The moves fit twice the
frame account even for empty tables.

The [archive](URMDirectArchive.lean) agrees with the previous
writer including work. Linking it gives the [named result](URMDecisionDirect.lean)
including the guard, unread suffix and program. The earlier
account contains the writer and one frame allowance. Use that
allowance alongside admission for the sweep and [guards](URMWireTree.lean),
a second for [edge and forget scans and raw collection](URMDirectBudget.lean),
and two for the waiting stack. This gives the subtotal factor
$1+34+(395+3)=433$.
The [combined interpreter](URMDecisionThrough.lean) uses the
program streams from this invocation of the tape linker. Start
at the six transfers with one transition already counted. The
old build transition sent the same streams for zero internal
charge. This gives the same halt state and transition count.
Add the traversal meter and the [returned counters](URMDecisionDirect.lean)
for the writer, waiting operands, jobs, tables, terminal and
handoff to the interpreter's own bill. These charges and the
session arithmetic fit the allowances above. The solver bounds
the resulting meter plus the transition count for either walk.
This still treats production as one grouped transition.

### From preorder bits to a signed program (PARTIAL, Lean UNVERIFIED)

Use the [return controller](URMDirectControl.lean) on the
allocator's slotted prefix followed by the dense suffix. The
stack starts with `00`. A join writes `01`. On this return,
park the completed left table, write `10` and descend on the
remaining input. The second return recovers and merges the
tables. An insertion or forget saves its tag behind `111d`,
where $d$ selects forget. An edge saves the two tags and
the endpoint words as two [separately stopped segments](URMDirectSave.lean)
behind `110`. Each saved bit, including a tag terminator,
has its own marker. Save the words using a unary clock with
$v=1+\lfloor\log_2 q\rfloor$ marks for $q>0$ and one at zero. Transfer the marks
out during the first word and back during the second.

The [prefix induction](URMDirectPrefix.lean) is for an arbitrary
caller stack, initial bill, client state and suffix. It gives
$2N-1$ dispatches up to the return of an $N$-node outline.
One more reads the stop. The [writer callbacks](URMDirectCallbacks.lean)
consume the returned fields, including their order, and thread
the actual waiting suffix. The [fold identity](URMDirectReturn.lean)
recovers the signed archive and its charge, the root table,
both clocks and the bill including the two waiting moves.
[Read the dense data](URMDirectDispatch.lean) at the returned
suffix and use the reconstructed labels for endpoint order.
The [named comparison](URMDirectControlled.lean) preserves the
entire linker result.

| Local operation | Units excluding callbacks |
|---|---:|
| Initial stop and final return | $4+6$ |
| Leaf | $6$ |
| Join excluding children | $26$ |
| Insertion or forget with $T$ tag bits | $14T+34$ |
| Edge with $T$ tag bits and two $v$-bit words | $14T+38v+33$ |

The total is at most 19 times the slotted outline length.
[Expand each scan](URMDirectFine.lean) into transitions charging
at most 15 local units each. Draining fields can draw on earlier
charges. The [complete path](URMDirectFineRun.lean)
has the same bill after adding the four initial units. The
[final sample](URMDirectFineResult.lean) uses 19 times the full
slotted input length $I$ as an external observation index.
The [storage potential](URMDirectFineSpace.lean) counts the
stack, both clock sides, partially restored fields, saved names
and three cells per unread bit. Reserve four cells on a single
tag, two and three on the two edge tags and three during the
words. No step increases the potential, initially $2+3I+v$.

For a [writer settlement](URMDirectSettlement.lean) sum the
incoming archive, five bank lengths, two sealed lengths, both
successive archive lengths and the plain pile length. Let $H$
be the running maximum and $A$ the current archive length.
[Maintain](URMDirectSettlementTree.lean) $2H\le11A$ and
$2A\le\mathrm{cost}$. A description of $L$ bits has $A=2L+1$
and release adds $7L+3$. Integrality gives $H$ at most the
[released writer bill](URMDirectSettlementInput.lean). On a
single close, [thread seven heads](URMDirectSettlementChain.lean)
through five transfers. At marker tests the local sum plus
the incoming free lengths also covers stale cells, including
those of idle heads.

### Carrying the writer across closes (PARTIAL, Lean UNVERIFIED)

Begin with the archive stop and total free length $F_0$.
For current free length $F$ and archive work $P$, the
[invariant](URMDirectCarry.lean) is $2A+F\le P+F_0$. Writing
an arity increases $A$ by four and $P$ by eight. At the
next node, first write the five stops over the old free
sides. The [trial calls](URMDirectEmitSteps.lean) and
[nested scans](URMDirectEmitGroups.lean) give a sequence of
group openings, row writes and group closures.

The [key and action turns](URMDirectEmitFields.lean) both
use the empty plain head as temporary storage. The pile
is written alongside the key. For lengths $x,y$ the
[row charge](URMDirectEmitPass.lean) including both marks
is $17x+13y+18$. Opening a group costs two. Sealing $i$
items and marking the parent costs $7i+9$. For bank work
$Z$, [induction on this sequence](URMDirectEmitPath.lean)
bounds the observations outside the live archive by $F+Z$.
In particular the free total $U$ just before settlement
is at most $F+Z$.

Write $S$ for the live settlement sum. Let $T$ sum the
lengths of the raw pile, the row and item counters, both
sealed bodies and the delivered plain pile. The [read path](URMFramePilePath.lean)
uses the grouped frame reader to specify each key and its
boundary. Pop the marker and those bits one at a time.
[Induction on the pile](URMFramePileRun.lean) allows an
arbitrary suffix below the rows and keeps the insertion
result and charge. After the final stop the free side starts
with the reversed pile. Each pop preserves total extent.
The [close](URMDirectEmitClose.lean) gives
$$
F'\le U+T,\qquad 2A'+T+Z+P\le 2A+P',\qquad
S+Z+P\le 2A+P'+A'.
$$
Thus $2A'+F'\le P'+F_0$ and $S+U\le P'+A'+F_0$.
The last bound also covers emission since $S\ge A$.
Carry it [through both children](URMDirectCarryTree.lean)
as $P+A$ never decreases. [Release](URMDirectCarryRelease.lean)
uses the emptied plain head once more. The actual writer
bill plus $F_0$ bounds these observations through the last
marker test.

### Preparing both walks (PARTIAL, Lean UNVERIFIED)

The [address pass](URMAllocationStamp.lean) pushes a zero,
then one mark per miss until the first hit or exhaustion.
The [outline writer](URMAllocationStack.lean) takes a parsed
tree and visits the right child first at a join, threading
one destination through both children. It leaves the
preorder bits above any live suffix. With $G$ bank gates,
$J$ probes, $Y$ output bits and $C$ addresses, its
[work](URMAllocationStackCost.lean) is $G+4J+2Y+C$, with
$C\le Y$. The output [including pauses](URMAllocationStampTree.lean)
fits the suffix length plus the larger of $Y$ and the
initial free length, plus $t+1$ for the current bus.

Supply the binary vertex count on a separate head, using
one bit at zero. The [fork](URMDirectSetupClock.lean)
preserves these $v$ bits and gives one mark per bit in
$8v+3$ steps for $18v+3$ units and $4v$ cells. Turn the
outline [twice](URMDirectSetupTape.lean) onto the dense suffix
of length $D$, in $4Y+2$ steps for $10Y+2$ units. Initial
free lengths $f,g,h$ on the source, scratch and destination
give exact peak $Y+f+\max(g,Y)+D+\max(h,Y)$. With fresh
heads this is $3Y+D$. [Start the expanded controller](URMDirectSetupRun.lean)
on those results and link the actual archive and suffix.

The [controlled interpreter](URMDecisionController.lean) keeps
the grouped handoff and adds the $2N$ dispatches. Slot
allocation occurs in either branch of the earlier invoice.
It dominates both the slotted outline length and $N$. Hence
allocation, local work and dispatches together need at most
22 earlier bills. The [prepared interpreter](URMDecisionSetup.lean)
agrees on the halt state and grouped count for either
question. [Setup](URMDirectSetup.lean) keeps the reads and
replaces $G+J+Y$ by the stack, two turns and fork. Its
increment $(3J+2Y+C)+(9Y+2)+(18v+3)$ fits $12K+18(K+1)+5$,
where $K$ is the earlier joint ceiling for time and space.
The [solver](URMDecisionSolver.lean) therefore needs
$(433+22)K+12K+18(K+1)+5=485K+23$. With $R=|x|+B+2\ge2$,
[ten extra degrees](URMDecisionCombined.lean) suffice.
Reserve allocation plus $t+1$, both setup observations,
the direct reader observation, the larger of $H$ and the
writer bill and the larger controller sample. The same
ceiling plus the incoming input free length bounds this
sum. Add $F_0$ separately for dirty writer heads.

### From marker heads through the named input (PARTIAL, Lean UNVERIFIED)

The [source run](URMDirectSource.lean) takes bare named bits
and two unary marker heads. Let $t$ count the width marks,
$q$ the vertex marks, $b=t+1$ and $v=1+\lfloor\log_2 q\rfloor$
with $v=1$ at zero. The width [pass](URMDirectSourceTag.lean)
writes a zero then turns the marks onto the bare string.
Splitting it returns the same bits. Incoming free length $f$
becomes $h=b+\max(f-b,0)=\max(f,b)$ after the split.
Fork the vertex marks, saving one copy for fuel. Put a stop
after the other copy. With $n$ ones and $k\ge n$ fuel marks,
the [binary conversion](URMDirectSourceBinary.lean) costs
$M(k,0)=3k+4$ at zero. For $n>0$ it costs
$$
M(k,n)=3(n+1)+2\lfloor n/2\rfloor+10+M(k-1,\lfloor n/2\rfloor).
$$
The [halver](URMDirectSourceHalf.lean) takes one mark at a
time for three units per read through the stop. On the second
mark of each pair it enters a separate write state and pushes
one quotient mark for two units. It returns the parity bit
and leaves the suffix untouched. With the new stop already in
place, the [two heads](URMDirectSourceHalfSpace.lean) grow by
at most $\lfloor n/2\rfloor$ even at intermediate steps.
Consume one fuel mark at each halving and push the parity bit. Discard
the unused fuel. Induction gives $M(k,n)\le3k+20n+4$. At
zero seed a false bit for $\sigma=3$, otherwise $\sigma=1$.
A reversal produces the count in little-endian order. Together
the two sources cost
$$
S=(5t+3)+(18q+3)+(5q+3)+\sigma+M(q,q)+(5v+1)\le64(t+q+1).
$$
The [source samples](URMDirectSourceSpace.lean) fit
$L+f+2t+11q+5$ for bare length $L$.

[Scan](URMPreorderStep.lean) the named preorder directly.
Four heads hold the unread input, reversed output, active
bank and pending banks. Write $P=b(1+v)$ for the width of
a [bank](URMPreorderBank.lean). A row holds its live flag
and name. Initialize the [active head](URMPreorderDevice.lean)
for $2P$. At each node pop and decode it, use the grouped
bank gates and overwrite the vacated cells, for $5P$ besides
the gates. Emit the header and [addresses](URMPreorderBits.lean)
as they are read or found, followed at edges by both names.
A miss pushes a one. A hit or exhaustion pushes a zero.
At a join save the bank for $2P$ before going left. A leaf
restores a waiting bank for $3P$ or stops on an empty stack.
The active head receives a blank at the end.

The [prefix induction](URMPreorderPrefix.lean) allows
arbitrary caller frames and suffixes. Each subtree returns
through its last leaf, so the left subtree restores the
parent bank just as the right subtree becomes readable.
The input free side starts with the reversed consumed bits.
For $X$ named bits, $Y$ outline bits, $N$ nodes and $U$
joins, [one final turn](URMPreorderTurn.lean) onto this
spent input yields the old slotted string and dense suffix.
The work through the turn is
$$
2X+N+G+4J+7Y+C+5UP+2P+5NP+1.
$$
Let $r$ be zero at a leaf, unchanged at a unary node and
$\max(1+r_L,r_R)$ at a join. The saved head ends empty
with $\max(g,rP)$ stale cells from initial free length $g$.
The [four-head peak](URMPreorderFile.lean) is
$$
P+Y+D+\max(X+h,Y)+\max(g,rP)
$$
with dense length $D$. Each [node case](URMPreorderActions.lean)
admits [paths](URMPreorderTracks.lean) of pushes and pops
for all heads at two units per move. Since extent cannot
decrease, even [independent pauses](URMPreorderInterior.lean)
within those paths fit the next boundary. The [solver check](URMDirectFrontMotion.lean)
bounds their paid work by delivery and their space, including
the register allowance, by a particular setup observation.

[Use the split remainder](URMDirectFront.lean) for this
scan, fork the generated count word for the clock and
[link](URMDirectFrontLink.lean) the returned archive and
suffix. Both [walks](URMDecisionFront.lean) give the same
halt state and grouped count $j+2N$. The new delivery charge
already pays for the allocator dispatches. Extend the degree
in $K$ for the [polynomial reserve](URMPreorderNamed.lean)
$F=NP+P+(3P+2b+2v)$. The last term allows old and new banks,
a serialization register, both addresses and both name words.
Subtracting $A=X+G+J+Y$ from delivery leaves
$X+N+3J+6Y+C+5UP+1+2P+5NP\le7A+N+10F+1$.
With $N+q\le L\le K$ and $b\le K$, the [joint estimate](URMDecisionCombined.lean)
uses
$$
455K+7K+K+10K+1+128K+18(K+1)+3=619K+22.
$$
[Sum](URMDirectFrontSpace.lean) source, split, allocator with
registers and endpoint fork even at independent pauses for
$3L+3f+g+7b+15q+9+2A+F\le28K+9+3f+g$. Including the
[earlier samples](URMDecisionFrontSpace.lean) gives
$513K+32+4f+g$. The [solver](URMDecisionSolver.lean) still
uses ten additional degrees before external free lengths,
including a separate $F_0$ for dirty writer heads.

### Alternating quotients before either walk (PARTIAL, Lean UNVERIFIED)

Use one [input tape](URMHeaderInput.lean) with live part
$1^q0\,1^t0\,x$. Write $L=|x|$ and use $f,h,u,g$ for
the old free lengths on that tape, a spare, a parity stack
and the saved bank head. The first [division](URMHeaderPass.lean)
consumes $1^q0$ and writes $1^{\lfloor q/2\rfloor}0$ onto
the spare. Save the low bit. If the quotient starts with
one, [toggle the direction](URMHeaderPath.lean) and repeat.
If it starts with zero, pop the stop and finish. Thus even
zero contributes one digit. The [termination proof](URMHeaderLoop.lean)
uses leading ones, which strictly decrease on each exchange.
The [machine](URMHeaderRoute.lean) tests only the next bit.

The [induction](URMHeaderReuse.lean) allows both heads to
carry arbitrary suffixes. Reading a field of $n$ ones through
the delimiter vacates $n+1$ cells above its suffix. This
covers the following pass's destination needs. Hence the
initial input extent is unchanged and the first quotient
sets the spare capacity before reversal. The [saved digits](URMHeaderDigits.lean)
are in reverse of their little-endian order. [Turn](URMHeaderWord.lean)
them onto the spent spare head. The resulting word and the
still-prefixed input are the actual heads for the endpoint
fork and slot split.

Let $v=1+\lfloor\log_2 q\rfloor$ with $v=1$ at zero, and
$q_i=\lfloor q/2^i\rfloor$. With $w$ set bits, summing
$q_i=2q_{i+1}+(q_i\bmod2)$ gives $\sum_{i<v}q_i=2q-w$.
The stop push, parity push and peek add five per pass.
The [conversion bill](URMHeaderCost.lean) including the last pop is
$$
\sum_{i<v}(3(q_i+1)+2q_{i+1}+5)+2+5v+1
=8q-5w+13v+3\le21q+16.
$$
Put $H=\max(h,\lfloor q/2\rfloor+1,v)$ and $U'=\max(u,v)$.
Every [reachable prefix](URMHeaderPrefix.lean) fits the
[three-tape peak](URMHeaderPeak.lean) $L+b+q+1+f+H+U'$.
The [two clocks](URMHeaderClocks.lean) add $3b+3v$. The
input free length is now $a=b+q+1+f$.

The [allocator](URMPreorderStop.lean) can run to the first
empty return. Each [prefix visit](URMPreorderVisits.lean)
has a full header. Every dispatch consumes at least two bits.
The [expanded controller](URMDirectFineStop.lean) stops in
a terminal phase. Nine times the unread length plus the
return-stack length and a phase offset decreases strictly
until then. The offsets for descent, scanning, return,
recovery and the two word phases are $1,1,2,2,6,5$.
The [return](URMDirectFineExecute.lean) agrees with the
previous observation. Neither [scan](URMHeaderScan.lean)
needs $N$. The [linker](URMHeaderLink.lean) still does.

[Retain](URMHeaderFiles.lean) all the scratch of the split
and the fork, including the three original tapes, while
the allocator runs. Its input head is shared. The last turn
attains the [setup peak](URMHeaderBound.lean)
$$
P+Y+D+\max(X+a,Y)+\max(g,rP)+3b+H+U'+3v.
$$
Including registers gives at most
$L+4b+6(q+1)+2A+F+f+h+u+g\le14K+6+f+h+u+g$.
[Adding](URMDecisionHeaderSpace.lean) the earlier observations
from free length $q+1+f$ gives $500K+30+2f+h+u+g$.
The [two walks](URMDecisionHeaderPrice.lean) retain the
answer and dispatch count. Each vertex has a dense diagonal
record of at least six bits. Thus $N+6q\le L\le K$ and the
measured work through either walk satisfies
$$
455K+7K+N+10K+1+21q+16+18(q+1)+3 \le 479K+38.
$$

### Preorder endpoint output (PARTIAL, Lean UNVERIFIED)

For each edge dispatch, [the bits](URMEndpointEvents.lean)
sent from the two name registers to the reversed outline
also go to a [fifth tape](URMEndpointTape.lean). This charge
assumes fan-out from those registers. A join emits its left
stream and then its right stream even when the saved bank is
dirty on return. For $s_E$ introductions, the tape holds
$E=2vs_E$ bits in reverse order. They occupy disjoint fields
of the named prefix, so $E\le X$.

Until empty, [pop a record](URMEndpointRead.lean) into a
register by prepending, decode both words, then prepend
the pair to the result. More generally, a reversed stream
above an arbitrary live suffix and free list transfers the
forward stream onto that free list. Its pairs go before any
previous accumulator. The [combined pass](URMEndpointSupply.lean)
preserves outline delivery and returns the pairs in introduction
order, with their original orientations. The [motion](URMEndpointPath.lean)
uses $2E$ units each for writes and reads. Add $E$ for the
two decodes per record and $s_E+1$ for the loop tests. This
costs at most $6L+1$, with one unit at zero records.

The [scan](URMHeaderPairs.lean) supplies the [linker](URMHeaderPairLink.lean)
with the recovered list. Retaining its spent tape adds
[exactly $E$ cells](URMHeaderPairPeak.lean) to the setup
peak. With a further $2v$ for the record register the sum
of observations fits $503K+32+2f+h+u+g$. Both [paired
walks](URMDecisionPairs.lean) preserve the same halt and
$j+2N$ steps within $485K+39\le511K+38$ measured units.
Each extra degree multiplies $K$ by at least eight, and $K\ge64$.
Thus [three degrees](URMDecisionHeaderDegree.lean) suffice
for [this route](URMDecisionHeader.lean) before external
free lengths. The joint statement retains ten for all routes.

### Reverse admission in both index walks (PARTIAL, Lean UNVERIFIED)

[Capture](URMEdgeTapeCapture.lean) changes what is available
at the end of the preorder traversal. Start a separate unary
field with a zero and count every dispatch, including the
final leaf. At an edge, [compare and order](URMEdgeTapeEvents.lean)
the two vertex words before pushing them. The join induction
concatenates the left and right streams in that order.
[Gather](URMHeaderEdgeScan.lean) returns the same outline
and a count and tape for the linker. Neither an external
node count nor a decoded list of introductions enters the
[new walk](URMDecisionStreamed.lean).

Write $\ell=1+\lfloor\log_2 N\rfloor$ with $\ell=1$ at
zero. Convert the field and [prepend each bit](URMNodeRead.lean)
to the count register. In most significant bit order it
denotes $N$. Of the four units per digit, one tests the
head, two pop and one latches. Reserve one last empty test.
With $a$ unread digits the [cost and space balances](URMNodeClock.lean)
give $C_N-4a$ and $R_N-a$, where
$$
C_N+5\operatorname{popcount}(N)=8N+17\ell+4,\qquad
R_N=N+1+\max(\lfloor N/2\rfloor+1,\ell)+2\ell.
$$
The $2(N+1)$ units for the unary writes are separate.

Use $H$ here for the number of unordered vertex pairs including
the diagonal. For each dense tag, [pop](URMEdgeTapeProbe.lean)
all $s_E$ records and disjoin the comparisons. After a hit
continue the same scan. Write each code backwards onto
scratch, then [turn](URMEdgeTapeReturn.lean) the resulting
forward stream back to its source. The source is restored
and scratch has all $E$ bits stale. Pops, decoding and writes
cost $5E$, tests cost $s_E+1$ and the turn costs $5E+1$.
Add $2E+2s_E$ gates for comparisons and disjunctions.
Orientation and capture together cost $8E$ once. With
$2N+E+6H\le L$, [this charge](URMHeaderEdgePrice.lean) satisfies
$$
P_e=8E+2(N+1)+C_N+H(12E+3s_E+2)\le17K+23.
$$
Both empty tests are included even at $E=0$.
The [projected paths](URMEdgeTapeSpace.lean) and the
[registers](URMDecisionStreamed.lean) add at most
$R_N+2E+2v+1\le4L+7$ cells.

The [second walk](URMDecisionBank.lean) also replaces the
list of dense rows and the intermediate list of marked rows.
Write $w=2v$ and $p=n+5$ for the tag and payload lengths,
where $n=1+\lfloor\log_2 m\rfloor+B$ with the zero convention.
The generated tags occupy $T=Hw$ bits. The dense suffix
occupies $D=Hp$. Push the tags in order and turn the actual
payload tape onto a fresh head. The [row reader](URMReverseBankRead.lean)
restores field order while popping the two heads together.
The tag head alone [controls the loop](URMReverseBankLoop.lean).

For $m$ admitted positions and $H-m$ outside positions the
[five columns](URMReverseBank.lean) have $A=m(w+p)+H-m$ bits.
On a hit shift in the tag, socket, force and permit bits. On
a miss shift the required bit into the outside column.
After the last $i$ rows, the [invariant](URMReverseBankFold.lean)
identifies the columns with the right fold on that suffix,
the spent sides with its two forward streams, and the edge
head with its starting state. At $i=0$ the fresh
scratch is empty. Every later row can reuse the entire
scratch. The loop ends with both heads exhausted on a
complete file. The [packed result](URMReverseBankInput.lean)
gives the same guard, masks and socket bits. The [archive](URMHeaderBankLink.lean)
links to the same program in both directions.

The tag writes cost $2T$, the turn $5D+1$, reads with decoding
$3(T+D)$ and tests $H+1$. Each row uses one complement and
three gates per column bit. Include $5vq$ for the tag generator.
The [work and storage bounds](URMReverseBankBounds.lean) use
$$
P_b=5T+8D+H+2+H(1+3A)+5vq,\qquad
R_b=2T+2D+w+p+2A.
$$
The [retained sum](URMReverseBankSpace.lean) includes generated
tags, the three heads, a full row and two copies of the columns.
Take the common degree at least three, so that for $R=L+B+2$
one has $64R^3\le K$. Then $H,m,q,v\le R$, $p\le3R$ and
$A\le6R^2$, giving $P_b,R_b\le K$. This pays the displayed
gates again wherever the earlier account overlaps.
With $P_e+P_b$ added, [the two runs](URMDecisionBankRun.lean)
preserve the halt, the $j+2N$ grouped steps and the earlier
answers. Measured work including steps fits $497K+61$.
The sum of observations fits $505K+37+2f+h+u+g$. Three extra
degrees cover both before external free lengths.

There is also an [attained peak](URMReverseBankPeak.lean)
for five heads. Keep $a$ old cells on the dense source and
start its destination fresh. The spent source has $D+a$ cells.
The tag and payload copies keep $T+D$ cells after admission,
and the captured source keeps $E$. The first search fills the
scratch with another $E$ cells if $H>0$. For $H=0$ the scratch
never grows. Thus all [independent pauses](URMReverseBankPauses.lean)
on these heads fit the actual final sum
$T+2D+a+E+\mathbf{1}_{H>0}E$. This counts the two turns
at arbitrary times and excludes the grouped generator,
registers and columns.

### Producing the tags without a tag array (PARTIAL, Lean UNVERIFIED)

Use the [head restored by the width fork](URMTagClockInput.lean).
The first $v$ pops and latches supply a binary remaining count.
At fixed width a decrement adds the all-ones word with carry
in zero. Exactly the positive counts give carry out one.
The [inner loop](URMTagClockRow.lean) starts at $(x,x)$ with
the old remaining count. On each successful decrement, push
the endpoints left then right and advance the right endpoint.
The [outer loop](URMTagClockRows.lean) starts at $x=0$ and
saves its own decremented count across this row. Hence row $x$
emits $q-x$ pairs. The largest counter value, including the
unused final increment, fits because $q<2^v$.

The [controller](URMTagClockControl.lean) uses the carry as
its branch bit. A [complete path](URMTagClockRoute.lean)
has $H+q$ increments and $H+2q+1$ decrement tests. Every
reachable prefix extends to the same stop. The stack and
meter are bounded there by their final values. Matching
the stack against the reversed triangular list identifies
the [bank input](URMTagClockLink.lean) before any switch.
Consequently [both masks and all guards](URMHeaderTagLink.lean)
agree even on diagonal rows outside the graph. The [joint
solver](URMDecisionSolver.lean) retains the signed optimum,
histogram and the inverse law on the specified fiber.

For $C=31v+10$ one update costs $C$ including $5v$ gates.
The complete generation price replaces $2T+5vq$ by
$3v+2T+(C+1)(H+2q+1)+C(H+q)$. Thus the [increase](URMTagClockBounds.lean) is
$$
\Delta=3v+(C+1)(H+2q+1)+CH+(26v+10)q\le49R^2\le K.
$$
Here $2H+3q+1\le R$ and $C+1\le46R$.
The marked input and reversed output each need $2v+1$
cells and both plain words need $v$ each. These [four heads](URMTagClockAdder.lean)
can reuse earlier cells. They reach $6v+2$ even in the final
failed test. Add the [node conversion and register](URMTagClockCuts.lean)
and the five heads above. On each [named file](URMDecisionTagPeak.lean)
the [maximum for independent cuts](URMTagClockPeak.lean) is
$$
R_N+6v+2+T+2D+a+E+\mathbf{1}_{H>0}E.
$$
The bank allowance drops one copy of $T$, adds the four
tapes and reserves ten words for two versions of each
counter and endpoint and a pair buffer. It is now
$R_b-T+16v+2\le2K$. The [metered route](URMDecisionTags.lean)
uses $P_e+P_b+\Delta$ above the header charge. Including
$j+2N$ grouped steps, [both directions](URMDecisionTagRun.lean)
fit $498K+61$ and the observation sum fits
$506K+37+2f+h+u+g$. Three further degrees still suffice
before the four free lengths.

### Supplying the bank from seven physical heads (PARTIAL, Lean UNVERIFIED)

The header, four loop words, scratch and tag stack are
[separate heads](URMTagLoad.lean). The vertex word reaches
the outer count via the right endpoint head. Count the old
cells of the header in its extent $W$. A [turn](URMTagTransfer.lean)
can deliver the read bit to two destinations with two writes.
For a copy, [duplicate on return](URMTagDouble.lean) to
preserve order. For the tag stack, duplicate on the outward
pass so the bank will recover a pair in the order it expects.
The [five-gate cell](URMTagRipple.lean) needs just a constant
operand bit and the carry in addition to the bit read.

| Part of the [control loop](URMTagMachine.lean) | Occurrences | Work each |
|---|---:|---:|
| Load count and initialize left endpoint | $1$ | $10v$ |
| Copy count, decrement, test and copy left endpoint | $q$ | $33v+2$ |
| Decrement, test, emit both words and increment right endpoint | $H$ | $46v+3$ |
| Failed inner test, clear both words and increment left endpoint | $q$ | $30v+3$ |
| Copy count and fail the last outer test | $1$ | $23v+2$ |

[Row induction](URMTagInner.lean) and the [outer induction](URMTagTriangle.lean)
give the original stack and a saving
$S=v+9+q(30v+27)+H(20v+18)$ against the serial charge above.
The [evaluator](URMTagDrive.lean) stops within $(2^v+1)^2$
decisions. The [new link](URMHeaderTapesLink.lean) preserves
the failure exit as well as the program, so the masks, guards,
optimum and signed histogram are unchanged. For [either index
request](URMDecisionTagRun.lean) the charge plus $S$ equals
the old charge with the same $j+2N$ grouped steps.

The [event sequence](URMTagEvents.lean) counts a new cell
only on a push without a free cell. The [seven heads](URMTagTapesPeak.lean)
reach $W+5v+T$ even when $T=0$. After handoff, count the tag
stack among the bank heads and keep the six others. The
[allowed pauses](URMTagTapesCuts.lean) include independent
node cuts and bank projections. With a fresh dense destination,
the [fourteen heads and register](URMTagTapesRetained.lean)
end at their maximum
$R_N+W+5v+T+2D+a+E+\mathbf{1}_{H>0}E$.
The event record and evaluation horizon serve to observe
the machine. This bound excludes storing the record,
recursion of the evaluator and generating the fixed control.

### One dense source through admission (PARTIAL, Lean UNVERIFIED)

Each [successful move](URMDirectFineReads.lean) of the expanded
controller removes a prefix of at most three bits. A unary
node accounts for the three-bit case. The charge covers two
units per bit, separately before and after [any pause](URMDirectFineInput.lean).
For outline $y=a_1a_2$ and suffix $d$, the input at that pause
is $a_2d$ with free side $a_1^{\rm rev}l'$. Here $l'$ is
what remains when the [turn](URMHeaderHandoff.lean) writes
$y$ over the vacated cells of the tree and headers.
At handoff the free side is $y^{\rm rev}l'$. With $X$ tree
bits and $Y$ outline bits, its length is
$Z=\max(X+b+q+1+f,Y)$. Substitution in the [named link](URMHeaderHandoffNamed.lean)
preserves the result and work because the dense turn reads
only the live bits and uses a fresh destination.

For pending depth $r$ and record width $P$, the [setup files](URMHeaderShared.lean)
reach
$$
F_*=Y+\max(g,rP)+P+3b+\max(u,v)+3v+W+D+Z.
$$
The [first two phases](URMHeaderBankCuts.lean) add at most
$R_N+E$ for the independent tally and capture. In the last
phase substitute $a=Z$ in the fourteen-head calculation and
count $W+D+Z$ just once. The [attained peak](URMDecisionSharedPeak.lean)
is $F_*+J_*$ with $J_*=R_N+5v+T+D+E+\mathbf{1}_{H>0}E$.
Put $C_*=2v+1+10v+w+p+2A$ and $R'_b=R_b-T+16v+2$.
The [comparison](URMDecisionSharedRoom.lean) is exact,
$$
J_*+C_*+D+v+2+\mathbf{1}_{H=0}E=R_N+2E+2v+1+R'_b.
$$
Use $R_N+2E+2v+1\le4L+7$, $6q\le D$ from the diagonal
records and $R'_b\le2K$. If $L+b$, the allocation cost
and preorder file bound each fit $K$, including preorder
registers and $C_*$ gives at most $10K+13+f+h+u+g$.
This is a local observation in [both directions](URMDecisionTagRun.lean).

The [controller](URMDirectFineHeads.lean) keeps a pending stack,
the two halves of the unary clock and separate slot and name
heads. Reversing clock direction changes their roles. Restoring
slots leaves the names in place. Issuing a field empties its
head at two units per bit. Write $s$ for stack length and
$a$ for the live sum of the two fields. The [charge proof](URMDirectFineEdits.lean)
uses credit $C=s+4a+\alpha$ in half units. The offsets for a
single tag, the two edge tags, either word and completion
are $4,2,2,1,2$ respectively and vanish elsewhere. For fee $p$
and six-head movement cost $m$ we have $2m+C'\le2p+C$.
Thus restoring one bit saves enough for the later field drain.
Both endpoint credits equal two. Including the initial stop
writes, the [run](URMDirectFineReplay.lean) fits the previous
allowance $19Y$ with the unary clock supplied.

With $x$ unread bits the [space potential](URMDirectFineCapacity.lean)
$9x+4s+8a+\beta$ has offsets $15,14,15,12,0$ in the same order,
zero elsewhere. Its decrease and $x\ge D$ imply $4s+8a\le8+9Y$.
A prefix replacement reads before writing, so the final extent
of each head records its largest live size. Each clock side
has at most $v$ cells. For the five heads together this gives
$2R_c\le8+9Y+4v$. The [joint tape maximum](URMDirectFineCuts.lean)
over independent cuts is $F_*+J_*+R_c$. The source is still
counted once. Using $Y\le K$, $6q+1\le K$ and $v\le q+1$
gives $R_c\le5K+5$. The [named walks](URMDecisionControllerBank.lean)
therefore fit $15K+18+f+h+u+g$ for these observations including
registers. Work beyond the client port and global storage remain
outside this estimate. Lean verification is pending.

The sweep still uses supplied tables. Direct production assumes
typed dimensions and layouts. The new encoding requires correctly
formed unary fields, separate weight-width marks and query data.
The grouped decoders, bank comparisons and switches, wire scheduling,
typed labels and their stack, other slot and word decoding,
storage for decoded lists on earlier routes, trial continuations
and some copy routing remain open. The new route still uses typed
address and guard dimensions. The earlier bank also uses a
grouped tag generator. Global peak storage still needs
bounds for other frame interiors, guards, filtering, shared
scratch and the internal operations of the plain pile consumer.

A unit per visit remains. The counts assume free constants,
fixed port layouts and wiring. Open costs include other field
transfers, remaining reader buffers, physical access to the other stacks,
routing dimension words to writers, generating the controllers,
port layouts and circuits for decoded dimensions,
implementing the remaining lists and call stacks, other branches and recursion bounds,
routing other inputs, local values, the remaining constant banks,
other variable-length transfers, storage and wire access. The
full bit-time proof remains written only. The
[paper source](../../../preprints/general-urm-treewidth/paper.tex)
includes the stack writer, return loop, waiting tape, local job stacks,
insertion tape, terminal scan, child attachment, streaming field
readers, direct table transfers, port selection and delivery,
serial counters, width generation, canonical sign recount,
forward evaluation, position generation, serial cell arithmetic,
the conditioned bank and packed field pass through indexing,
generated frame commands, recovery of the program extent,
renewable timers, bank updates, instruction boundary storage,
persistent file access, selector control, the elementary product
and paired passes, the four-head scan and all four contributions
through the outer interpreter, elementary copies, releases and
field reads, boundary and sampled interior storage, elementary
selection, marked row loading, slot reuse, measurement of the
payloads, serial admission from fetched packets and selected
storage for the table sweep. It also describes the direct
traversal, waiting transfers, guard reloads, bounded control steps,
writer settlements, nested emission and reuse, slot output,
endpoint clock preparation, generation from markers, the
four-head scan, interior pauses and combined storage samples.
These later Lean drafts still need verification. The PDF was rebuilt on bakkie on 30 December 2026.

## 6. Checks and limits

The [direct run](urm-direct-audit.py) matched 79,774 packed
bits and 152,043 description bits on 13 trees with 129 nodes.
The comparison followed generation of all tables. The replay
reuses Python framing, trial, normalization and circuit routines.
It includes 461 admitted packet pops, 669 empty groups, 2,042
raw rows and 81,978 insertion probes, with 59 hits and 1,983
misses. The maximum live waiting length was 439 bits. The
eight transfers moved 42 keys. A further 567 two-level cases
used every suffix of length at most five, including empty
tables and tables with distinguishable rows.

| Modeled work on these fixtures | Units |
|---|---:|
| Earlier scheduled sweep including prefix | 1,497,854,347 |
| Edge and forget guards | 4,953,615 |
| Edge and forget frame calls | 195,002,892 |
| Raw pop and insertion probe frame calls | 6,361,272,445 |
| Waiting stack including handling | 895,618 |
| Writer | 5,287,671 |
| Subtotal before the controller and tag refresh | 8,065,266,588 |
| Repeated tag supply | 137,214 |
| Named input reads and slot writer | 11,172 |
| Two turns onto the suffix | 7,286 |
| Endpoint clock | 561 |
| Controller excluding clients | 9,960 |
| Grouped dispatch count | 258 |
| Total with two-turn setup | 8,065,433,039 |

The [controller](urm-control-audit.py) consumed 726 outline
bits and used at most 169 stack bits. The 1,788 outer forks
included 1,724 repeat uses. The [step replay](urm-fine-audit.py)
matched all events, suffixes and charges with 1,206 steps on
these trees and 621,000 steps on 9,252 synthetic traversals.
The maximum local cost was 15. The [settlement check](urm-settlement-audit.py)
found maxima of 3,048 cells during waiting passes and 470,009
in the live settlement sum on the fixtures. Another 837
synthetic trees gave 4,185 closes and 3,348 passes including
1,116 empty passes. At each close the seven-head replay
checked five transfers with varied initial free sides. It
compared the charged work, final archive and pile. The 13
fixtures included 237,808 marker tests and 1,755 writes into
stale cells. These transfers are already in the writer bill.

The [reuse comparison](urm-carry-audit.py) ran 8,192
synthetic trees and the 13 fixtures in three modes. Loading
completed banks, following nested writes and then sharing
the plain head all gave identical piles, scripts and charges.
The last two changes affected stale item lists at 80 fixture
closes and stale plain lists at 48 respectively. Sharing
gave 289,597 field overwrites, 58,805 settlement overwrites
and 26,622 release overwrites. The maximum sampled extent
of all seven heads was 306,557 cells. On the fixtures the
frame reader consumed 79,328 key bits and 2,171 markers,
including 129 stops. All extents and returned free lists agreed.

The [address comparison](urm-stamp-audit.py) exercised 122,640
buses and 166 translations with 2,564 addresses. On the
13 fixtures the writer used 7,866 gates, 264 probes, 726
output bits and 132 calls for 10,506 units plus 666 reads.
The [setup replay](urm-setup-audit.py) checked 29,760 placements
and 617 dimensions. With the two turns and 29 clock marks,
setup rose from 9,522 to 19,019 on the fixtures. The largest
combined fork and two-turn sample was 483 cells.

On a separate set of nine named inputs the [combined replay](urm-through-audit.py)
sent 18,831 description bits to the tape linker. The resulting
91,949 program bits drove 26 requests across 156 channels.
The 11 rank and unrank round trips matched direct enumeration,
including 40 exclusion probes. Four requests were rejected.
The interpreter counted 140 transitions and 483,610,788,378
units including session arithmetic, excluding production.
The replay shares the interpreter and reuses each fixture's
streams across requests. Running the controller once per
fixture reproduced these outcomes with 156 dispatches, 5,249
local units and 15,744 units for 298 outer tag forks. The
two-turn setup took 8,957 units in place of 3,862 for allocation.
It preserved every answer and probe. This count of dispatches belongs to nine
builds. The 140 interpreter transitions belong to 26 requests.

The [source replay](urm-source-audit.py) exercised 17,577
prefix placements and splits with 58,218 overwrites. For 267
counts through 2,049 it took 1,907 halving passes and 46,654
pushes for 1,519,256 units. The [halving check](urm-halving-audit.py)
compared the remaining suffix, both free sides, parity, cost
and extent on 57,411 inputs. The 540,891 reads and 228,228
writes included 110,298 overwrites.
The [one-turn comparison](urm-preorder-audit.py)
checked 1,023 buses and 166 normalized trees with 2,188 nodes
for 690,120 units. In 1,944 further cases it visited 42,282
nodes with 7,290 joins and saved 71,280 bits. Each of 2,673
nested saves differed from the preceding pending frame. The
maximum depth was eight. The measured four-head peak matched
the formula, including all 1,728 cases with initial stale cells.

| One-turn setup | 13 fixtures | 9 named builds |
|---|---:|---:|
| Nodes and joins | 129 and 4 | 78 and 4 |
| Named prefix and outline bits | 666 and 726 | 398 and 388 |
| Saved bits at joins | 36 | 32 |
| Active bank units included in delivery | 6,526 | 3,044 |
| Delivery through the turn | 22,316 | 10,301 |
| Width and count sources | 154 + 1,843 | 67 + 1,171 |
| Endpoint fork | 561 | 387 |
| Setup units | 24,874 | 11,926 |
| Peak cells on the four heads | 388 | 222 |
| Maximum with the clock sample added | 400 | 234 |
| Largest sum including sources, split, registers and clock | 1,001 | 599 |

Replacing the two-turn setup in the first table by 24,874
gives 8,065,438,894 units on the 13 fixtures. On the nine
builds the 624 expanded steps reproduced the 156 dispatches.
The description and program lengths, answers, probes and
rejections agreed again. These checks reuse earlier circuits
and the interpreter. The last row sums separate observations.
It counts the input at three pauses and excludes other storage.

The [single-file replay](urm-header-audit.py) ran 23,136
cases through 4,097 vertices, with 1,344 zero counts and 22,779
cases with stale cells. It checked the cost including Hamming
weight, the two suffixes, both clocks and the three-head peak.
The 76,560 passes made 53,424 direction changes, 984,192 reads
and 584,208 pushes including 424,168 overwrites. There were
17,088 words with stale cells beneath them. The loop cost
4,243,824 units and the turn 405,936. The peak was 6,180.

| Single-file setup | 13 fixtures | 9 named builds |
|---|---:|---:|
| Passes and role changes | 29 and 16 | 20 and 11 |
| Conversion plus clock | 636 + 561 | 434 + 387 |
| Delivery through the turn | 22,316 | 10,301 |
| Setup units | 23,513 | 11,122 |
| Conversion peak | 264 | 155 |
| Allocator peak | 389 | 229 |
| Retained setup tapes | 413 | 250 |
| Retained tapes plus registers | 461 | 284 |
| Sum at separate pauses including shared heads repeatedly | 980 | 585 |

The revised first total gives 8,065,437,533 overall. The
nine builds again gave 624 expanded steps, with 140 interpreter
transitions across the 26 requests. Eleven round trips, forty
probes and four rejections agreed with enumeration. These checks
reuse the grouped circuits and interpreter.

The [endpoint replay](urm-endpoint-audit.py) tapped the
actual name pops of the preorder machine. It checked against
an independent recursive parse and substituted the recovered
pairs for the producer's list on all 22 downstream cases.

| Input | Pairs | Descending | Empty tapes | Bits | Extra units | Tape peak | Five allocator heads |
|---|---:|---:|---:|---:|---:|---:|---:|
| 166 normalized trees | 550 | 310 | 10 | 3,612 | 18,776 | 160 | 1,517 |
| 13 fixtures | 24 | 13 | 2 | 120 | 637 | 24 | 413 |
| 9 named builds | 13 | 11 | 2 | 68 | 362 | 12 | 241 |

Setup including this tape took 24,150 and 11,484 units on
the two downstream sets. The 26 requests agreed with
enumeration again. The five-head column omits clocks,
other retained tapes, registers and the typed list.

The [search replay](urm-streamed-mark-audit.py) checked 38
count boundaries, 90 synthetic columns including 60 with
duplicates, and 279 dirty scratch cases. The [bank replay](urm-reverse-bank-audit.py)
compared 642 synthetic banks including 427 with old cells.
For the 166 trees it generated payloads. The 22 downstream
cases used their actual dense bits. The next totals include
all comparisons, even after a hit. The peak column counts
only the tag head and the two dense heads, including free sides.

| Inputs | Rows | Comparisons | Dense bits | Tag bits | $P_e$ | Tape and tests in $P_b$ | Switch gates | Tag gates | Three-head peak |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 166 trees | 2,468 | 18,054 | 37,082 | 17,700 | 1,957,278 | 387,956 | 1,672,532 | 11,570 | 6,732 |
| 13 fixtures | 88 | 192 | 1,218 | 432 | 15,906 | 12,018 | 12,730 | 480 | 360 |
| 9 builds | 53 | 104 | 382 | 290 | 9,096 | 4,577 | 5,126 | 315 | 200 |

Measuring the five heads together gave maxima of 7,052,
408 and 224 in the same order. The 642 synthetic banks
also allowed a stale destination and peaked at 123 cells.
For 20 further tests with no tags and nonempty edge columns,
the original 1,426 bits were retained with no scratch growth.
These last inputs test the generic tape code outside the
named graph format.

Both replays agreed with enumeration on the nine builds,
including eleven round trips, forty probes and four rejections.
They share the grouped switches and interpreter.

The [serial tag replay](urm-tag-clock-audit.py) also passed
the 642 synthetic and 20 no-row tests. On 42 boundary inputs
through 129 vertices it checked 972,544 pushes for 66,296
pairs. Four retained adder tapes used at most 38 cells in
10,920 positive-width additions through six bits, with
393,078 of 393,216 writes reusing stale cells. Both
zero-width carry inputs bypassed the adder.

| Inputs | Increments | Decrements | Load | Tape work | Gates | $\Delta$ | Twelve tapes and node register |
|---|---:|---:|---:|---:|---:|---:|---:|
| 166 trees | 3,194 | 4,086 | 1,452 | 726,076 | 125,630 | 845,674 | 7,174 |
| 13 fixtures | 128 | 181 | 87 | 22,564 | 3,745 | 26,097 | 465 |
| 9 builds | 77 | 110 | 60 | 14,844 | 2,495 | 17,194 | 273 |

The last column takes the maximum after combining extents
on the same input. The normalized trees use standalone vertex
conversion. The fixtures and builds use the restored word.
The new charge includes a carry test per decrement. The
26 requests again agreed with enumeration, using the same
switches and interpreter.

The [seven-head replay](urm-tag-tapes-audit.py) compared
the emitted bits with direct enumeration on 257 word inputs.
It also passed the 642 synthetic and 20 no-row cases.
For the three groups below the last column includes the
vertex input head and all its old free cells. Each row gives
total generation costs and maximum cell counts.

| Inputs | Work including writes | Saved | Seven heads | Fourteen heads and node register |
|---|---:|---:|---:|---:|
| 166 trees | 580,220 | 312,424 | 1,564 | 7,176 |
| 13 fixtures | 17,431 | 10,010 | 78 | 463 |
| 9 builds | 11,596 | 6,493 | 78 | 271 |

All 26 requests agreed with enumeration, including four
rejections and eleven round trips. The bank switches and
the interpreter are shared with the preceding replay.

The [expanded controller](urm-fine-audit.py) read zero,
one, two or three bits on 347,292, 208,944, 64,620 and 144
steps respectively over 9,252 synthetic runs. Motion on six
heads cost 4,465,584 against a charge of 4,952,232. On 18,504
steps motion exceeded the local fee. The [physical
handoff](urm-header-bank-audit.py) checked both sides of the
source on every step. Across 166 normalized trees, thirteen
fixtures and nine named builds, the joint maxima were 8,164,
723 and 448 cells before retaining the controller heads, then
8,959, 850 and 522 with those heads. These include the node
register and exclude preorder registers and $C_*$. Controller
motion cost 212,096 against 234,795 charged across the 188 inputs. The outline needed new cells
in 51, two and one cases respectively. All 26 requests agreed
with enumeration, including four rejections and eleven round
trips. The [budget check](urm-shared-room-audit.py) covered
65,610 size tuples including 972 synthetic cases with an edge
column but no tags, where the second edge copy is unused.

The [head replay](urm-reload-audit.py) exercised 5,760 synthetic
forks and 66,382 producer forks on 570 sources. The latter used
18,193,162 actions and 40,685,682 units already in the filter
charge. The [guard checks](urm-wire-audit.py) included 1,885
coincident pairs among 8,544 synthetic cases and 988 edge pairs
and 800 forget decisions on producer rows. The [storage replay](urm-inside-audit.py)
checked 144 synthetic circuits, 355 producer setups with 1,741
halving passes and 215 producer circuits. Keeping every table
still gave a maximum selected sample of 46,838 cells. These
are finite checks only.

The [prefix replay](urm-slot-supply-audit.py) checked 2,029
complete inputs and 23 truncations. Its 13 producer fixtures
passed the actual suffix to the [vertex name translator](urm-allocation-audit.py).
The translator consumed 666 tree bits, preserved 1,218 dense
bits and matched the 726 reference outline bits. Its 7,866 gates
and 264 slot probes have a separate account. Across 129 nodes
the split cost 360 and the frame calls cost 17,095,174. Including marker
writes, dimensions, inspection and loads gives 18,027,756.
The [packet replay](urm-offer-audit.py) used 13,071 synthetic
packets and 925,763 producer proposal bits. The [combined
run](urm-align-audit.py) matched the earlier circuit and pop
order on all 38,541 proposals, including 2,350 join visits with
different activity masks. Of 1,600 additional synthetic cases,
650 had differing masks. These checks share the bank, producer
and serial comparison routines.

| Filter charge | Insertion | Join |
|---|---:|---:|
| Measurement and initial enables | 71,720 | 264,796 |
| Packet and child alignment | 20,782,965 | 92,027,646 |
| Packet fork and write or discard reserve | 7,629,230 | 18,561,921 |
| Serial tests | 264,743,860 | 933,374,174 |
| Original admission gates | 28,837,675 | 103,129,815 |
| Mask and counter gates | 3,034,645 | 7,368,144 |
| Total | 325,100,095 | 1,154,726,496 |

The packet fork, 461 stack writes and 38,080 discards used
19,664,029 of the 26,191,151 reserved units. Every stack,
including its suffix, agreed at the reference pops.
Adding setup and delivery once to the totals with the full
reserve gives 1,497,854,347 modeled units.
The [storage replay](urm-peak-audit.py) checked six synthetic
schedules and 27 synthetic loads, then 48 producer schedules,
including 2,196 stamps and 102,122 field actions. With four
suffix bits per table the largest selected reader sample used
5,820 cells with two stale tag cells. Keeping all supplied
tables and using a fresh tag gave a largest tree sample of
46,838 cells.

The [price check](urm-align-bound-audit.py) independently
expands the group inequalities as integer polynomials. Split
each of $b,m$ and, at joins, $j$ into zero and a positive count
written as one plus a variable. Allow one plus any nonnegative
number of visits, independent old and proposal widths and a
nonnegative bank charge. All 156 budget differences over the
12 cases had nonnegative coefficients. The check concerns the
specified cost expressions and leaves the connection to the
programs to the pending proofs.

The [elementary selector replay](urm-relay-audit.py) matched
all nine heads at grouped boundaries on 15,240 scans, including
5,080 with multiple hits and 3,844 with padding. The 396,548
grouped steps expanded into 821,852 elementary actions for
1,666,980 units. The [block replay](urm-span-audit.py) used 315
programs including 45 empty ones. It covered 945 blocks and 315
terminals. The 7,560 field reads took 334,845 actions. Across
5,355 selections, 494,729 grouped steps gave 1,193,442 elementary
actions against 2,859,248 units of selector work and a combined
bound of 3,415,860. It checked the bound at every solve suffix.
The largest sum of independent maxima with the boundary was
6,971 cells. The largest retained sum including release was
42,573 cells.

The [inspection replay](urm-feed-audit.py) consumed 1,458 header
bits in 215 pairs, restored all 430 heads and matched 79 passing
and 136 failing pairs. This cost 136,129 units. The [complete
reader](urm-feed-load-audit.py) also tested 392 synthetic loads,
including zero widths. On the 13 producer inputs it generated
the dimensions for every group, read each payload in order,
checked decoding and restored live and stale cells.

| Groups | Loads | Payload bits | Dimension work | Load work including timers |
|---|---:|---:|---:|---:|
| 140 insertion | 140 | 3,050 | 64,320 | 133,250 |
| 215 join | 430 | 11,376 | 92,743 | 504,640 |
| Total | 570 | 14,426 | 157,063 | 637,890 |

The same replay checked the schedule on six synthetic inputs
including empty tables, then on the producer tables. The latter
made 44 insertion round trips and 25 round trips for joins.
The 752 frame calls cost 17,095,174 units. The 20,860 existing
output writes were tracked separately. Marker writes added 280
units for insertions and 860 for joins. Each repeated scan used
the preceding right tape and slot stack. The replay checked the
reverse callback order and both final tables with suffixes.

The [serial replay](urm-roster-audit.py) ran every mask program
of length zero to twelve with both starting accumulators and two
stale suffixes. It checked 32,764 runs including 10,920 truncated
instructions, 917,524 transitions and 1,638,436 units of work.
On 9,000 synthetic aligned records it compared the tests with
numeric references. An initial integer oracle missed wraparound
on oversized rows. The corrected reference reduces every count
modulo $2^{d+1}$ and also checks ordinary counts on the 4,800
cases with $h<2^d$. In 37 oversized cases a counter wrapped.

| Producer test | Proposals | Admitted | Rejected | Earlier gates | Serial work |
|---|---:|---:|---:|---:|---:|
| Insertion | 11,270 | 424 | 10,846 | 28,837,675 | 264,743,860 |
| Join | 27,271 | 37 | 27,234 | 103,129,815 | 933,374,174 |
| Total | 38,541 | 461 | 38,080 | 131,967,490 | 1,198,118,034 |

The serial tests took their payloads and cached bits from the
scheduled passes. The reference circuit used separate encodings
of the same child rows. Every verdict and the retained code order
agreed. Group multiplicities and proposal counts matched the
producer on each fixture. The work column excludes inspection,
loads, dimension setup and markers. Loads, dimensions and markers
added 197,850 units for insertion and 598,243 for joins. The
serial tests plus these three items fit 224 times the earlier
gate count in every group. Pair inspection was counted separately.
These replays share the producer and encodings.
The serial comparison uses the word cost formulas for copies,
turns and addition. The individual mask transitions have their
own finite check. No single replay traces all head movements.

The following finite comparisons include empty inputs and stale
cells where applicable. Action totals belong to separate replays.

| Replay | Cases | Actions | Work |
|---|---:|---:|---:|
| [Forks](urm-fork-step-audit.py) | 96,768 | 3,592,704 | 7,555,584 |
| Single turns | 15,120 | 138,960 | 324,720 |
| Ordered prepends | 89,280 | 1,486,080 | 3,447,360 |
| [Comparisons](urm-drain-step-audit.py) | 11,907 | 669,627 | 1,143,171 |
| Three-head cleanups | 29,791 | 371,907 | 936,975 |
| [Six-head fields](urm-needle-audit.py) | 36,792 | 763,388 | 1,731,084 |
| [Generated tests](urm-emit-audit.py) | 69,905 | 9,488,450 | 22,136,610 |

There were 3,906 padded comparisons and 3,906 with right suffixes.
The 26 named sessions used 12,112 core comparisons and 22 walk
cleanups. That replay retained the previous filter. The field
check used 18,396 reuse pairs, including 9,198 with stale cells.

The generated test accepted 1,555 mask quadruples through width
four. The replay counted 3,299,520 written bits and 1,374,800
gates. A separate check made 12,288 calls on 4,096 cached pairs.
[Staging](urm-emit-stage-audit.py) restored 9,298 words on
4,369 full and 280 padded pairs. The [producer replay](urm-emit-tree-audit.py)
checked 13 inputs with 129 nodes. The four joins made 215 pair
calls in exactly the order given by the two child tables.
Compatibility accepted 79 and rejected 136. The component used
107,748 units. The 27,271 proposal visits gave a lower bound
of 490,723 gates using just the five gates per slot and the
three final conjunctions. The producer, trial generator and
assembly oracle are shared with the earlier checks.

The [capacity replay](urm-room-audit.py) checked every transition
of 15,240 short selections, 396,548 transitions in all. Its larger
runs used grouped selections. The 22 acceptances gave 62 solves
and 6,056 blocks. Including each initial boundary gave 6,118
checks, each against its own bound. The largest observed file
size was 10,681 cells and the largest bound was 10,703. The
62 answers were checked separately. Four rejections made no calls.

The [delivery replay](urm-delivery-audit.py) checked every
word through eight bits in both tape and bus mode, 1,022
transfers. On 18 named sessions the 108 channels cost
473,926,546,838 against 2,911,729,597,428. It checked the
bit scanner on 96 channels. For the 12 words longer than
96 bits it streamed the logical addresses and accounted for
unary lengths without expanding the commands.

The [raw reader replay](urm-raw-audit.py) checked 57,232
transitions across 7,154 adjacent field reads, including
4,722 padded positions. It tested 10,108 selector cases,
4,850 with several hits. It compared each register and
output with the integer interpreter in 630 arbitrary solves
and eight assembled solves on four trees. The arbitrary
programs included 210 short code tapes and 159 short banks.

The [index replay](urm-raw-index-audit.py) checked 9,362 mask
stages, 5,461 subtractions, 10,922 additions, 15,240 batches
on stale free cells and 10,394 conditioning passes. On nine
named inputs, four of the 26 sessions rejected and 22 made
eleven round trips against direct enumeration. Six round
trips used strict restrictions and one had a negative optimum.
All 40 probe counts agreed. Renewing the timer and releasing
the temporary bank together with the copy and replay cost
22,872 against 35,328 reserved. The extra routing allowance
was 855,326,966 against nine times the paid counter of
1,494,251,170.

The [physical selector replay](urm-spindle-pick-audit.py)
checked 15,240 cases including 3,844 padded, 5,080 multi-hit
and 2,794 successful zero-width selections. With $j$ rows of
width $d$, $w$ retained bits and $p$ padded positions, it
observed $25jd+7w+9j+3-9p$ operations. This equality is a
finite check. The Lean draft gives the upper bound. Repeating
the program and index tests with physical selection gave
the following sums over program fields and complete passes.

| Sample | Evaluations | Passes | Work | Bound |
|---|---:|---:|---:|---:|
| Arbitrary programs | 630 | 10,710 | 6,998,103 | 9,785,160 |
| Four assembled trees | 8 | 3,236 | 70,323,970 | 91,092,324 |
| Named sessions including probes | 62 | 30,404 | 581,230,876 | 753,180,032 |

The last row includes 6,056 blocks and 1,079,952 offered rows.
The replays share assembly, arithmetic and reference routines.
These checks provide finite evidence only.

The [fork replay](urm-spindle-split-audit.py) exercised all
sixteen Boolean maps on 8,176 stale-head cases. The 64,897
splits included 4,568 padded bits. On the named sessions a
separate replay counted 282,269 forks and 16,126 splits.
The [file replay](urm-spindle-register-audit.py) used two
captures on each of 5,054 small files. Across the three
samples above it checked 9,290 block boundaries including the
initial states, and 700 final writes. It preloaded the free
sides, counting those cells in the initial footprint.

The [stepped selector](urm-spindle-control-audit.py) agreed
with two successive captures on each of 7,620 files, including
all live and free sides and the charges. For $k$ rows of width
$a$, source length $s$ and hit indicator $h$, the replay
observed $4k+3ka+\min(s,ka)+ha+3$ transitions.

| Selector sample | Passes | Transitions | Charge |
|---|---:|---:|---:|
| Paired captures | 15,240 | 396,548 | 1,666,980 |
| Arbitrary and assembled evaluations | 13,946 | 12,131,321 | 73,230,319 |
| Named sessions | 30,404 | 92,266,812 | 559,022,532 |

Of the named passes, 30,280 reused a file after its first
lookup. Their selector charges are already in the reader sum.
The following totals cover all 26 named sessions.

| First counter | Units |
|---|---:|
| Program reads and selections | 581,230,876 |
| Opening copies | 22,548 |
| Ordered writes | 1,141,796 |
| Step marks and stops | 30,342 |
| Program rewind | 6,506,882 |
| Register release | 336,254 |
| Evaluation subtotal | 589,268,698 |
| Bank load, renewal allowance and release | 22,872 |
| Screening | 18,976 |
| Marker allowance | 2,986 |
| Disabled outputs | 984 |
| Session total | 589,314,516 |

The second counter used 12,408,586 in the evaluations, 9,998
for targets and 13,200 at probe outputs. Its total of 12,431,784
fit the summed local bound of 30,389,302. It includes 12,174
register tests, 345,464 for displaced cells, 80,344 for the
bypass and 3,834,400 for 12,112 switches.

The [decision replay](urm-decision-audit.py) checked 13,454
paired passes with independent lengths through four in all
seven decision and switch settings and both initial carries. There were 4,340
short right words and 4,340 with suffixes. Separate tests
included 889 marker moves, 120 with padding, 9,362 mask
updates, 5,461 subtractions with 127 equal pairs and 10,922
masked additions with 2,667 carries out.

On the named sessions, the 231 decision forks cost 10,125,
the 220 paired passes cost 9,808 including 1,752 gates and
the 40 marker moves cost 2,136. Including other control and
cleanup gave 23,306. Each session satisfied the appropriate
formula and all three inequalities. The four rejections used
zero decision work. With stepped selectors the trace totals were

| Phase | Transitions | Work excluding transition units |
|---|---:|---:|
| Production with separate account | 26 | 0 |
| Delivery | 26 | 482,949,861,844 |
| Check including the first solve if accepted | 26 | 154,825,063 |
| Decisions | 40 | 446,943,876 |
| Walk stops | 22 | 667 |
| Total | 140 | 483,551,631,450 |

The final three work entries before the total sum to 601,769,606,
the sum of all three counters. The audit shares the assembler,
probe arithmetic and reference answers. Long transfers still
use logical addresses.

The [product replay](urm-mill-audit.py) generated the 14 roots
and 749 command occurrences. All 16,129 products through six
bits on each input agreed with integer arithmetic modulo the
output range. These included 10,668 unequal widths, 253 empty
operand cases and 12,525 overflows. The test checked occupancy
at every action with stale cells, retaining scratch across calls.

| Sample | Products | Dispatches | Gates | Actions including dispatch | Product work | Core work |
|---|---:|---:|---:|---:|---:|---:|
| Independent widths | 16,129 | 1,475,711 | 4,533,804 | 10,447,414 | 16,779,460 | — |
| Arbitrary and assembled programs | 2,534 | 1,225,036 | 5,526,026 | 11,168,266 | 17,700,912 | 24,854,628 |
| Named sessions | 6,056 | 2,883,016 | 12,602,656 | 25,724,016 | 40,835,632 | 59,129,456 |

Product work is included in core work. The enclosing tests compared
both outputs against the older serial arithmetic before checking the
registers against the integer interpreter. The named runs shared the
producer, file operations, decision logic and enumeration oracle.
They used the grouped selector. The 22 acceptances made 62 solves
including 40 probes. Four rejections issued no core calls.

The [combined replay](urm-shuttle-audit.py) visited all 1,070
paired control occurrences, counting destination labels. It
checked the following cases against integers at independent
widths, with stale cells and a space check at each paired action.

| Sample | Cases | Actions | Work |
|---|---:|---:|---:|
| Paired words, widths 0 through 4 | 23,064 | 848,160 | 1,406,400 |
| Four-head scans, widths 0 through 3 | 3,375 | 251,745 | 383,997 |
| Filters on five score and field width combinations | 3,232 | 162,464 in scans | 1,098,016 overall |

There were 7,440 padded pairs and 7,440 leaving a suffix.
The four-head tests included 2,436 padded reads, 582 trailing
suffixes and 225 empty selectors. The filters covered 5,792
fields, 1,616 absent cells, 1,176 live unequal scores and
240 sums exceeding the accumulator range.

In the same 26 named sessions the combined replay stepped
30,404 selections in 92,266,812 transitions. It checked the
order of solves and filters, the four rejections and all 11
rank and unrank round trips. The file interpreter, producer
and enumeration oracle are shared. Long transfers use logical
addresses. The action counts below are included in the charges.

| Paired passes | Calls | Paired actions |
|---|---:|---:|
| Cores in 6,056 blocks | 60,560 | 4,491,640 |
| Whole-cell switches | 12,112 | 2,041,376 |
| Mask and index changes | 220 | 5,456 |
| Comparisons and fields in 40 filters | 208 | 9,384 |
| Total | 73,100 | 6,547,856 |

The filters read 128 fields. Six cells were absent and four
had lower scores. The 62 solves and 40 filters contributed
$59{,}129{,}456+27{,}472=59{,}156{,}928$. Adding this to
483,551,631,450 gives 483,610,788,378 before the 140 outer
transitions and separate allowances.

The [controller replay](urm-ribbon-audit.py) tested 1,890
setups with edge counts through 129 and precision through
64. The 1,365 rejections produced the expected disabled words.
It also checked 3,577 adjacent field pairs, 5,050 selector
lists including 2,330 with repeated hits and 21,731 bank
updates against the old conditioning routine. In 1,050
arbitrary solves it compared each register and final cell
with the integer interpreter. There were 420 short programs,
158 short banks and 210 program suffixes. The loop charge was
13,044,115 against 36,422,400 allowed.

On four assembled trees three rejections bypassed recovery.
Fourteen walks checked 38 solves, 24 probes, 4,712 blocks and
4,750 storage boundaries. All seven rank/unrank round trips
agreed with sorted optimum families. The loops used 540,464,634
against 1,426,671,104 allowed and the bank passes used 12,248
against 26,624. The audit shares assembly, extent recovery,
switches, arithmetic and mask routines with the earlier checks.
These finite comparisons cannot verify a Lean proof.

The [frame audit](urm-frame-audit.py) checked all 511 words of
length at most eight, two adjacent frames on each of 335 bounded
dimension choices through $b=4$, seven larger cases through
$b=37$ and fourteen further halving inputs. On thirteen trees
with 129 nodes it recorded 2,042 raw pops, 2,042 script reads,
4,328 child transfers and 81,990 probes including 59 hits.
The 4,411,997 bits induced 8,823,994 accesses. Reader work
123,887,079, generation through readback 6,555,257,559 and
slot renewal 2,497,373 sum to 6,681,642,011 against the summed
allowance 325,120,447,805. Equal transfers were cached and
charged on every occurrence. The check shares the producer
and compares against its previous readers and probes.

The [extent audit](urm-extent-audit.py) checked 8,191 words
through twelve bits for $n=m=0$, 595 exact lengths and both
one-bit neighbours of each. Thirteen assembled programs had
2,535,957 bits and 3,099 instructions. The recovery cost was
50,690,289 against 98,902,362. On the four serial test trees
the restored code and returned marks drove 68 walks, 196 solves
and 27,168 blocks with 34 round trips. Recovery cost 35,845,712
and the block clocks cost 136,036. Edge splits cost 964 and
decision pops with end tests cost 452, giving 35,983,164 in
total. This replay passes the returned clock, program and
original bank on to the next evaluation and uses the earlier
serial arithmetic and family oracle.

The [memory replay](urm-memory-audit.py) tested every initial word
of up to four bits and every valid sequence of up to three accesses,
including either data bit on reads. The 87,495 cases contained
256,072 accesses. A further 600 traces of length 64 stressed
repeated and end addresses. All final memories, answer sequences
and costs agreed with the direct array model and formula.

The [arithmetic replay](urm-serial-audit.py) used the previous
cursor and switch code. Against integer operations it compared
3,969 products at widths zero through five and 21,824 complete
cell pairs, including 5,456 pairs with both cells disabled and
734 wrapped live ties. In 525 arbitrary runs it checked both
alternatives, all 1,575 register writes and every final answer.
There were 210 short programs and 158 short banks. The new
arithmetic cost 22,957,200 units. Eight assembled solves on
four trees checked another 644 blocks and cost 10,371,492
additional units. The optimum and every size field agreed with
direct enumeration.

The [serial index replay](urm-serial-index-audit.py) retained
trailing bits in 21,731 bank changes and 5,616 field scans.
It compared 16,848 scalar probes with integer sums. On 2,400
arbitrary walks it checked 10,800 decisions with 954 rank
carries against an indexed reference. The four assembled trees
gave 34 round trips against sorted families, including a required
negative edge. Across 68 walks there were 196 solves and 128
conditioned probes. Of these probes four were infeasible and
twelve returned a lower optimum. The 27,168 arithmetic blocks,
128 bank changes, filters and decisions added respectively
469,276,224, 24,592, 91,056 and 65,464 units, totaling
469,457,336. These Python replays reuse the assembler and
the program checks above. Lean remains **UNVERIFIED**.

The [forward replay](urm-forward-audit.py) exhausted 37,477
small sweep cases, including 18,061 with multiple selectors set.
It checked 38,864 offset sequences with 21,826 wraps and 43,690
switches at widths zero through seven. Its serial interpreter
matched 1,764 register writes and 588 final cells, including
84 short program and 63 short bank cases compared with explicit
padding. The 19,992 switches cost 5,119,716 beyond their 839,958
gates. Including that traffic, the evaluation additions were
6,746,418 plus 21,420 for 252 bank changes. This replay shares
the list interpreter's arithmetic. A separate batched check
replaced only the sweeps. Across six trees it charged 23,864,868,230
extra operations for 3,341,508,680 bits and 94,861,494 selectors.
A further 450 arbitrary tapes cost 17,877,000 extra. These last
two figures exclude the serial switches.

The [marker replay](urm-pulse-audit.py) checked 6,141 complete
guard cases and 4,072 short ones. On 7,980 arbitrary walks
there were 33,744 decisions, 1,252 rank carries and 752 equality
branches. Marker, patch and target charges were 4,292,608 against
4,382,592 reserved. Four programs shared the routed probes with
the reference. All 1,064 round trips agreed with sorted literal
families. The 5,848 decisions cost 249,944 against 261,640 reserved.
The difference in both checks is $4m$ per unrank walk.

The [dispatch comparison](urm-dispatch-audit.py) included
3,891 short frames, 3,009 wrapped registers and 112 overruns
among 10,578 cases. On the 13 producer trees in gap order,
2,042 raw and 2,042 description reads and 4,328 child reads
cost 749,012 including both controllers. The empty-right check
still needed two left reads. The [serial comparison](urm-counter-tape-audit.py)
checked 47,050 cases and 56,034 table additions with 2,102,730
gates and 11,494,536 extra operations. The [width replay](urm-width-bank-audit.py)
tested 1,950 literals including 964 with a positive residual
quotient. On 952 bounded rows the unshared cost was 615,014
against 2,487,342 allowed. In the combined replay the 81,990
insertion probes raised the number of width initializations
to 90,402. Charging each use of a cached trace gave 47,166,729
for generation and 944,836,600 beyond the adder gates for
4,344,026 additions. Including selection and ports gives
992,752,341 extra operations. These tests reuse the producer
or table routines and are separate from Lean verification.

The [projection tests](urm-projection-audit.py) compared both
images on 31,183 restrictions and the sign on 3,511 small and 180
boundary cases. Substituting only the sign on 1,140 reached scans
preserved 152,043 description bits. There were 38 negative emissions.
[Matching and score checks](urm-matching-audit.py) covered four
forget guards, 77,920 edge guards and 46,526 score preparations.
The [counter replay](urm-reindex-audit.py) tested 9,096 targets.
Four counts required the extra bit. In 226 forget cases the
inactive slot changed live indices while preserving their distinct
count.

The [compression audit](urm-compression-audit.py) ran 401 small
and 48 wider cases. An independent adjacency map predicted every
command field on 1,283 removals and 1,055 idle rounds. The test
compared every mask and port with integer substitution after each
round, then checked the live forest by separate contraction. It
included 47 degree-two ties, 26 choices decided by the low score bit
and 12 live ports redirected more than once.
The [column audit](urm-gather-audit.py) checked 1,110 small mask
triples and 36 boundary cases against direct indexing, including
all inactive bag fields, every length and the zero suffixes.
All 1,146 pairs of low length words reproduced the two tags and
their predicted gate counts. The tests include synthetic data
beyond the reached states.

The [code tests](urm-code-audit.py) checked 2,120 rows over 62
combinations of masks and widths plus nine final carries at
maximum digits. In 21,294 bank and suffix cases, all 156,366
bits each way agreed with the fixed widths and every suffix
survived. The 567 stream cases included repeated records,
empty lists and all suffixes through length five. All 1,323
combinations with keep patterns preserved the suffix and copied
the expected bits. A separate wire test covered 7,936 vectors
over 81 mask and width combinations, including 6,411 vectors
outside the digit alphabet. It accepted the expected 315 fixed
points. On 638 further vectors, 462 with nonzero padding,
the rank tests agreed with the live-word oracle. All 66,641
child tests agreed, including 58,133 with conflicting masks.
Six child record fixtures and 63 suffixes gave 378 fetches,
567 rows and 9,639 bits each way. With one slot and no occurrences
the 64 possible child payloads and 4,096 pairs gave 6,496 proposals
and 12,992 output bits. The counter bank used 108,640 bits each
way. The cost identities held on all 4,160
inputs, including 4,088 with out-of-range ranks.
In 311 groups the tests compared all 12,447 proposals with the product and
the passing codes with independent gaps and merged orders.
The raw tape and stack used 271,841 and 1,970 bits each way.
The 604 child rows added 7,401 bits and the 12,758 counter
phases added 390,437 bits each way, giving 671,649 reads and
as many writes. The combined raw and stack length peaked at
351 bits. Admission cost 38,909,158 gates and the two loops
inspected 38,394 control bits.
A synthetic join below a shared label admitted
all thirteen weak merges of two ordered pairs, in a different
order from the recursive insertion reference. The [combined replay](urm-trial-audit.py)
tested 38,541 proposals in 140 insertion and 215 join groups.
Each run wrote and read 964,659 raw and 10,453 filtered bits.
These include 40,178 raw and 732 filtered padding words.
The 355 fetches covered 570 child rows and added 3,050 bits
for insertions and 11,376 for joins each way. The 38,896 bank
loads added 1,352,374 bits each way. The code loops and untagged
records therefore used 2,341,912 bits each way. The bank held
at most 36 bits. The temporary record peaked at 26 bits alone
and 209 together with the admitted stack.
There were 178 empty admission lists. Each order used 38,896
phase tests, 38,896 raw markers, 38,541 admission decisions
and 816 compact markers, totaling 117,149 control observations.

The [table scan audit](urm-table-scan-audit.py) tried all suffixes
through length five on empty, repeated and mixed-size tables,
including the case $b=0$. All 3,213 scans recovered the expected
5,481 rows and suffixes. Every intermediate reversal and restored
table matched. The two passes moved 352,296 bits each way and
tested 17,388 markers and 55,188 tag bits. The staged reference
used half these counts. The word loops added 290,682 carry
tests for a total of 363,258 decisions. Their 665,280 tag gates
and 9,211,860 length gates give 9,877,140 gates.
For each of 1,008 pairs
with suffixes, two consecutive reads found the correct boundary.
The nested join traversal also matched the predicted totals for
markers, transfers, decisions and gates. The 252 empty left
tables triggered no right scan. There were 441 scans of empty
right tables. The 23,058
individual insertions had 17,136 hits. Reads, prefix writes,
decisions, comparison gates and preservation of the suffix agreed
with the costs up to the first hit or stop. The 370 stack examples
include empty input, zero slots and all lists through length five
on three one-slot rows. The combined length of the two lists never
increased at 2,026 boundaries, with 748 strict decreases.
The separate query loop agreed with the comparator and returned the
original query on all 16,129 ordered pairs of bit strings up to
length six. The 71,508 paired positions took 143,016 reads,
143,016 writes and 262,911 end tests.

The single-pass probes covered every fixed bit pattern at
$(b,u,v,k)=(0,0,0,0),(0,1,0,0),(0,0,1,7),(1,0,0,6)$.
This includes fields with impossible endpoints. Each probe began
above three saved bits and used one of three suffixes. The 76,218
cases included 582 hits and 762 cases with no fixed bits. The
query, saved bits, suffix and comparison result agreed throughout.
Before popping table scratch the probes used 392,580 pairs,
861,378 comparison gates, 1,567,539 reads, 1,567,539 writes and
2,185,992 tests. The 25,533 cases with bounded dimensions used
5,285,730 width gates. The 50,685 oversized cases retained
the general reader. A separate grid included every bounded pair
of tag lengths for $0\le b\le8$, each with a nonempty suffix.
The 2,061 cases used 22,654,270 width gates. Nine attained
$K_b$ and exactly the 117 with $v=3b$ attained $\rho_b$.
One generation of both tags per grid point used 1,264,720 gates
and 42,894 decisions. The writer preserved the fixed bits and suffix.
At zero capacity a further 1,022 cases used the general field width
for first dimensions from zero through 510 and two suffixes.
The 370 stack examples used 1,418,440 width gates on 1,852 probes.
Their 1,656 collection keys used 153,310 gates and 7,688 tests
for output tags.

The raw reader also covered every fixed bit pattern at $b=0,1$
with $u=v=0$ across three suffixes, giving 195 cases. On the
grid it used 1,145,100 tag gates plus 22,654,270 length gates,
giving 23,799,370 gates and 467,165 carry tests. Exactly nine
pairs reached $\sigma_b$. On the 370 complete stacks it read
48,004 bits and made $48{,}004+1{,}656=49{,}660$ decisions,
including 39,946 carry tests. The tag and length gates numbered
87,520 and 1,263,720 respectively. The scans of the resulting
908 stored rows used 1,487,040 gates and 43,956 carry tests.
The fixed loop also ran on every one- through five-bit initial
word and every tape through six bits. The 3,057 complete and
4,817 truncated cases used 30,686 reads, 38,560 carry tests
and 845,240 gates. In every case the buffer followed by the
suffix reproduced the input.

| Table in each trial replay | Scans | Rows |
|---|---:|---:|
| Insertion | 44 | 140 |
| Forget | 40 | 800 |
| Edge | 24 | 988 |
| Join, left | 4 | 21 |
| Join, right | 21 | 215 |
| Total | 133 | 2,164 |

Each run built 129 tables with 1,983 new keys and 59 hits.
Across 2,171 boundaries per run the combined length fell on the
59 hits and stayed constant on every other pop.
Each probe met the logical space bound after every bit. Table scratch received
4,167,727 bits in array order and 4,169,193 in gap order. Of
79,328 query bits, 77,662 belonged to new keys. Comparison moved
3,627,963 paired bits onto query scratch in array order and
3,628,527 in gap order. The formulas for $F$ and $J$ and the
check eliminating $H$ matched each collection, including the
370 stack examples. In both runs
writes exceeded reads by 79,774 bits, exactly the total stored
length. The bit tables supplied the group inputs. The two passes
tested 4,594 markers, 12,064 dimension bits and 158,402 carries.
This gives $2(85{,}366+2{,}164)=175{,}060$ decisions.
The passes used 85,000 tag gates and 6,451,530 length gates.
The [producer replay](urm-producer-audit.py) checked the row
identity, decision count and gate bounds at each of the 129 subtrees. Over all
13 trees it found $2{,}164+13+21=1{,}983+215$, including
13 root rows and 21 rows stored by right children. The raw stack
uses the older Python score-bit convention, converted before
storing the selection field. Python buffers decoded rows to
present them in forward order and may move suffix bytes internally.

The [writers](urm-stream-audit.py) passed 4,032 suffix tests on
three-group examples, including empty groups and repeated records.
The tape passed 11,592 nested cases with all 63 suffixes through
five bits, varying prefixes and dirty scratch. A direct calculation
of the maximum number of live cells agreed in each case. The
stress case reached 1,029 cells. The return loop passed 13,608
tests covering all 216 ordered shapes through eight nodes with
those suffixes, including the full contents of the returned tape.
A chain and both orientations of a comb with 4,097 nodes each
also passed. The waiting stack recovered three nested blocks in
all 64 size patterns through three rows per block.
For both enumeration orders the composed descriptions matched
the list writer bit for bit on all 13 trees. The direct linker
matched the separate parser and assembler on register operations,
clock, inner gate counts and output. The 18,735 framing tests break down into
258 arity bits, 2,171 raw count bits, 5,723 dimension bits, 6,499
nested length bits and 4,084 action flags. The new reader took
79,328 bits for 2,042 unmarked payloads and tested 75,647 carries.
The 8,670 list pops and 258 return tests brought the description
total to 103,310. The return head reached at most 24 cells.
In both orders the header count was $2(129+2{,}042+2{,}164)$.
Each tree met the traffic bound and the scratch peak across trees
was 211 live cells. The extent computed from the separate parse
matched each tree's peak. The reader's gates and carries matched
the raw stack in every tree in both orders. Across all 2,061 bounded tag pairs, the [separate
reader check](urm-table-scan-audit.py) consumed 507,998 bits with
23,799,370 gates, 42,894 tag tests and 467,165 carries.

| Model charge | Reads | Writes | Control tests |
|---|---:|---:|---:|
| Raw and admitted codes and child records | 989,538 | 989,538 | 78,253 |
| Counter bank and phase tests | 1,352,374 | 1,352,374 | 38,896 |
| Child scans | 170,732 | 170,732 | 175,060 |
| Raw stacks | 81,499 | 81,499 | 83,541 |
| Table insertion, array | 15,829,681 | 15,909,455 | 16,704,858 |
| Table insertion, gap | 15,833,741 | 15,913,515 | 16,709,856 |
| Description framing, payloads and carries | 152,043 | 152,043 | 94,382 |
| List counter tape | 8,670 | 8,670 | 8,670 |
| Return tape | 258 | 258 | 258 |
| Tag generation, all three uses | 0 | 0 | 17,169 |
| Total before waiting operands, array | 18,584,795 | 18,664,569 | 17,201,087 |
| Total before waiting operands, gap | 18,588,855 | 18,668,629 | 17,206,085 |

The two insertion lines give alternatives. The list and return
heads moved 17,340 and 516 steps. Adding these steps to the reads
and writes gives 37,267,220 units of traffic in array order and
37,275,340 in gap order. Four joins saved 21 left operands.
Their 11,785 bits each way and 25 header bits cost a separate
$S_{\rm op}=2(11{,}785)+6(25)=23{,}720$. Traffic, decisions and
this extra charge sum to 54,492,027 in array order and 54,505,145
in gap order.

The [additional writer replay](urm-spool-audit.py) recorded the
successful trial bits and group boundaries from the same Python
producer. Each order reproduced 81,499 raw pile bits across 129
nodes and all 152,043 description bits. It checked the independent
price formula
$$
 5+89D+71E+50G+40K+29S
$$
per tree, with $D$ nodes, $E$ emissions, $G$ nested groups,
$K$ key bits and $S$ seed bits. The totals of these five quantities
were 129, 2,042, 2,164, 79,328 and 63,787. The 1,069,780 reads,
1,303,322 writes, 2,373,102 moves and 541,467 decisions gave
$5{,}287{,}671\le6{,}081{,}785$. Adding that charge gives
59,779,698 and 59,792,816 respectively, before gates. The
replay also checked 4,032 nested cases with suffixes, 27,783
plain reversals, 27,783 marked reversals and 2,646 unary
transfers. Both live tails and dirty cells varied independently.

The [operand tape](urm-operand-audit.py) passed 10,479 nested
examples. Each order reached 9,171 live cells and cost
$4(11{,}785)+2(25)=47{,}190$. The [job replay](urm-job-audit.py)
passed 10,899 small examples. In each order the 2,042 pairs
comprised 17 leaf jobs, 1,994 unary jobs and 31 binary jobs.
The 4,098 words supplied 1,058 loads, 984 skips and 2,056
products. Exactly 59 of the 2,042 insertions caused a competition.
All keys, instruction operands, clock changes and 2,535,957
program bits agreed. The peak for the two stacks together was
381,733 cells.

| Additional work in each order | Reads | Writes | Moves | Tests | Sum |
|---|---:|---:|---:|---:|---:|
| Waiting tape | 11,785 | 11,785 | 23,570 | 50 | 47,190 |
| Job stacks and plain key output | 3,083,954 | 3,163,282 | 6,247,236 | 112,457 | 12,606,929 |

Using actual key lengths and three words per pair gives a job
allowance of 18,399,837. Replace the previous 23,720 in the
writer totals by 47,190 and add the job charge. The resulting
pre-gate sums are 72,410,097 in array order and 72,423,215 in
gap order before linker table access.

The [insertion replay](urm-index-tape-audit.py) passed 2,793
independent insertion cases and 2,800 root queries. They include
strict prefixes, empty keys, repetitions and older tables below
the stop. On the 13 trees the replay processed the paired jobs
in reverse order and compared each probe count, operand and gate
count with a list scan. It checked the extent after every
insertion and the quadratic allowance at every node. All 59
competitions used the operand from the tape. The drains returned
1,983 rows. The separate table and scratch peaks were 204,493
and 204,492 bits.

| New work | Reads | Writes | Moves | Tests | Sum |
|---|---:|---:|---:|---:|---:|
| Table, array | 159,328,675 | 159,327,009 | 318,655,684 | 88,392,883 | 725,704,251 |
| Table, gap | 159,355,731 | 159,354,065 | 318,709,796 | 88,409,379 | 725,828,971 |
| Terminal scan, either | 1,365 | 1,092 | 2,457 | 1,742 | 6,656 |
| Attachment, either | 1,671,432 | 294,520 | 1,965,952 | 162,232 | 4,094,136 |

The table totals include 258 for initialization and 3,762,068
for drains. Each root query hit the first row. The 559 terminal
comparison gates are already in the circuit charge. Adding each
order's table and terminal work gives 798,121,004 and 798,258,842
before gates. These replays share the producer and register routines.

The [attachment replay](urm-attach-audit.py) checked 3,175
synthetic cases with widths 0, 1, 2, 8 and 257, including 590
strictly partial right scans. It checked the residual payloads
and the exact restored bits. On each order of the 13 trees it
matched 1,928 unary groups. The four joins staged 21 right
operands and used 21 left operands for 215 pairs. Peak right
storage was 9,170 bits. All 2,042 job pairs, register events and
program bits agreed with the reference. Including attachment
gives 802,215,140 in array order and 802,352,978 in gap order
before gates.

The [streaming replay](urm-fused-audit.py) consumed one payload
or action at a time on shared header scratch. The oracle parsed
lists and wrote paired jobs. Every pre-drain bank agreed in both
orders, including 669 empty action groups and 59 repeated keys.
The 6,180,188 units before the drain comprised 258 for the code
stops, 325,480 for keys, 12,252 for insertion opcodes and
5,842,198 for 4,098 operand instructions. These charges are
already in the job total. All register events and 2,535,957
program bits agreed. The replay shares the minimizer, unary
dimension reader, bit adder, tag writer, right scan and register
operations. Normalization uses the closed gate formula.

The port reader matched the old buffer on 4,032 cases, including
1,464 truncated inputs, 2,166 with padding and 1,362 with bits
discarded. These categories can overlap. In each order
$152{,}043=258+8{,}670+5{,}723+73{,}605+63{,}787$ counts arity,
header, dimension, row data and seed bits. Thus $S_{\rm ports}$
adds 426,827 to give 802,641,967 in array order and 802,779,805
in gap order before gates.

The [direct table audit](urm-handoff-audit.py) used widths
0, 1, 2 and 9 in 1,600 nested cases with arbitrary trailing
bits. Among 11,200 root probes, 2,744 hit before the last row
and 560 hit a repeated key. For each order of the 13 trees,
the reader popped 1,983 rows and 116 final stops. Thirteen
terminal hits left the last stops unread. These pops took
1,644,996 reads, 155,324 writes, 1,800,320 moves and 161,389
tests. The full drain allowance already covers them.

| Extra operation | Units per order |
|---|---:|
| Load table words into ports | 2,815,856 |
| Restore left words and handle markers | 70,665 |
| Load left ports | 23,520 |
| Load right ports | 270,528 |
| Total | 3,180,569 |

The totals before gates become 805,822,536 in array order and
805,960,374 in gap order. The register and probe traces, clocks,
gate counts and 2,535,957 program bits all agreed. This replay
shares the operand codec, insertion, right scan, root comparison
and producer. It uses parsed groups and a list of jobs. The
separate field replay checks the streams into the job bank.

The [canonical sign replay](urm-projection-audit.py) uses 338
synthetic child pairs with and without an inactive slot. It
compares two enumerators after sorting by code. Both use the
numbered forest scan. One reads the original occurrence mask
and projection gates. The other recounts from the canonical row.
Of 2,450 codes, 1,898 were rejected. The 552 successes included
256 losses of multiple values and 224 negative signs. Counting
within each child pair gave 110 keys reached with both signs.

Only the table insertion costs changed between orders. In 96 insertion groups the array
and gap orders differed. The array replay sorted only the reference
extensions. Python stores trial outputs for that comparison.
The audit cached identical bit transitions and charged each
invocation. After each insertion the cumulative width charge
matched an independent sum over reference prefixes, using
key lengths and first tags. All 2,160 groups emitted at most
one row per visit. The 2,042 pops used 7,894 marker and tag
tests and 75,647 carry tests. Their 40,875 tag gates and
3,081,260 length gates give 3,122,135 raw gates in either order.
The raw, collection and linker writers each used 141,865 gates
and 5,723 carry tests for 2,042 rows. Their 425,595 gates and
17,169 decisions give no extra transfers. The audit checked the
raw and collection charges and the three-use allowance at all
129 subtrees. The outer preparation meter adds the tag writers,
raw and probe arithmetic, 3,122,135 description reader gates and
6,536,530 child scan gates to the group subtotal. Comparison and normalization are charged inside
the producer.

| Order | Probes | Comparison gates | Probe width gates | Outer preparation gates |
|---|---:|---:|---:|---:|
| Array | 81,978 | 7,337,904 | 160,079,575 | 356,563,002 |
| Gap | 81,990 | 7,339,044 | 160,139,055 | 356,622,482 |

Each replay exercised 424 admitted insertions, 800 forgets, 1,976
edge decisions and 37 admitted join codes. All 2,160 groups met
their visit bounds. The 183,277,032 gates comprise 33,935 for
counting the enables, 10,368,854 for advancing the registers,
131,967,490 for admission and 40,906,753 for trials. Admission
included 40,178 disabled targets and 453,368 pairs with at least
one disabled endpoint. The trials included 4,145 gates for the initial masks, 9,588,460 for command generation,
2,397,186 for updates and 11,377,032 for gathering. The formula
and allowance checks covered 66,436 dimension triples. Of 2,813
scans, 26 failed the selected-loss test, clearing nonempty retained
masks. Matching guards discarded 1,673 results. There were 3,457
actual commands and 7,047 idle rounds. Gathering moved 62 of 2,971 retained
occurrences to lower addresses.

The Python reference counts only live tokens and keeps occurrences
in stable descending score order. Recounting live ranks alone
explained 333 differences, ordering alone 157 and both changes 30.
This accounts for all 520 differences in 2,042 emitted rows before
canonicalization. Vertex names, orientations, flags and tie order
were preserved. The ordered canonical rows, decisions, signs,
normalized scripts and 2,535,957 linked bits agreed with the
corresponding reference on the 13 trees in each order. These tests
share canonicalization and register operations and give no kernel evidence.

The [numeric test](urm-class-audit.py) enumerated pairs of strings
of length at most three over free, zero and one. Across 1,600 pairs
it reconstructed 60,640 labelled chains and their visible projections,
including 11,456 steps tying unequal pins. With the two restrictions
fixed, the guards agreed on 60,640 hits and 827,968 misses. All
17,760 signed sums agreed. For each of 60,480 nonempty projections
flipping every label gave a different chain with the same directions.

The [forest replay](urm-forest-audit.py) checked every ordered list
of up to three unordered pairs on three vertices, allowing loops,
both ranks zero and one and both flags. Against stable component
merging, all 14,425 masks and loss flags agreed, including 9,963
losses. The replay used 31,299,193 gates. Another 120 seeded lists
through 19 occurrences used 26,380,456 gates. All prices matched.
Across 13 producer trees the gate replay replaced the cut test at
1,140 reached scans and agreed on every ordered table and all
152,043 temporary description bits. Those scans used 704,464 gates
and rejected 12 times. The Python guard order skips some eagerly
charged scans. The producer test shares trial generation and
canonicalization, and sorts the retained input for the shared
Python contraction routine. It checks neither the full eager bill
nor the Lean proofs.

The [allocation replay](urm-allocation-audit.py) tested 83 trees
at the minimum positive slot count and with two spare slots.
All 15,184 slotted bits from 14,116 tree bits agreed with the
reference. The 2,188 nodes included four joins and 60 fills below
a live slot. Counts matched 5,732 address probes and 319,420 gates.
The replay shares tree normalization, word order and gate routines
with earlier audits. The translator receives no reference slot map.
The audit also checked the input and exponent inequalities.

With labels that can repeat, the [class audit](urm-class-audit.py)
compared guards and signed path tests on 6,185 chains over 225
mask pairs through length three. At $z=-7,0,11$ it checked 18,555
hits, 103,830 misses and 3,021 sums. There were 2,674 repeated
marked paths beyond their first occurrences. Both traversals use
the same merge generator.

The [class audit](urm-class-audit.py) enumerated 127,241 full
merges for 961 pairs of masks through length four. The 10,271
visible paths include the empty path. For each path it tested all
nine pairs of actual and prescribed initial moves with each of
$-1,0,1$, giving 277,317 tests. These use the same mask sizes
as the earlier numerical fiber checks.

The [producer replay](urm-producer-audit.py) read 1,944 bits across
13 trees with 129 nodes and 88 pair records. It regenerated 152,043
bits of temporary descriptions with 669 empty groups. Both readers
preserved their suffixes. It compared 2,042 raw emissions with
the slot model after minimization, including 906 changed payloads.
The producer's 81,990 key tests took 7,339,044 comparison gates.
This excludes the assembler's final lookup. Every ordered table
and all 2,535,957 program bits agreed. The replay shares the
Python normalizer, trial order, scan and compression routines, gate
primitives and linker. It separately checked generated tags against
sorted pairs for vertex counts 0 through 32, 63 through 65 and
127 through 129. These checks give no Lean build evidence.

The [register replay](urm-link-audit.py) checked all pairs of
words through seven bits and boundary cases through 1,024 bits,
including invalid sources. The 45,382 link tests included 297
equal, 10,900 future and 594 out-of-width enabled names. All 297
increments agreed, including 15 overflows outside the assembly
hypotheses. The thirteen fixtures, one with zero instructions,
used 129 nodes, 2,042 actions and 2,143 child groups, including
669 empty groups. Reading all 152,043 description bits left every
appended suffix intact. The binary writer matched all 1,983
stored rows, the sequence of 984 skips, 2,056 products and 59
competitions, and all 2,535,957 program bits. The clock and link
circuits used 40,276,834 logical gates for 3,099 writes and
6,211 operands, including 2,029 nonlocal register reads.
The test uses canonical Python keys as sample payloads. It
shares the transition generator, literal convention, selectors
and basic gates. The raw row producer is outside this check.

The [layout replay](urm-layout-audit.py) checks 21,994 endpoint
comparisons, exhaustive through seven bits and with boundary
values through 256 bits. It also exhausts all endpoint
lists of length zero through three on zero through two vertices.
Of 90 lists, 60 repeat an unordered edge and 45 reverse at least
one endpoint pair. All 22,282,497 assignments of the required,
allowed, two weight and two extra mask bits per pair agreed with
direct sorting, including 10,977,312 guard rejections. The circuit
prices matched for every case. On thirteen trees the 1,052 layouts
also matched, with 118,080 orientation, 439,200 membership and
2,162,708 compaction gates. The two writers reproduced the same
2,535,957 bits across 3,099 instructions and 6,211 pins. The replay
uses the width $\eta$ from the tree size and bag capacity before
assembly. It counted 216,968 edge gates and 3,632,376,626 register
gates, including disabled positions. Both the layout and scaled
selector bounds held on each tree. The
writers share the assembly schedule, transition generator, literal
fields and basic bit helpers. These finite checks give no Lean
verification.

The [canonicalization replay](urm-canonical-bits-audit.py) ran
the gates in parallel across all raw rows of each shape. It used
$b,u\in\{0,1\}$ and $v\in\{0,1,2\}$, then added $(0,2,2)$,
$(1,2,1)$, $(2,0,1)$ and $(2,0,0)$. Two shapes had no rows.
On the other fourteen, all 27,386 outputs agreed with a direct
minimum obtained by sorting endpoint pairs, clearing inactive
ranks, compressing distinct live ranks and minimizing over the
renamings. There were 1,356 distinct representatives and 26,030
changed rows. The $608{,}355{,}442$ logical permutation trials
and the other operations in the formula together used
$158{,}223{,}695{,}636$ logical gates. The counts matched each
shape. In 1,061 separate right folds, 50,705 comparisons used
3,348,919 gates. The stored keys, references and operand pairs
for all 30,501 collisions agreed. The replay shares the previous
writer, comparator and elementary gates. These finite tests do
not check Lean elaboration or kernel acceptance.

[urm-sequential-audit.py](urm-sequential-audit.py) evaluated the
thirteen assembled programs by reading flat lists and using modular
integer arithmetic. All 450,582 intermediate cells and 1,052 outputs
agreed with the wired Python replay. On trees with at most two edges,
110 all-size round trips used 594 conditioned calls without caching
and agreed with sorted literal families. The formulas matched each
pass and walk. Counting each query in a batch separately, the
assembled tests charged 11,052,072,904 reads and 16,240,858 writes
before the optional prefix. The 1,586 prefix tests read 10,608 bits
and rejected 1,560 cases, including 1,458 with a required diagonal.
For 450 further tapes with zero, all-one or seeded random bits,
16,200 intermediate cells and 3,600 answers agreed.

[urm-key-bits-audit.py](urm-key-bits-audit.py) recovered all 17,826
raw rows at bag and private dimensions zero or one and occurrence
counts zero through two. On the same thirteen trees it recovered
the ordered table at each of 129 nodes. The 81,990 insertion tests
and thirteen root tests included 35,857 unequal lengths. They used
7,339,603 gates under the comparison rule. Both replays share the
Python assembler and slot transitions. These are finite checks only.

[urm-assembly-audit.py](urm-assembly-audit.py) ran on the twelve
earlier fixtures and a star split over a nested join. On 129 nodes
it processed 2,042 jobs with 81,990 collection comparisons, 59
competitions and 3,099 instructions. There were 2,372,067 selector
positions in 2,535,957 bits. Counts are summed once per tree.
With inputs reversed, 3,057 instructions changed position relative
to the forward compiler. Matching by node, emission and operation
gave agreement on all 1,983 table references, 450,582 intermediate
cells and 1,052 outputs. With sorted inputs the full root results
agreed with literal enumeration, including 304 feasible answers.
The guard rejected 2,070 added nonedge requirements. In 594 cases
the bank alone would have indicated feasibility. The compilers
share the Python transition generator and the replay uses the
earlier binary evaluator. These are finite comparisons only.

[urm-routing-audit.py](urm-routing-audit.py) used $B=7$ on the
twelve static fixtures. The 3,006 instructions yielded 2,521,512
program bits, counting the output pins. Input widths sum to 253
bits and the routed costs to 203,396,244 gates, once per tree.
The corresponding static circuits at this width had 5,429,584
gates. All 438,678 cell comparisons across 924 queries passed,
including 238,108 disabled cells. All outputs agreed. A separate
check covered all 511 selector strings through length eight.

[urm-routing-index-audit.py](urm-routing-index-audit.py) compared
all 924 answers with literal matching enumeration. For the 264
feasible initial queries it tested every extra mask pair and size,
including a size beyond the range. There were 208,332 direct
counts and 58,688 probes inside 6,532 round trips, repeating
the first edge on nonempty lists. Of all 267,020 probes, 199,438
returned absence and 3,225 had a lower optimum. The test reuses
cached routed answers and prices each use at full gate count.
Both tests share the Python structural compiler and basic gate
routines. These comparisons provide no Lean verification.

[urm-static-audit.py](urm-static-audit.py) generated 12 Boolean
circuits and corresponding register programs, one per tree. The
3,006 instructions included 966 skips, 1,984 products and 56
competitions. The circuits contained 7,615,248 gates in total.
All mask pairs were replayed at zero and signed weights on the empty
graph, all labelled three-vertex graphs, a star and two joins.
All 13,008 node tables matched the sparse evaluator by live key
across 924 queries, including 560 conflicting masks. There were
48 live zero residues. Of 488 live ties, 183 gave zero output.
Literal enumeration matched 1,038 fields at 264 feasible roots
and 660 absent results.

The integer replay scanned 36,926,374 register cells across these
queries. It compared each output with the Boolean circuit and
7,471 intermediate results on the first query of each batch of
at most 64. The cached circuit outputs gave 680 all-size and
size-restricted index round trips, including 72 probes at lower
optima. These checks share the Python slot, branch and signed
gate routines. The Lean drafts remain **UNVERIFIED**.

[urm-score-audit.py](urm-score-audit.py) checked 87,764 ordered
score pairs, exhaustive through eight bits with selected cases up
to 256 bits. It checked 65,530 sums inside the strict magnitude
bound. Across 44 runs on 11 inputs all 396 wire tables agreed by
key with both the modular tables and the signed polynomial tables
reduced at the root modulus. The 3,232 products and 83 competitions
used 10,576,963 gates in this model. There were 53 ties, ten with
zero output residue. Literal matching enumeration agreed on all 89
fields at 35 feasible roots and on nine absent answers. The checks
share the Python key and branch routines.

[urm-gate-audit.py](urm-gate-audit.py) checked the little-endian
wires and operation counts on all 21,845 pairs through seven bits
and on 392 wider examples up to 256 bits. Both carry inputs, all
three score outcomes and the low product bits agreed with integer
arithmetic.

[urm-radix-audit.py](urm-radix-audit.py) uses a mask after each
addition and product. On 163 inputs it compared 9,612 node tables
(200,747 entries, including 18 zero residues) to the signed Python
calculation. It checked 493 feasible initial histograms against
literal families, then checked 2,294 all-size and size-filtered
index round trips. The 10,390 solves included 1,681 infeasible
calls and 426 lower optima during indexing. The modular path
also recomputed 1,833,261 edge, 274,751 forget and 26,917 join
coefficients from the live counts. All agreed, with 29,702
negative projections and 124,331 selected branches. The two
evaluators share branch generation and the slot routines. These are finite
Python checks. Lean remains **UNVERIFIED**.

The companion Python replay implements the signed merge and projection on the same canonical, join-capable tree-decomposition states as the optimizer. It directly compares cardinality histograms, rank/unrank branches, and nonbipartite witnesses against literal induced-perfect-matching enumeration. The independent signed audit checks the tied-cohort equivalence and cancellation separately. The canonical replay verifies 137 cardinality histograms and 113 cardinality unrank queries, plus 32 binary-weight optimal histograms and 62 weighted-optimum unrank queries. The independent signed replay checks 4,241 endpoint graphs and 250 path-order histograms; a separate glue replay checks 120 two-child histograms and 3,913 compatible merged weak orders.

The fixed-slot Python audit keeps multiplicities of all histories by key,
weight, degree and sign. It also enumerates concrete rank cells using
a separate union-find scan, suppression routine and full threshold test.
Both routes share the canonical numbering. All 5,254 node comparisons
passed, including 63 attainable entries with zero polynomial. The 394
roots include conflicting masks and signed objectives.

The history audit uses the least-vacancy schedule. It compares each
individual history with the signed sum of numeric cells inducing it.
All 81,485 histories across 2,571 nodes agreed. There were 128
histories with more than one cell, 57 at joins, and up to 13 cells
per history. All 820 per-matching checks across 175 roots passed.
The separate mask check compared 127,241 full merges with 10,271
visible merges for all 961 pairs of chains of length at most four
marked pinned or free.

The [class audit](urm-class-audit.py) fixes both child cells and one
accepted branch. It compares the parent orders reconstructed by
weaving with direct parent enumeration and restriction. Across 2,604
nodes, all 82,018 accepted cells and 81,706 signed sums agreed. Of
120 groups with multiple cells, 88 were joins. A group contained at
most seven cells. All 832 per-matching membership and mass checks at
175 roots agreed with literal uniqueness. The slot numbering, branch
logic and numeric replay are shared with the other Python models.

The [profile audit](urm-profile-audit.py) checks profile multiplicities
against numeric orders at 2,697 nodes. It uses the slot audit's sets of
exposed and retained ranks and the history audit's restriction routine.
All 84,549 positions in 82,459 histories agreed, including 1,569 repeated
profiles within histories. At 178 roots a separate bridge-subset
recursion agreed for 878 masked matching checks and 356 grouped unsigned
comparisons, with zero weights and signed magnitudes up to $2^{100}$.

The [original-forest audit](urm-original-audit.py) compares the
forced and prescribed lists in order for 841 matchings and compares
their profile counts by length with direct enumeration of 1,170
successful orders. It checks the partition of 988 histories before
collection and 495 additional mask comparisons. This reuses the
profile audit's local branches and the earlier assignment and safety
routines. The separate forest pass uses two tie orders on original
names. Neither pass establishes `ExactLevels`. Lean remains
**UNVERIFIED** for these claims. The PDF was rebuilt on 30 December.

The [terminal cut audit](urm-cut-audit.py) checks 57,264 gluings and
23,591 successful readbacks of individual and combined rows. It tests
the terminal invariant and retained values independently of profile
multiplicities. It gives no additional comparison of signed sums.

The [labelled replay](urm-level-audit.py) reconstructs a full
direction word for each guided profile position, including 999
repetitions of a mask within a fixed input and branch. It recovers
both child orders and all 14,378 paths by restriction. Of the tied
steps, 683 involved two hidden levels and eight involved exactly
one. On 165 inputs it compared 33,174 positions and 2,224 root orders
for 855 matchings with direct enumeration, including 27 rejected
matchings. It uses the earlier Python normalization, profile branch
lists, numeric scan, safety test and table evaluator.

The 660 masked optimum histograms agreed. The indexing pass made
5,068 table probes, including 181 lower optima, and separately
returned zero on 660 requirements containing a nonedge. It compared
1,433 all-size and 1,433 size-restricted rank and unrank round trips
with sorted optimum lists. The decision lists included a repeated
edge whenever the graph had one. These are finite Python checks.

Lean file URMSignedRank.lean verifies the signed Delannoy identity and the available-bridge nonempty-subset identity. The draft proof uses finite lists. Verification of the full signed program and the bit bound is pending. No literature priority or arbitrary binary-weight exact counting claim.
