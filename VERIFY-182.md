# PR #182 · Parallel paths, bicliques and cycles on dyadic cuts

**PARTIAL.** Lean now routes raw lists, selects basis IDs with explicit modular word arithmetic and recovers signed biclique injections using stored modular traversals. The operation bounds cover all branches of the sieve. For unit weights and $p\ge3$ the final binary division returns the number of distinct edge sets. The advertised bit times from raw ordered adjacency lists remain unproved. This PR is **not merge-ready** at the unconditional Lean and PDF bar.

[Paper](preprints/dyadic-rank/paper.pdf) · [LaTeX](preprints/dyadic-rank/paper.tex) · [Proof map](lean/docs/dyadic-rank.md) · [Entry point](lean/MathProofs/DyadicRank.lean) · [Axiom audit](lean/DyadicRankAudit.lean)

## What changed

The incoming head `65db637fd7b0db4589b34b42a8bf7a6ed644e11c` contributed 98 research files. Its sole Lean source, [TaggedBlock.lean](research/c4-hereditary-dyadic-rank/TaggedBlock.lean), proves two semiring regrouping identities. It assumes coverage by tag sets and takes the functions on a tag rectangle as arguments. There was no family under `lean/`, paper in `preprints/` or machine proof of a running time. Merge `3b9c2a2fec7593bea71786e07ea9def9cf08a87e` joined master `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25` and retained the entire incoming packet and the master catalogue and imports. All 84 payloads match the 14 supplied SHA-256 manifests. The packet scripts and hooks were never run. During the successor build, merge `6c35bd439aa44878cf28fc37814cd6b2e7937326` brought in master `066c1491d3c659b209224eda7c928ea11a091087` including PR #172. Merge `6e38ae130ae4b2ebe46dfbba5ed2bbc43adb7c3a` then included master `d6621b1b7d4b7cec9604f5d27c483cf2ab87bdef` with PR #140. The next successor began by merging master `b587f10d13a2a6b209d7b8a7d5fab533466c6459` with PR #184 into `e8b748cdeda9006fdaf4a69e46e4cd0e4500ada3` at `b1871cff7c286fd784995f2ff7ce0d117383b977`. The union of catalogue entries and Lean imports was checked against both parents. During the list-routing successor, merge `72cfaae5f3550bafa4cbd83bbbaac3a46b3170ae` joined master `8f73672eb43ffd53f57d53417920a7250333fcf0` with PR #176 to `463c7564dbe785ea80032decd7a1ed629195cf8a`. Both parents’ catalogue entries and imports were retained.

The first verification tranche at `8d6906f13` closed the original regrouping step. [`occupiedMixedTrace`](lean/MathProofs/DyadicRank/TaggedBlock.lean) specializes the original lemmas to the actual products XB and BY and computes the occupied tag images. The block is represented by $B_{ij}=\beta(a_i,b_j)$. The supplied file remains intact and the library carries its two lemmas without its diagnostic command. [`fourth_trace`](lean/MathProofs/DyadicRank/Fourth.lean) proves the entire fourth-trace decomposition for symmetric rational blocks.

## Exact scope of the main statement

Fix a finite simple undirected host, its given order, $n$ vertices, $m$ edges and $r\ge1$ bounding all rational sibling cut ranks. Fixed patterns and signed integer unary weights with polylogarithmic bit length belong to the proposed bit model. The formal identities allow arbitrary rational weights. The host in Lean is a finite type with decidable equality. The path and copy statements use neighbor sets. The raw discovery and profile statements accept unsorted neighbor lists with repeats. A list covers the type without duplicates. The order splits after $\lfloor S/2\rfloor$ vertices at a node of size $S$. A neighbor set already represents membership, so it carries no list-reading cost.

* `parallel_literal` gives the full weighted homomorphism sum for $p$ paths with independent internal roles. For a simple theta take three paths with at most one single edge. Endpoints may coincide and internal assignments may repeat. `dyadic_eq` counts both orientations and controls the diagonal separately. It also applies to nonsymmetric kernels.
* `rank_cut` identifies zero-extended and rectangular ranks, including empty shores. `path_width` assumes the actual sibling rank promise on both orientations. It proves the bound $\ell H r$ on a length-$\ell$ weighted path at tree depth limit $H=\lceil\log_2 n\rceil$ (zero at $n=0$). The proof includes walks leaving a parent interval. `factor_exists` now follows from deterministic pivot discovery in an explicit order. `coord_bound` and `balanced_eq` bound the dimensions and prove the paired-moment contraction for that choice. No factor oracle is assumed in the counting identity. The contraction uses the pivot factors for its actual path matrices.
* `biclique_literal` on a loopless host proves the signed labeled injection sum for length-two paths. The two endpoints differ, the middle tuple is injective and avoids both endpoints, and each required adjacency is checked. `inj_step` subtracts the possible coincidences with an injective tail, giving a recurrence in place of explicit partition inversion. For symmetric adjacency and a linear order, `biclique_copies` proves the unit-weight total is $2p!$ times the number of pairs $x<y$ with a choice of a $p$-subset of their common neighbors. For $p\ge3$ these choices specify non-induced copies. At $p=2$ the shores can also be exchanged. The integer division for the distinguished shore is now proved. A formal identification with edge sets remains separate.
* `cycles_literal` handles any fixed length $k\ge3$ by testing all departures of a closed walk and alternating over deletions inside host $k$-subsets. Its output is a signed sum over injective labeled tuples. It has $\binom nk2^k$ terms. A separate raw-list theorem below proves the $2k$ orbit conversion. Neither enumerative specification implements the fast research quotient contractions.
* Write $s=\lfloor p/2\rfloor$, $t=p-s$, $e=p-s(3-w)$ and $E=\max(w,e)$. For $p\ge2$, $w\ge2$ and $R\ge1$, `treeCharge_le` bounds the sum of three case-defined charges by $HnR^e$. They are $SR S^{w-2}$ for $S<R$, $S^2R^{w-2}$ for $R\le S<R^s$ and $SR^t(R^s)^{w-2}$ otherwise. `theta_exponent` gives $e=w$ at three paths. Rounding the two variable tile counts gives at most four times this bound for one schedule per split, assuming a charge of $d^w$ per square tile. An implementation with this cost is still missing.

## New results on discovery, reconstruction and profiles

* [Discovery](lean/MathProofs/DyadicRank/Discovery.lean) emits a rank-one term for each first nonzero pivot and continues on the residual. A strict column-span inclusion and rank subadditivity prove a drop of exactly one. The terms sum to the input and their count is the rectangular rank, even for a zero block. The procedure scans entries and may recompute residual expressions. It does not implement a sparse basis search.
* [Application](lean/MathProofs/DyadicRank/Apply.lean) flattens both sibling orientations and singleton diagonals into rank-one patches. Projecting on one source shore and scattering on one destination shore costs two operations per incidence. With this convention application to any vector equals the literal matrix product and costs at most $4n(1+Hr)$ scalar operations for a stored hierarchy. For an $\ell$-edge path replace $r$ by $\ell Hr$. [Tile counts](lean/MathProofs/DyadicRank/Tiles.lean) include both partial dimensions.
* [Small primes](lean/MathProofs/DyadicRank/SmallPrimes.lean) proves a bounded search for $k$ distinct primes excluding divisors of any specified positive $D$. For $q=k+\lceil\log_2 D\rceil$, the limit is $8(q+1)(\lceil\log_2(q+1)\rceil+1)$ by Mathlib's Chebyshev bound. [Signed CRT](lean/MathProofs/DyadicRank/Reconstruction.lean) takes $k=\lceil\log_2(2B+1)\rceil$, reconstructs the least nonnegative residue after a shift by $B$, and subtracts $B$. This works at either endpoint and at $B=0$.
* [Gram certificates](lean/MathProofs/DyadicRank/Gram.lean) prove rank preservation over the rationals and $(AU^\top)\operatorname{adj}(UU^\top)U=\det(UU^\top)A$ when the rows of $U$ span those of $A$. For a $d$ by $d$ integer matrix of entries bounded by $W\ge1$, the determinant and each adjugate entry have magnitude at most $d! W^d$ and are recovered by signed CRT. Polynomial cofactors work even at singular reductions. Primes avoiding a nonzero determinant preserve nonsingularity. For a binary Gram matrix take $W=\max(1,n)$.
* [Register code](lean/MathProofs/DyadicRank/Profiles.lean) proves a reverse sweep by dual numbers, including aliasing and destructive writes. The joint sweep uses at most five ring operations per instruction, plus one final scaling per requested profile. [Compilation](lean/MathProofs/DyadicRank/Enumeration.lean) applies the result to any circuit realizing a square-free monomial sum on dual inputs. A separate reference circuit initializes one total and uses a second temporary, with $1+(h+2)|\mathcal A|$ instructions for $h$ roles and admissible maps $\mathcal A$.
* [Raw outputs](lean/MathProofs/DyadicRank/Raw.lean) give all signed labeled homomorphism or injection totals and every role/vertex profile for arbitrary required pattern edges by the reference circuit and CRT. This finite-set specification uses noncomputable enumeration. With unary weight magnitudes bounded by $2^a$, at most $2+h(\lceil\log_2 n\rceil+a)$ primes suffice. [Bit arithmetic](lean/MathProofs/DyadicRank/Bits.lean) implements addition and multiplication modulo $0<p\le2^b$ in $2(b+1)$ and $4b(b+1)$ full-adder columns. The count excludes shifts, selection, register access, storage and wiring.

## Further results

* [Orbit outputs](lean/MathProofs/DyadicRank/Orbits.lean) prove the unit biclique numerator divided by $2p!$ counts copies with a distinguished two-vertex shore. For cycles of length $k\ge3$ take roles in $\mathbb Z/k\mathbb Z$ with consecutive edges, including the wrap. On a symmetric host an injective tuple has $2k$ distinct presentations under rotation and reversal. Fibers of the orbit map have this cardinality. Thus the raw signed-output routine specialized to unit weights and injections, followed by integer division, counts these orbits. This covers 4, 6, 7 and 8 directly without fast quotient tables.
* [Binary cuts](lean/MathProofs/DyadicRank/Binary.lean) derive binary tags from a basis, bound both occupied type counts by $2^d$ at binary rank $d$, and prove the two-slice Walsh recursion. Its stored-table recurrence has $d2^d$ additions and subtractions. Subtracting the transform of a histogram from its weight sum gives twice the total at odd dot product.
* [Networks](lean/MathProofs/DyadicRank/Networks.lean) evaluates series-parallel expressions over independent interior assignments by products with a diagonal at series joins and entrywise products at parallel joins. Each requested kernel has rank at most $C(1+Hr)^\kappa$ on sibling cuts. Starting with $(C,\kappa)=(1,1)$, series joins take sum and maximum, parallel joins take product and sum. A parallel root contracts its two children, taking both maxima.

## Sparse factors, stored products and signed totals

The [proof map](lean/docs/dyadic-rank.md) lists the new modules. Sections 11–13 of the paper describe the algorithms. All bounds below are for explicit charges on mathematical schedules. Finite sets may use noncomputable enumerations such as `Finset.toList`. In a fixed enumeration the selections are deterministic. A Lean evaluation of the definitions need not realize the sharing or prices.

* **Finding the basis.** The rectangular field scan keeps original row IDs. A rank-sized nonzero minor proves rank cannot rise under integer reduction and that one of the tested primes preserves it. Taking a largest modular row selection gives a rational basis without a supplied rank. Support intersections compute Gram entries. Selecting rows from a Gram matrix preserves the original row span over $\mathbb Q$. The merge tree records all batches and retains a basis for every interval, including rank zero.
* **Integer projection.** For a binary rectangle $B$, the plan returns rows $U$ of size $b$. Put $G=UU^\top$, $W=\max(1,n)$. Signed CRT reconstructs $T=(BU^\top)\operatorname{adj}(G)$ at radius $bW b! W^b$. The proof gives $TU=\det(G)B$ and $\det(G)\ne 0$. Both orientations use this construction. The product $D$ of all final absolute determinants is positive, with $\lceil\log_2 D\rceil\le 2nH^2$. Every prime avoiding $D$ works on every cut. The temporary rank tests may use other primes.
* **Applying the factors.** A stored product of widths $a,b$ has width at most $a+Hb$. The algorithm applies child matrices and their transposes for the two directed sibling lists and pushes each diagonal correction through all descendants. At width at most $R$ on both inputs its scalar charge is at most $nP(H,R)$ where $P(H,R)=2+H[2R(2+H(4R+1))+4R^2+2R]$. This counts ring additions and multiplications with shared projections, transposes and slices. Multiplying transposed paths by scaled transposed adjacency keeps the stored width at most $r+kHr$ for $k$ internal roles. The weighted steps do not pivot on weights.
* **Contraction.** `Hier.raw_parallel` and `Hier.raw_biclique` give the literal sums from the new stored procedure, over the rationals. A group of $j$ paths has at most $R^j$ coordinates even for dependent terms. The traversal directly reconstructs small cross blocks and pairs two moments on large blocks. Its charges include feature formation, pairing, both orientations, accumulator additions and leaves.
* **Signed integer output.** For $p$ parallel paths with $k$ internal roles in total and all integer weights bounded in magnitude by $M$, `Hier.exactRun_eq` reconstructs the integer total at radius $(nM)^{k+2}$. `Hier.total_parallel` embeds that result into the rational specification. `Hier.signed_schedule` proves exactness and a bound on the sum of operation prices over the selected primes for every path count, $w\ge2$, $r\ge1$. There are at most $2+(k+2)(H+\lceil\log_2 M\rceil)$ such primes, with the zero convention. Their search interval follows from the existing prime bound and the new bound on $D$.

For precision, set $m'=\sum_i |N_i|$ counting raw entries, $L(x)=\lceil\log_2 x\rceil+\lceil\log_2 W\rceil+2$, and $R=r+kHr$. The per-residue bound is

$$
\begin{aligned}
 &m'[2r(H+1)+r]+nH[(H+1)L(n)(2r)^w+8L(n+1)r^w]\\
 &\quad +kn[1+Hr+P(H,R)]+n[p+3+H(2(10p+20)R^e+3)].
\end{aligned}
$$

This charges the sparse plan afresh per residue. Each support membership probe costs one, each modular elimination at size $d$ costs $d^w$, and tile products use the same price with rounded dimensions. The traversal allows an additional $d^w$ for tile accumulation. The theorem bounds those prices without proving a field implementation attains them. The bound has the proposed exponents up to logarithms for fixed patterns with polylogarithmic weight bits and $m'=O(m+n)$. Unbounded input repetitions cannot be read in time controlled by distinct edges alone.

## Ordered lists, word counts and the integer sieve

Sections 14–15 extend the checked results. The following distinctions matter for the time claim.

* **Dictionary construction.** On vertex type `Fin n`, the order may be any permutation. The algorithm filters and deduplicates each row using binary tries on the original IDs. It builds source dictionaries on both orientations of every sibling pair. With $H=\lceil\log_2 n\rceil$ it uses at most $A=H[(n+m')(3(H+1)+1)+n(H+2)+3n]$ logical construction steps. An overlap of rows $i,j$ takes $(2+d_i)(H+1)$ positions including the two row lookups, where $d_i$ is the filtered length. Each position allows one adder column. `Route.trace_le` bounds the logical bits with a record of $2+H+3\lceil\log_2(A+1)\rceil$ bits, plus the column allowance on probes. It uses the sparse schedule at exponent two as an upper bound on lookup counts. It assumes no rank algorithm at exponent two.
* **Modular selection.** A prime trial on $d$ candidates uses words of $b$ bits for residues and $k$ magnitude bits for input cells. Write $P=4(b+1)b$ and $G=4(b+1)k+b+(2b+1)P+2P+2(b+1)$. The upper bound is $d^3G$ columns including the zero-test allowance. The negated reciprocal is shared by all updates in one pivot. Every trial runs on the original candidate IDs, even when reduction lowers rank. `Route.order_selection` composes the dictionary overlap values with these trials and bounds their arithmetic by $G$ times the first line of the displayed bound at $w=3$. Here $k=\lceil\log_2(W+1)\rceil$, and $b$ is the ceiling log of the prime search limit at $(n+1)L(n)$. The separate word product with accumulation costs at most $d^3(P+2(b+1))$ arithmetic columns for all three dimensions at most $d$.
* **Bicliques.** At every leaf reconstruct over the integers using the masked endpoint theorem, then subtract coincidences. With $M\ge1$, $M'=M^{2^p}$ bounds all merged weights. For $a$ surviving paths the radius is $(nM')^{2+a}$. With $B$ the per-residue bound above at $k=p$, `Sieve.all_calls` bounds the entire operation price by $p![2+(p+2)(H+\lceil\log_2 M'\rceil)]B+p!\,p(p^2 n+p+1)$. This counts repeated calls separately. The last term accounts for role multiplications and integer combination operations. Every recursive result and each partial sum of merged branches has magnitude at most $p!(nM'+1)^{2+p}$. For the unit numerator the input length $1+H(2+p)$ suffices. Division by $2p!$ costs that many times $1+\lceil\log_2(2p!)\rceil$ adder columns. `Sieve.finish_spec` proves the zero remainder and quotient. Edge sets are represented by the two directed arcs of every selected edge. The two vertices of degree at least three identify the hubs.

## Reverse storage and four-cycle correction

* `Hier.dual_count` lifts the weight-independent field factors at a prime avoiding the common determinant product. Substituting arbitrary dual weights gives the literal parallel kernel sum with the original width bound. `Tape.storage` and `Tape.stacked_conditioned` implement the reverse pass on an explicit stack with one frame per instruction and at most two saved scalar values per frame. They apply to any supplied program meeting the dual-number specification. This leaves the efficient program construction open.
* `Four.corrected` equates $(\mathrm{tr}(A^4)-2\sum_v d_v^2+\sum_v d_v)/8$ to `Necklace.count 4 N` for symmetric loopless lists, where degrees count distinct neighbors. The two equality events on opposite vertices each contribute the squared-degree sum. Their intersection contributes the degree sum. The formula applies to the rational adjacency trace decomposed in `DyadicCycleCount.fourth_trace`.

* `Binary.early_spec` proves that a binary scan can stop on the first pivot beyond a specified limit, preserving the exact row IDs whenever it finishes. At a split of size $S>1$ use $\lfloor\log_2 S^2\rfloor$ as the pivot limit. The returned basis fits the table budget $2^{d_S}\le S^2$ or the algorithm falls back to a cubic charge and stops descending. Otherwise `Binary.prune_step` chooses the smaller of $S2^{d_S}$ and $m_S q+S q^2$ with $m_S$ counting directed internal incidences and $q$ the smaller occupied count, clamped to one. `Binary.prune_le` bounds the correction prices by $Hn2^d$ under a binary sibling rank bound $d$. This excludes finding the tags, measuring occupancies and implementing the selected corrections.

## Remaining proof obligations

The front claim in [parallel paths](research/rational-parallel-path-homs/PROOF.md) is deterministic $\widetilde O(mr+nr^E)$ bit time for fixed $p\ge3$, including true $K_{2,p}$ injections, signed/list weights and role profiles. For theta this is $\widetilde O(mr+nr^w)$. Here $w\in[2,3]$ must be a realizable uniform exact square multiplication exponent for the required fields, allowing any stipulated exponent slack. To obtain this conclusion all of the following are still needed.

1. Realize the routed tries, candidate lists and stored factors in shared addressable memory. Prove allocation, interning, enumeration, slicing, scattering and data movement costs. Connect the logical trace to the actual storage and control instructions. Supply uniform rank, determinant, adjugate and square-product algorithms at the stipulated exponent, including singular characteristics. The word proofs here cover selection and product arithmetic at exponent three. They leave fast elimination, adjugates and the full tiled program open.
2. Compose bit costs for prime search and testing, integer factors, the exclusion product, all table conversions and field operations, CRT and output conversion. The adder model excludes shifts, wiring, word selection and control. Charge shared work once in an actual program and prove the end-to-end bit bound.
3. Realize the complete sieve price in bits, including implementation of bounded signed accumulators and merged weights, the one-path contractions and all modular leaf costs. The final constant-divisor routine counts arithmetic columns. Its control and data movement also need accounting.
4. Compile the stored operations to a weight-independent trace with the needed dual-number semantics, sharing and size. Implement the stack, register accesses and field-to-integer reconstruction with explicit bit and address costs. Prove the bit bound for all role-conditioned outputs. The factors now come from the host alone, but the existing verified profile compiler may still enumerate $n^h$ assignments.

The other packets add distinct claims. In this table $\Delta$ is maximum degree and all displayed times suppress logarithmic factors. These are obligations in addition to the relevant common steps above.

| Packet | Further claims still outside Lean |
|---|---|
| [Binary C₄](research/c4-hereditary-dyadic-rank/PROOF.md) and [occupied types](research/c4-hereditary-dyadic-rank/occupied-types/PROOF.md) | Implement sparse binary tag discovery and assemble the recursive trace whose corrected value is now verified. Implement histogram construction, storage and sparse interning. Prove the discovery, cutoff and evaluation costs for the choice among $S^3,S2^{d_S},m_S q+S q^2$ where $q$ is the smaller occupied count. The global $m+n2^d$ bound uses binary rank, distinct from rational $r$. |
| [One-sided injections](research/c4-hereditary-dyadic-rank/injective-c6/PROOF.md) and [signed rational expansion](research/hierarchical-rational-rank-c6/PROOF.md) | General fixed-pattern injection recursion via one-shore types, unary filters and disjoint images in $m+nQ^{|E(P)|}$ with maximum smaller type count $Q$. The alternate signed expansion needs determinant-scaled coefficients, exact divisions, and polynomial bit bounds multiplying the input and $nr^{|E(P)|}$ terms. |
| [C₆ products](research/hierarchical-exact-c6-products/PROOF.md) and [fast Gram](research/hierarchical-c6-fast-gram/PROOF.md) | Certify the 10 loopless quotient types, their coefficients and correction formulas, scaled products, edge overlaps and agreement with the normalized cycle routine. Derive $mr+nr^3$ and $mr+nr^w$ bit costs from the new selection, projection and product results, including the common implementation obligations. |
| [Boundary tensors and C₇](research/rational-boundary-tensors-c7/PROOF.md) | Ancestor-coordinate tables and elimination width $\kappa(P)$ for $mr+nr^w+nr^{\kappa(P)}$, partition inversion for arbitrary patterns, and the 12 C₇ shapes, edge lookups, diagonal formulas and agreement with the normalized cycle routine for $mr+nr^w$. |
| [C₈](research/rational-cut-rank-c8/PROOF.md) | Formal census and coefficients for 35 shapes, 29 with boundary at most four and elimination width at most five, six requiring separate identities and fast paired products. Prove agreement with the normalized cycle routine and $mr+nr^{w+2}$. |
| [Block homomorphisms](research/rational-block-homs/PROOF.md) | Articulation messages, weighted bridge and cycle kernels, maximum block exponent and simultaneous rooted counts for cactus and one-sum patterns in $mr+nr^w$ for cacti. Injective quotients may cease to be cacti. |
| [Certified series-parallel](research/rational-cut-certified-sp/PROOF.md) | Zero-error rank certificates, delayed projection and coarsened arithmetic in expected $m\min(r,\max(1,\Delta))+nr^{w-1}$. Realize the proved width recursion in a coarsened stored hierarchy and prove the replacement $nr^{\kappa(w-1)}$. |
| [Hybrid](research/raw-cut-rank-hybrid-gram/PROOF.md) and [rectangular Gram](research/raw-cut-rank-rectangular-gram/PROOF.md) | Light/heavy postings, verified fresh-prime pivots, success probabilities and expected cost with sparse multiplier $\min(\max(1,\Delta),r^{(w-1)/2})$. The rectangular variant assumes a realizable exponent $\beta$ for shape $(1,k,1)$, $k\ge1$, and needs sparse rank exponent $(\beta-k)/2+\epsilon$ and additive exponent $\beta-1+\epsilon$, including partial tiles. |
| [One-sided Gram](research/rational-cut-one-sided-gram/PROOF.md) | Prove support aggregation and cached merges, exact selection and expected $m+nr^{w-1}+\sum_v T_v$ with the stated posting costs. Verify the connected twin-free family and $21/16$ versus $221/140$ for the specified prior schedule. Neither this nor the rectangular numerical comparisons are lower bounds or verified literature claims. |

The explicit separation families, numerical matrix-multiplication coefficients and comparisons with other algorithms in these packets have no Lean validation here. No unrestricted speedup, timing result or end-to-end implementation follows from this verification.

## Independent checks

A separate Python calculation (seed 18203) enumerated all 1,100 simple labeled graphs on zero to five vertices and took 100 further inputs at each of orders six and seven, including empty and complete graphs. Each adjacency entry was repeated one to three times and the lists shuffled. For each graph and each of $p=3,4$, the integer coincidence recurrence with signed weights in $[-3,3]$ agreed with explicit injections. Unit weights with restoring division gave the exact number of distinct undirected edge sets in all 2,600 tests, of which 228 were nonzero. The division calculation also matched quotient and remainder in all 262,144 cases with dividend 0–1023 and divisor 1–256. These tests are independent of the Lean proofs.

The Lean audit also checks repeated dictionary keys, division with and without a remainder and inversion modulo 2 and 7. It checks that the diagonal $(2,1)$ yields one pivot modulo 2 and two modulo 3. It also proves that two directed presentations of a repeated edge with signed endpoint weights −3 and 2 give −12 for two one-edge paths.

A separate scratch implementation with seed 182 tested 40 ordered inputs on 0–7 vertices, including empty, complete and asymmetric graphs, loops and repeated entries. It merged Gram bases, solved the projection exactly by rational elimination, and used transposes and descendant corrections for the stored path products. Signed endpoint and internal weights were drawn from −3 through 3. All 120 two- and three-path totals matched direct recursive enumeration, including 678 modular evaluations and 51 skipped bad-prime occurrences. This checks the algebra independently of Lean. The experiment used explicit feature tuples and stopped as soon as the CRT product exceeded twice the output radius.

### Earlier independent checks

I recomputed the quotient census by enumerating restricted-growth strings around the cycle, discarding equal adjacent roles including the wrap, simplifying repeated edges and canonicalizing under permutations within degree classes. For each connected subset and bipartition I used the scopes of the monochromatic connected components. The minimum peak scope over internal-edge elimination orders keeps all free boundary indices. Maximizing over splits and subsets gave the following results.

| Cycle | Loopless partitions | Distinct shapes | Peak width |
|---|---:|---:|---:|
| C₄ | 4 | 3 | 3 |
| C₅ | 11 | 3 | 4 |
| C₆ | 41 | 10 | 5 |
| C₇ | 162 | 12 | 7 |
| C₈ | 715 | 35 | 7 |

For C₈, the numbers at widths 1 through 7 were `1, 1, 7, 6, 14, 4, 2`. All 29 shapes of width at most five had maximum boundary at most four. The six larger shapes agree with the separate formulas in the packet.

**C₆ catalogue clarification.** The products packet also lists a paw (triangle plus pendant edge). It cannot be a loopless quotient of a six-walk. The pendant edge must be used an even positive number of times, leaving at most four steps on the triangle. Covering all three edges in four steps repeats just one edge, leaving two odd degrees. The paw therefore has zero coefficient. The actual ten shapes and the aggregate coefficients from the independent enumeration are edge 4, three-vertex path −12, triangle −4, four-vertex path 3, three-leaf star 4, square 6, diamond 9, square with leaf −6, two triangles sharing a vertex −3 and hexagon 1. The original dossier is preserved.

A separate scratch calculation with seed 182 used six graphs at each order 1 through 9, including empty and complete graphs. Rational pivot elimination, two moment matrices and the signed recursive sieve agreed with explicit assignments in 162 parallel-path and 216 biclique cases. Host-support inversion agreed with distinct tuples in 216 cycle cases (lengths 4, 6, 7 and 8). These 594 small semantic comparisons and the census are ancillary computational checks. They are independent of the proofs, are not benchmarks, and do not certify the scripts in the research folders.


In an earlier separate Lean evaluation, duplicate neighbor lists on a three-vertex path gave cut ranks one and zero for the full bipartite cut and empty shore, respectively. The prime selector skipped all divisors of 30 and returned 7, 11, 13, 17. Signed CRT returned −97, −1, 0, 88 and 97 at radius 97. A register trace with overwrites computing $xy^2+x$ at $(-3,4)$ returned adjoints $(17,-24,0)$ with 13 scalar operations. Modular addition and multiplication matched ordinary reduction and the stated column counts for all 961 pairs modulo 31.

## Reproduction and evidence

I compiled the Git archive of `5b0cd050b9b78ecbf1feee0f5530348b29f63a56` on 2026-12-15 (Pacific time) with an empty project output directory. The documentation commit leaves these inputs unchanged. The subtree `lean/MathProofs/DyadicRank` is `dd38fd0653279e5685be54148e5e134f1a4c7205`. The entry point and audit blobs are `cb04411c8345cf721223c7750b35e85844ec6829` and `4b1d43b3752d7cf706f297e3089689a34204261b`. The check covers all family modules, the original research source and the audit. The repository-wide umbrella also imports unrelated libraries, which are outside this build.

| Check | Result |
|---|---|
| Pins | Elan Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine read-only package checkouts matched the manifest and had no tracked differences. |
| Source scan | All 71 Lean files in the PR diff, including the audit, umbrella and preserved research proof. No proof placeholders or native decision shortcuts found. |
| Fresh compilation | The preserved research source, 68 library modules including the aggregate, and the separate audit passed with `--trust=0 -DwarningAsError=true`. |
| Dependency audit | The 207 explicit `#print axioms` results in the audit and the original source’s single diagnostic use only `propext`, `Classical.choice` and `Quot.sound`. Traversing every compiled family declaration with `Lean.collectAxioms` checked **2144 declarations**, including 1255 theorem declarations counting generated results. Three distinct standard axioms, zero others. The original two lemmas are included once in these totals. |
| Kernel replay | The missing-module negative control failed as expected. `leanchecker -v MathProofs.DyadicRank` exited 0 and its sorted replay list matched the 68 source module names exactly. |
| Paper | Fifteen letter pages, 114,227 bytes. Two independent clean builds of the same TeX source were byte-identical to the checked-in PDF. Both passed `qpdf --check`. All 17 fonts are embedded. The two new pages were inspected after rendering. Unchanged pages matched previously inspected renders. |
| Paper SHA-256 | `4543aa15dbf82e26b4eb9d814b6ccdbe57fee7d1b166d60aa2300b6ac20ab518` |
| LaTeX SHA-256 | `1389cfa8eab8fb6ce16797f2d90998551d231751324808e463f591c2d1e7930b` |

The [paper instructions](preprints/dyadic-rank/README.md) reproduce the PDF. Builds used the shared exclusive lock and a 100 GiB free-space floor. To reproduce the family check on bakkie, let `S` be an empty absolute scratch directory. Use the verified package cache for the pinned revisions and run from the repository root.

```bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
git -c core.hooksPath=/dev/null archive HEAD \
  lean/{lean-toolchain,lake-manifest.json,lakefile.lean,DyadicRankAudit.lean} \
  lean/MathProofs/{DyadicRank,DyadicRank.lean} \
  research/c4-hereditary-dyadic-rank/TaggedBlock.lean | tar xf - -C "$S"
cd "$S/lean"
out="$PWD/.lake/build/lib/lean"
mkdir -p "$out/MathProofs/DyadicRank"
export LEAN_NUM_THREADS=4 LEAN_PATH="$out"
for lib in "$HOME"/lean-cache/mathlib-56a00585/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$lib"
done
exec 9< /tmp/math-lean-build.lock
flock -x 9
disk_ok() { test "$(df -B1 --output=avail . | tail -1)" -ge 107374182400; }
check_lean() { disk_ok && lean --trust=0 -DwarningAsError=true "$@"; }
check_lean ../research/c4-hereditary-dyadic-rank/TaggedBlock.lean
for f in MathProofs/DyadicRank/{TaggedBlock,Fourth,Cuts,Discovery,Contraction,Layout,Apply,Paths,Bicliques,Copies,Cycles,Schedule,Tiles,SmallPrimes,Reconstruction,Gram,Profiles,Enumeration,Raw,Bits,Orbits,Networks,Binary,RowScan,ModularRank,Sparse,MergeTree,Projection,ProjectionCost,Hierarchy,Product,ProductCost,FromLists,Routing,Weighted,Moments,StoredCount,MomentCost,Traversal,Denominators,IntegerCount,Budget,KeyTrie,Bucket,RouteBlock,RouteTree,Access,RouteBudget,SieveTree,SieveExact,SieveBudget,EdgeCopies,WordField,WordRank,WordBasis,WordPlan,WordRoute,WordProduct,Division,Normalize,Accumulator,ReverseStack,StoredDual,FourWalks,Correction,Cutoff,Pruning} MathProofs/DyadicRank; do
  check_lean -R . -o "$out/$f.olean" "$f.lean"
done
check_lean DyadicRankAudit.lean
export LEAN_NUM_THREADS=1
disk_ok
if leanchecker -v MathProofs.DyadicRank.DoesNotExist >missing.log 2>&1; then exit 1; fi
grep -F 'Could not find any oleans for: MathProofs.DyadicRank.DoesNotExist' missing.log
disk_ok
taskset -c 15 nice -n 10 leanchecker -v MathProofs.DyadicRank 2>&1 | tee replay.log
find MathProofs -name '*.lean' | sed 's/\.lean$//;s,/,.,g' | sort > expected
awk '/^replaying / {print $2}' replay.log | sort | diff -u expected -
```
