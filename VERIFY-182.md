# PR #182 · Parallel paths, bicliques and cycles on dyadic cuts

**PARTIAL.** The Lean family now includes deterministic rational pivot discovery, bounds on applying the hierarchy, signed reconstruction and an exact reference algorithm for role profiles. The advertised bit times from raw ordered adjacency lists remain unproved. This PR is **not merge-ready** at the unconditional Lean and PDF bar.

[Paper](preprints/dyadic-rank/paper.pdf) · [LaTeX](preprints/dyadic-rank/paper.tex) · [Proof map](lean/docs/dyadic-rank.md) · [Entry point](lean/MathProofs/DyadicRank.lean) · [Axiom audit](lean/DyadicRankAudit.lean)

## What changed

The incoming head `65db637fd7b0db4589b34b42a8bf7a6ed644e11c` contributed 98 research files. Its sole Lean source, [TaggedBlock.lean](research/c4-hereditary-dyadic-rank/TaggedBlock.lean), proves two semiring regrouping identities. It assumes coverage by tag sets and takes the functions on a tag rectangle as arguments. There was no family under `lean/`, paper in `preprints/` or machine proof of a running time. Merge `3b9c2a2fec7593bea71786e07ea9def9cf08a87e` joined master `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25` and retained the entire incoming packet and the master catalogue and imports. All 84 payloads match the 14 supplied SHA-256 manifests. The packet scripts and hooks were never run. During the successor build, merge `6c35bd439aa44878cf28fc37814cd6b2e7937326` brought in master `066c1491d3c659b209224eda7c928ea11a091087` including PR #172. Merge `6e38ae130ae4b2ebe46dfbba5ed2bbc43adb7c3a` then included master `d6621b1b7d4b7cec9604f5d27c483cf2ab87bdef` with PR #140. I checked the union of catalogue entries and Lean imports against both parents.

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

## Remaining proof obligations

The front claim in [parallel paths](research/rational-parallel-path-homs/PROOF.md) is deterministic $\widetilde O(mr+nr^E)$ bit time for fixed $p\ge3$, including true $K_{2,p}$ injections, signed/list weights and role profiles. For theta this is $\widetilde O(mr+nr^w)$. Here $w\in[2,3]$ must be a realizable uniform exact square multiplication exponent for the required fields, allowing any stipulated exponent slack. To obtain this conclusion all of the following are still needed.

1. Route the lists to sibling cuts sparsely. Select original row bases and certify maximal rank at the required sparse cost, including modular rank drops, pivot indices, batching and the bit cost of good-prime selection. Connect the Gram bounds to actual stored factors, their denominators and all intermediate coefficients.
2. Construct path products and diagonals at controlled stored width and cost, including ancestor updates in both directions. Applying a completed hierarchy to a vector handles only one operation. Give an actual uniform field algorithm for square tiles, partial tiles, feature construction, reconstruction on small cuts, accumulation and storage. Connect it to the charges including single-path cells, leaves, all recursive sieve calls and fixed-pattern constants.
3. Bound all intermediate arithmetic in the fast algorithm. Prove its modular reductions valid and bound preprocessing, prime generation, conversions, CRT and output costs including simultaneous profiles. Relate the actual fast outputs to these reference orbits and to the requested edge-set conventions. Bound list access, indices, bit lengths and all preprocessing within the claimed total.
4. Compile the fast contractions to a weight-independent trace with correct dual-number semantics. In particular pivoting on weighted path entries can depend on the weights. Prove the fast circuit size, reverse-state storage, sharing and total bit cost. The verified reference circuit may enumerate $n^h$ assignments.

The other packets add distinct claims. In this table $\Delta$ is maximum degree and all displayed times suppress logarithmic factors. These are obligations in addition to the relevant common steps above.

| Packet | Further claims still outside Lean |
|---|---|
| [Binary C₄](research/c4-hereditary-dyadic-rank/PROOF.md) and [occupied types](research/c4-hereditary-dyadic-rank/occupied-types/PROOF.md) | Implement sparse binary tag discovery and prove the repeated-walk correction, relating the corrected trace to the unit cycle orbits. Prove histogram construction, storage, pruning, sparse interning and selection among $S^3,S2^{d_S},m_S q+S q^2$ where $q$ is the smaller occupied count. The global $m+n2^d$ bound uses binary rank, distinct from rational $r$. |
| [One-sided injections](research/c4-hereditary-dyadic-rank/injective-c6/PROOF.md) and [signed rational expansion](research/hierarchical-rational-rank-c6/PROOF.md) | General fixed-pattern injection recursion via one-shore types, unary filters and disjoint images in $m+nQ^{|E(P)|}$ with maximum smaller type count $Q$. The alternate signed expansion needs determinant-scaled coefficients, exact divisions, and polynomial bit bounds multiplying the input and $nr^{|E(P)|}$ terms. |
| [C₆ products](research/hierarchical-exact-c6-products/PROOF.md) and [fast Gram](research/hierarchical-c6-fast-gram/PROOF.md) | Certify the 10 loopless quotient types, their coefficients and correction formulas, scaled products, edge overlaps and agreement with the normalized cycle routine. Show $mr+nr^3$, then $mr+nr^w$ via deterministic sparse row bases, modular rank maxima, adjugates and batched projection. |
| [Boundary tensors and C₇](research/rational-boundary-tensors-c7/PROOF.md) | Ancestor-coordinate tables and elimination width $\kappa(P)$ for $mr+nr^w+nr^{\kappa(P)}$, partition inversion for arbitrary patterns, and the 12 C₇ shapes, edge lookups, diagonal formulas and agreement with the normalized cycle routine for $mr+nr^w$. |
| [C₈](research/rational-cut-rank-c8/PROOF.md) | Formal census and coefficients for 35 shapes, 29 with boundary at most four and elimination width at most five, six requiring separate identities and fast paired products. Prove agreement with the normalized cycle routine and $mr+nr^{w+2}$. |
| [Block homomorphisms](research/rational-block-homs/PROOF.md) | Articulation messages, weighted bridge and cycle kernels, maximum block exponent and simultaneous rooted counts for cactus and one-sum patterns in $mr+nr^w$ for cacti. Injective quotients may cease to be cacti. |
| [Certified series-parallel](research/rational-cut-certified-sp/PROOF.md) | Zero-error rank certificates, delayed projection and coarsened arithmetic in expected $m\min(r,\max(1,\Delta))+nr^{w-1}$. Realize the proved width recursion in a coarsened stored hierarchy and prove the replacement $nr^{\kappa(w-1)}$. |
| [Hybrid](research/raw-cut-rank-hybrid-gram/PROOF.md) and [rectangular Gram](research/raw-cut-rank-rectangular-gram/PROOF.md) | Light/heavy postings, verified fresh-prime pivots, success probabilities and expected cost with sparse multiplier $\min(\max(1,\Delta),r^{(w-1)/2})$. The rectangular variant assumes a realizable exponent $\beta$ for shape $(1,k,1)$, $k\ge1$, and needs sparse rank exponent $(\beta-k)/2+\epsilon$ and additive exponent $\beta-1+\epsilon$, including partial tiles. |
| [One-sided Gram](research/rational-cut-one-sided-gram/PROOF.md) | Prove support aggregation and cached merges, exact selection and expected $m+nr^{w-1}+\sum_v T_v$ with the stated posting costs. Verify the connected twin-free family and $21/16$ versus $221/140$ for the specified prior schedule. Neither this nor the rectangular numerical comparisons are lower bounds or verified literature claims. |

The explicit separation families, numerical matrix-multiplication coefficients and comparisons with other algorithms in these packets have no Lean validation here. No unrestricted speedup, timing result or end-to-end implementation follows from this verification.

## Independent checks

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


In a separate Lean evaluation against the fresh outputs, duplicate neighbor lists on a three-vertex path gave cut ranks one and zero for the full bipartite cut and empty shore, respectively. The prime selector skipped all divisors of 30 and returned 7, 11, 13, 17. Signed CRT returned −97, −1, 0, 88 and 97 at radius 97. A register trace with overwrites computing $xy^2+x$ at $(-3,4)$ returned adjoints $(17,-24,0)$ with 13 scalar operations. Modular addition and multiplication matched ordinary reduction and the stated column counts for all 961 pairs modulo 31.

## Reproduction and evidence

On 2026-12-15 I compiled the Git archive of `c2c96e2571fda058d63380c13a2168cfef75e5a5` from an empty project output directory. I repeated compilation and kernel replay from another empty directory for `6e38ae130ae4b2ebe46dfbba5ed2bbc43adb7c3a` after integrating the latest master. The following documentation commit leaves these family sources unchanged. The subtree `lean/MathProofs/DyadicRank` is `12a031b911f3dc241d5e2f127a69096108f5a84d`. The entry point and audit blobs are `a7a366357f18f72e66ddb55b35fb985f0d5ff7c3` and `9098280e7bb4f1feb5e1e8a2120b7baeaf3dba80`. The check covers the PR family and its direct entry point, without rebuilding the unrelated libraries imported by the repository-wide umbrella.

| Check | Result |
|---|---|
| Pins | Elan Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine read-only package checkouts matched the manifest and had no tracked differences. |
| Source scan | All 27 Lean files in the PR diff, including the audit, umbrella and preserved research proof. Zero matches for `sorry`, `admit` or `native_decide`. |
| Fresh compilation | The preserved research source, 24 library modules including the aggregate, and the separate audit passed with `--trust=0 -DwarningAsError=true`. |
| Dependency audit | The 58 explicit `#print axioms` results in the audit and the original source’s single diagnostic use only `propext`, `Classical.choice` and `Quot.sound`. Traversing every compiled family declaration with `Lean.collectAxioms` checked **774 declarations**, including 462 theorem declarations counting generated results. Three distinct standard axioms, zero others. The original two lemmas are included once in these totals. |
| Kernel replay | The missing-module negative control failed as expected. `leanchecker -v MathProofs.DyadicRank` exited 0 and its sorted replay list matched the 24 source module names exactly. |
| Paper | Ten letter pages, 94,545 bytes. Two independent clean builds of the same TeX source were byte-identical to the checked-in PDF. Both passed `qpdf --check`. All 17 fonts are embedded. All ten pages were inspected after rendering. |
| Paper SHA-256 | `ee3ea938409ad8cc6dafdf4f0135e4fab9ec8674017d820ad34dd074c1e54b95` |
| LaTeX SHA-256 | `1efea11e7926de76155b0cea4952c6d47f1c88f209e99b7f8d433e8199882c07` |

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
for f in MathProofs/DyadicRank/{TaggedBlock,Fourth,Cuts,Discovery,Contraction,Layout,Apply,Paths,Bicliques,Copies,Cycles,Schedule,Tiles,SmallPrimes,Reconstruction,Gram,Profiles,Enumeration,Raw,Bits,Orbits,Networks,Binary} MathProofs/DyadicRank; do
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
