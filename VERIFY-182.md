# PR #182 · Parallel paths, bicliques and cycles on dyadic cuts

**PARTIAL.** The new Lean family establishes exact counting identities and a bound on an explicit schedule. It does not establish the advertised bit times from raw ordered adjacency lists. This PR is **not merge-ready** at the unconditional Lean and PDF bar.

[Paper](preprints/dyadic-rank/paper.pdf) · [LaTeX](preprints/dyadic-rank/paper.tex) · [Proof map](lean/docs/dyadic-rank.md) · [Entry point](lean/MathProofs/DyadicRank.lean) · [Axiom audit](lean/DyadicRankAudit.lean)

## What changed

The incoming head `65db637fd7b0db4589b34b42a8bf7a6ed644e11c` contributed 98 research files. Its sole Lean source, [TaggedBlock.lean](research/c4-hereditary-dyadic-rank/TaggedBlock.lean), proves two semiring regrouping identities. It assumes coverage by tag sets and takes the functions on a tag rectangle as arguments. There was no family under `lean/`, paper in `preprints/` or machine proof of a running time. Merge `3b9c2a2fec7593bea71786e07ea9def9cf08a87e` joined master `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25` and retained the entire incoming packet and the master catalogue and imports. All 84 payloads match the 14 supplied SHA-256 manifests. The packet scripts and hooks were never run.

The smallest missing step is now proved. [`occupiedMixedTrace`](lean/MathProofs/DyadicRank/TaggedBlock.lean) specializes the original lemmas to the actual products XB and BY and computes the occupied tag images. The block is represented by $B_{ij}=\beta(a_i,b_j)$. The supplied file remains intact and the library carries its two lemmas without its diagnostic command. [`fourth_trace`](lean/MathProofs/DyadicRank/Fourth.lean) proves the entire fourth-trace decomposition for symmetric rational blocks.

## Exact scope of the main statement

Fix a finite simple undirected host, its given order, $n$ vertices, $m$ edges and $r\ge1$ bounding all rational sibling cut ranks. Fixed patterns and signed integer unary weights with polylogarithmic bit length belong to the proposed bit model. The formal identities allow arbitrary rational weights. The host in Lean is a neighbor-set function on a finite type with decidable equality. A list covers the type without duplicates. The order splits after $\lfloor S/2\rfloor$ vertices at a node of size $S$. A neighbor set already represents membership, so it carries no list-reading cost.

* `parallel_literal` gives the full weighted homomorphism sum for $p$ paths with independent internal roles. For a simple theta take three paths with at most one single edge. Endpoints may coincide and internal assignments may repeat. `dyadic_eq` counts both orientations and controls the diagonal separately. It also applies to nonsymmetric kernels.
* `rank_cut` identifies zero-extended and rectangular ranks, including empty shores. `path_width` assumes the actual sibling rank promise on both orientations. It proves the bound $\ell H r$ on a length-$\ell$ weighted path at tree depth limit $H=\lceil\log_2 n\rceil$ (zero at $n=0$). The proof includes walks leaving a parent interval. `factor_exists` chooses a rational column-space basis. `coord_bound` and `balanced_eq` bound the dimensions and prove the paired-moment contraction for that choice. No factor oracle is assumed in the counting identity. Choosing a basis is noncomputable here.
* `biclique_literal` on a loopless host proves the signed labeled injection sum for length-two paths. The two endpoints differ, the middle tuple is injective and avoids both endpoints, and each required adjacency is checked. `inj_step` subtracts the possible coincidences with an injective tail, giving a recurrence in place of explicit partition inversion. For symmetric adjacency and a linear order, `biclique_copies` proves the unit-weight total is $2p!$ times the number of pairs $x<y$ with a choice of a $p$-subset of their common neighbors. For $p\ge3$ these choices specify non-induced copies. At $p=2$ the shores can also be exchanged. A formal identification with edge-set orbits and an integer output routine remain separate.
* `cycles_literal` handles any fixed length $k\ge3$ by testing all departures of a closed walk and alternating over deletions inside host $k$-subsets. Its output is a signed sum over injective labeled tuples. It has $\binom nk2^k$ terms. It does not implement the research quotient contractions or prove the $2k$ orbit conversion to simple unoriented cycles.
* Write $s=\lfloor p/2\rfloor$, $t=p-s$, $e=p-s(3-w)$ and $E=\max(w,e)$. For $p\ge2$, $w\ge2$ and $R\ge1$, `treeCharge_le` bounds the sum of three case-defined charges by $HnR^e$. They are $SR S^{w-2}$ for $S<R$, $S^2R^{w-2}$ for $R\le S<R^s$ and $SR^t(R^s)^{w-2}$ otherwise. `theta_exponent` gives $e=w$ at three paths. This is a bound on real expressions. There is no theorem that an execution costs at most those expressions.

## Remaining proof obligations

The front claim in [parallel paths](research/rational-parallel-path-homs/PROOF.md) is deterministic $\widetilde O(mr+nr^E)$ bit time for fixed $p\ge3$, including true $K_{2,p}$ injections, signed/list weights and role profiles. For theta this is $\widetilde O(mr+nr^w)$. Here $w\in[2,3]$ must be a realizable uniform exact square multiplication exponent for the required fields, allowing any stipulated exponent slack. To obtain this conclusion all of the following are still needed.

1. Construct the hierarchy and route raw adjacency lists to cuts. Recover and certify ranks and small factors without a supplied $r$ or decomposition. Bound the sparse Gram work, determinant and coefficient sizes, modular rank drops and good-prime selection.
2. Compute path products and diagonals at controlled stored width and cost, including ancestor updates in both directions. Give an actual uniform field algorithm for square tiles, partial tiles, feature construction, reconstruction on small cuts, accumulation and storage. Connect it to the charges including single-path cells, leaves, all recursive sieve calls and fixed-pattern constants.
3. Bound signed inputs, intermediate arithmetic and output magnitudes, supply enough good characteristics and certified reductions, and reconstruct exact signed integers by CRT. Prove orbit normalization and exact integer division where required. Bound list access, indices, bit lengths and all preprocessing within the claimed total.
4. For all per-role conditioned vectors, construct the arithmetic circuit with host-dependent choices independent of the weights, differentiate it with the asserted overhead and recover the profiles, including zero and signed weights. A single pinned unary mask in the verified sum does not prove that simultaneous cost.

The other packets add distinct claims. In this table $\Delta$ is maximum degree and all displayed times suppress logarithmic factors. These are obligations in addition to the relevant common steps above.

| Packet | Further claims still outside Lean |
|---|---|
| [Binary C₄](research/c4-hereditary-dyadic-rank/PROOF.md) and [occupied types](research/c4-hereditary-dyadic-rank/occupied-types/PROOF.md) | Derive binary tags at rank $d_S$, the repeated-walk correction and division by eight. Prove Walsh evaluation, pruning, sparse interning and selection among $S^3,S2^{d_S},m_S q+S q^2$ where $q$ is the smaller occupied count. The global $m+n2^d$ bound uses binary rank, distinct from rational $r$. |
| [One-sided injections](research/c4-hereditary-dyadic-rank/injective-c6/PROOF.md) and [signed rational expansion](research/hierarchical-rational-rank-c6/PROOF.md) | General fixed-pattern injection recursion via one-shore types, unary filters and disjoint images in $m+nQ^{|E(P)|}$ with maximum smaller type count $Q$. The alternate signed expansion needs determinant-scaled coefficients, exact divisions, and polynomial bit bounds multiplying the input and $nr^{|E(P)|}$ terms. |
| [C₆ products](research/hierarchical-exact-c6-products/PROOF.md) and [fast Gram](research/hierarchical-c6-fast-gram/PROOF.md) | Certify the 10 loopless quotient types, their coefficients and correction formulas, scaled products, edge overlaps and division by 12. Show $mr+nr^3$, then $mr+nr^w$ via deterministic sparse row bases, modular rank maxima, adjugates and batched projection. |
| [Boundary tensors and C₇](research/rational-boundary-tensors-c7/PROOF.md) | Ancestor-coordinate tables and elimination width $\kappa(P)$ for $mr+nr^w+nr^{\kappa(P)}$, partition inversion for arbitrary patterns, and the 12 C₇ shapes, edge lookups, diagonal formulas and division by 14 for $mr+nr^w$. |
| [C₈](research/rational-cut-rank-c8/PROOF.md) | Formal census and coefficients for 35 shapes, 29 with boundary at most four and elimination width at most five, six requiring separate identities and fast paired products. Prove division by 16 and $mr+nr^{w+2}$. |
| [Block homomorphisms](research/rational-block-homs/PROOF.md) | Articulation messages, weighted bridge and cycle kernels, maximum block exponent and simultaneous rooted counts for cactus and one-sum patterns in $mr+nr^w$ for cacti. Injective quotients may cease to be cacti. |
| [Certified series-parallel](research/rational-cut-certified-sp/PROOF.md) | Zero-error rank certificates, delayed projection and coarsened arithmetic in expected $m\min(r,\max(1,\Delta))+nr^{w-1}$. For a series-parallel expression prove the width recursion (edge one, series maximum, parallel sum, scalar root parallel maximum) and the replacement $nr^{\kappa(w-1)}$. |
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


## Reproduction and evidence

On 2026-12-15 I compiled the Git archive of `5948d8051d667fe6b4698c314a7dcc239bfce34a` from an empty project output directory. The following documentation commit leaves these family sources unchanged. The subtree `lean/MathProofs/DyadicRank` is `9771808b64e5c1fd3f58d54aea9bb6d5078b72e3`. The entry point and audit blobs are `fb17f3498412753713be036d0818acf535fe921e` and `d2267a140b9c2a7b2c5cf3b35812c7951d41ef0e`. The check covers the PR family and its direct entry point, without rebuilding the unrelated libraries imported by the repository-wide umbrella.

| Check | Result |
|---|---|
| Pins | Elan Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine read-only package checkouts matched the manifest and had no tracked differences. |
| Source scan | All 14 Lean files in the PR diff, including the audit, umbrella and preserved research proof. Zero matches for `sorry`, `admit` or `native_decide`. |
| Fresh compilation | The preserved research source, 11 library modules including the aggregate, and the separate audit passed with `--trust=0 -DwarningAsError=true`. |
| Dependency audit | The 15 explicit `#print axioms` results use only `propext`, `Classical.choice` and `Quot.sound`. Traversing every compiled family declaration with `Lean.collectAxioms` checked **238 declarations**, including 146 theorem declarations counting generated results. Three distinct standard axioms, zero others. The original two lemmas are included once in these totals. |
| Kernel replay | The missing-module negative control failed as expected. `leanchecker -v MathProofs.DyadicRank` exited 0 and its sorted replay list matched the 11 source module names exactly. |
| Paper | Six letter pages, 77,452 bytes. Two independent clean builds of the same TeX source were byte-identical to the checked-in PDF. Both passed `qpdf --check`. All 17 fonts are embedded. The six pages were inspected after rendering. |
| Paper SHA-256 | `285f23453940c54dc5471b7af10c7dc174f26ed4409a85f6247c4afa924686e6` |
| LaTeX SHA-256 | `65fd32cf6811c664a36020dc62fe80feeea81b1a877311c623cdb4a22988e1cb` |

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
for f in MathProofs/DyadicRank/{TaggedBlock,Fourth,Cuts,Contraction,Layout,Paths,Bicliques,Copies,Cycles,Schedule} MathProofs/DyadicRank; do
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
