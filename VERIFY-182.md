# PR #182 · Parallel paths, bicliques and cycles on dyadic cuts

**PARTIAL · [Tranche 114 on nibbles](#tranche-114-on-nibbles).** Sections 605–613 connect packed playback to signed graph injection pins under a grouped prefix assumption. All 24 new modules compiled. The [scoped audit](#tranche-114-evidence) found only standard axioms in 8,439 declarations across 222 modules. Kernel replay covered all 5,087 theorems. [Seven checks](#tranche-114-checks) passed and two builds of the [616-page paper](preprints/dyadic-rank/paper.pdf) matched. The graph compiler and unrestricted bit time remain open. The expanded full-family run is **UNVERIFIED**.

**PARTIAL · [Tranche 113 on nibbles](#tranche-113-on-nibbles).** Sections 597–604 add thirteen modules. All thirteen compiled and passed the scoped audit and kernel replay. Across 50 modules the audit found only standard axioms in 1,723 declarations. Replay covered all 1,000 theorems. All five checks passed and two renders of the [607-page paper](preprints/dyadic-rank/paper.pdf) matched. Full implementation time remains open.

**PARTIAL · [Tranche 112 on nibbles](#tranche-112-on-nibbles).** The serial build passed for all 2,145 family modules, the umbrella and the audit. Kernel replay covered all 20,851 theorems. The 34,533 declarations used only the three standard axioms. Both Section 596 checks reproduced their digests. The full implementation bound remains open. Earlier entries describe their own checkpoints.

**PARTIAL · [Tranche 111 on nibbles](#tranche-111-on-nibbles).** The resumable serial driver resumed the tranche 110 checkpoint at `d248a18b334b` and compiled the next 121 family sources of the serial order cleanly with the required flags, without repair, in the memory windows that other lanes left. The first 430 modules of the serial order and the five tranche 110 additions now have clean build logs. The other 1,710 family sources, the seven remaining additions, the umbrella and the audit are **UNVERIFIED**, and nothing built on nibbles has an axiom report or kernel replay.

**PARTIAL · [Tranche 110 on nibbles](#tranche-110-on-nibbles).** Sections 590–596 of the [599-page paper](preprints/dyadic-rank/paper.pdf) split the passage from word steps to bit steps into twelve source modules with 68 theorem statements and add two finite checks; 15 reruns reproduced their digests. A fresh serial build under the lane's 12 GiB limit compiled the first 309 modules of the serial order and five of the twelve additions cleanly with the required flags, after repairs. Three repaired additions await a memory window, four additions wait on unbuilt sources, and the other 1836 family sources, the umbrella and the audit are **UNVERIFIED**. Nothing built here has an axiom report or kernel replay. The bit bound for the original host remains a written result and the physical integration of the doubled compiler remains open.

**PARTIAL · [Tranche 109 on nibbles](#tranche-109-on-nibbles).** Sections 574–589 of the [593-page paper](preprints/dyadic-rank/paper.pdf) add sizing, projection operands, physical signed recovery and a written bit bound for two-edge paths on the original host. [Six new checks and nine reruns](#tranche-109-checks) passed. On seven graphs the joined computation matched all 3,491 modular adjoints and 163 signed pins. The 34 new Lean modules are **UNVERIFIED**. The [last kernel replay](#tranche-105-on-bakkie) predates tranches 106–109. Full verification of the bit bound and physical integration of the doubled compiler remain open.

**PARTIAL · [Tranche 108 on nibbles](#tranche-108-on-nibbles).** Sections 559–573 of the [577-page paper](preprints/dyadic-rank/paper.pdf) cover compact input, rank-48 mixture tokens, scratch sizing, cached relocation and absolute playback. [Five new checks and nine reruns](#tranche-108-checks) passed. The full replay compared 14,927,886 moved instructions. A smaller joined test recovered all 25 signed pins over 18 primes. The 47 new Lean modules are **UNVERIFIED**. The [last completed kernel replay](#tranche-105-on-bakkie) predates tranches 106–108. Unrestricted bit time remains open.

**PARTIAL · [Tranche 107 on nibbles](#tranche-107-on-nibbles).** Sections 547–558 of the [562-page paper](preprints/dyadic-rank/paper.pdf) cover in-place input expansion, reuse of storage, collision replay and field wiring for the selected callee. [Five new computational checks and 14 reruns](#tranche-107-checks) passed. The 38 new Lean modules are **UNVERIFIED**. The last completed kernel replay is from tranche 105. Unrestricted bit time remains open.

**[Tranche 106 on nibbles](#tranche-106-on-nibbles).** Sections 536–546 of the [paper](preprints/dyadic-rank/paper.pdf) cover linked graph input, collision control and field maps. The 32 new Lean modules are **UNVERIFIED**. [Five new finite checks](#tranche-106-checks) passed, including one joined signed example. The latest completed kernel replay is from tranche 105. Unrestricted bit time remains open.

**[Tranche 105 on bakkie](#tranche-105-on-bakkie).** The signed run checks a packed order, reuses the input bank, initializes eight working banks and charges collision offsets. The per-prime directory allowance is smaller at fixed other prices. The audit covers 1,983 modules and 31,555 declarations. Kernel replay covered all 19,129 theorems. The [paper](preprints/dyadic-rank/paper.pdf) reaches Section 535. Unrestricted bit time remains open.

**Through tranche 35.** Section 40 computes exact rank, a reflexive generalized inverse and original pivot indices for arbitrary rectangles on canonical prime-field words. At two it also returns the determinant and adjugate of every square without a pivot promise. Section 41 computes determinants and adjugates at every order over odd prime fields with a rank-48 arithmetic schedule. Section 42 selects rational row bases from integer squares. Section 43 counts ordering and sign operations, integrates the ballot overhead and stores its winners in signed boards. Section 44 counts index movement and supplies uniform coefficients. Section 45 screens the determinants of those boards and uses them for signed paths, injections and normalized copies. Section 46 computes board determinants on words and forms the exclusion product with framed multiplication before screening. The end-to-end bit-time theorem remains open.

Lean now generates ordered primes by marking composites, caches the intersections for all prime trials, and stores the integer projections in signed arrays. The resulting archive supplies both the signed parallel-path algorithm and the biclique sieve. Arithmetic charges now include the marking loop and a direct implementation of prime exclusion by division. Screening is now a parameter of every archive theorem. One product tree and one remainder tree screen the whole table, and the stored determinants form the exclusion product. Both are charged through an assumed multiplication rate, which is quasi-linear in the instance proved here. A recursive transform modulo Fermat numbers now multiplies integers and forms both products within $2400N(c(N)+2)^2$ full-adder cells for $N$-bit operands. This rate is one logarithm above that instance. Newton iteration on any implemented multiplication of rate $\mu$ now divides within $\mu(36S)+144S$ cells for operands of total length $S$. With the Fermat multiplication every product and remainder of the tree screen is therefore implemented. The preorder layout of both trees, their memory traffic, addresses and loop control are now charged on the schedule, and so is the traffic of the exclusion product. The memory traffic, addresses, control steps and frame stack of both recursions are now charged as well, at $5200N(c(N)+2)^2$ for a product and $187200S(c(36S)+2)^2+3044S$ for a product or remainder of the screen, and the trees and the screen run with these framed recursions. The leaf contraction now runs on values that count their own ring operations: the traversal of the stored hierarchy takes at most $S(p+3+d(2(10p+20)R^p+3))$ operations at width $R$, the traversal term of the per-residue budget at the schoolbook exponent, and at most $2(b+1)(2b+1)$ full-adder columns per operation modulo a prime at most $2^b$. The sparse plan of a residue is now priced in residue words: the eliminations of every merge and the tile products of the integer projection, with the adjugates at the characteristics coprime to the Gram determinant, stay within their abstract prices at the schoolbook exponent times the word rate of the modular arithmetic, and the path construction takes the column price of one ring operation, so every residue of the signed run stays within a word budget. The support probes of the plan are charged as tallies on the integers, at most two ring operations per membership test, and at the column price of a count the Gram entries of every plan of the host stay within the probe term of the first line per cube of the word rate. The plan of the host is charged once across the residues of the signed run, and every residue, its path construction and traversal at the column price, stays within a residue budget. A determinant over a prime field is implemented on residue words by elimination and expansion along the first column, within three cubes of the word rate at the dimension cubed; the inverse of a nonsingular matrix by Gauss–Jordan elimination on the words of the augmented matrix, within four cubes; and the adjugate at every characteristic coprime to the determinant of the Gram matrix as the determinant times the inverse, within nine cubes. The pivots of both are found by zero tests of the adder in explicit orders, the rows of the first column and the pending columns of each row, at $b$ columns per tested word, the scans stopping at the pivots. The reconstruction lists avoid that determinant at the word width of twice the size, a singular Gram matrix has no characteristics, and the abstract prices of a factor and the row rate include the adjugates at the schoolbook exponent. The words fed at those characteristics are the residues of the integer numerator, and the stored integer projection of each plan is reconstructed from them per entry by the mixed-radix signed CRT of Section 17, the word-level analogue of the table identity, charged once per factor within a CRT price in the abstract prices and the row rate; the adjugate charge is stated once per factor. The trie lookups of the membership bits are charged at one column per node of a read, within the first term of the probe rate together with the tallies. The stored integer projections are reduced to the words of every chosen prime once for the whole run, per stored entry by the cheaper of one remainder tree of Section 26 over the whole list, run by the framed recursions, and the direct reduction of the magnitude at every prime on words, which costs one cube of the word rate per prime and, with its traffic, addresses and control, two cubes of the word rate and twice the address width plus two; the words of each residue are formed from that shared reduction at one cube of the word rate per stored entry when there are paths to evaluate; the signed run of at least two residues stays within their number times the abstract budget at the schoolbook exponent times the larger of two rates, the word rate of the plan and the residue cube rate at the magnitude of the stored entries, and so does the run without the sharing at any rate above the word rate of the plan and three cubes of the word rate plus twice the address width and two. The arrays of the remainder-tree route and the accesses of the mixed-radix reconstruction of the stored tables now carry the same layout, the choice between the two routes of the shared reduction is made by those laid bounds, and the run with the layout of both routes keeps the two-rate bound. On supplied residue words a uniform adjugate now takes at most $b+22d^3P$ columns for word rate $P$. A single laid residue including setup fits one budget when the plan rate is doubled. For unit weights and $p\ge3$ the final binary division returns the number of distinct edge sets. Corrected sixth, seventh and eighth traces, with ten, twelve and thirty-five quotient shapes, count the six-, seven- and eight-cycles of a simple host exactly. The advertised bit times from raw ordered adjacency lists remain unproved. This PR is **not merge-ready** at the unconditional Lean and PDF bar.

[Paper](preprints/dyadic-rank/paper.pdf) · [LaTeX](preprints/dyadic-rank/paper.tex) · [Proof map](lean/docs/dyadic-rank.md) · [Entry point](lean/MathProofs/DyadicRank.lean) · [Axiom audit](lean/DyadicRankAudit.lean)

## What changed

The incoming head `65db637fd7b0db4589b34b42a8bf7a6ed644e11c` contributed 98 research files. Its sole Lean source, [TaggedBlock.lean](research/c4-hereditary-dyadic-rank/TaggedBlock.lean), proves two semiring regrouping identities. It assumes coverage by tag sets and takes the functions on a tag rectangle as arguments. There was no family under `lean/`, paper in `preprints/` or machine proof of a running time. Merge `3b9c2a2fec7593bea71786e07ea9def9cf08a87e` joined master `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25` and retained the entire incoming packet and the master catalogue and imports. All 84 payloads match the 14 supplied SHA-256 manifests. The packet scripts and hooks were never run. During the successor build, merge `6c35bd439aa44878cf28fc37814cd6b2e7937326` brought in master `066c1491d3c659b209224eda7c928ea11a091087` including PR #172. Merge `6e38ae130ae4b2ebe46dfbba5ed2bbc43adb7c3a` then included master `d6621b1b7d4b7cec9604f5d27c483cf2ab87bdef` with PR #140. The next successor began by merging master `b587f10d13a2a6b209d7b8a7d5fab533466c6459` with PR #184 into `e8b748cdeda9006fdaf4a69e46e4cd0e4500ada3` at `b1871cff7c286fd784995f2ff7ce0d117383b977`. The union of catalogue entries and Lean imports was checked against both parents. During the list-routing successor, merge `72cfaae5f3550bafa4cbd83bbbaac3a46b3170ae` joined master `8f73672eb43ffd53f57d53417920a7250333fcf0` with PR #176 to `463c7564dbe785ea80032decd7a1ed629195cf8a`. Both parents’ catalogue entries and imports were retained. The shared-array successor started from `bbe71b89072551be453cbdfa1020f1e8e7e2335d`, which already contained that master. Merge `222dc38a62def034f74c2bdd45cf3ef1535bdb86` brought in `a2c2aa55891db534cfbf7047acb494dabe74bf93` with PR #165 before the prime generation and projection storage changes. Both catalogue entries and library imports were verified against both parents. The tree-screening successor started from `d29044016223721c6888c5ee2521452ee9dc9784`. Merge `7510ccd4c7a063649886e7883dad0a93ae4460b8` brought in master `1494dc769529f91c7a008440a52390bc0b898447` with PR #183. Every line of both parents' catalogue and library imports was retained, and the merge changed no file of this family. Commit `409fa756c292dd845676d3d6d6796971cbbd474b` then added the tree screen, the exclusion product charge, the screening parameter and Section 20 of the paper. Commit `3633cd917f18cbd8b6c521853052c79dc6c988ad` proved the corrected sixth trace for six-cycles and added Section 21. Commit `4ac745cf48c71afb1d91644bfe5c596d5fe4561e` generalized the kernel method to closed walks of every length, proved the corrected seventh trace and added Section 22. Commit `0fb037d91946b59cce34f45d02ec553df826a5fc` reduced the kernel tables to one labeling per orbit, folded the restricted sums onto quotient graphs and proved the corrected eighth trace in Section 23. Merge `b11c5eceab805c97eacf1c6b75d39aff0acc8de4` brought in master `b7622164213055638ac43ca57889c26d41ce7f3c` with PR #190. Every line of both parents' catalogue and library imports was retained, and the merge changed no file of this family. Commit `e6b5bca673209b5031cda24f8c1ae980d49a4954` laid out the product, remainder and exclusion trees, charged their traffic, addresses and loop control, and added Section 24. The next successor found master `b7622164213055638ac43ca57889c26d41ce7f3c` still the merge base, so no merge was needed. Commit `dbdac4666b5f89d0b7982966f41c92d8d1c1d1f6` implemented the radix-2 transform, word arithmetic modulo $2^K+1$ and the recursive multiplication modulo Fermat numbers. It formed the product tree and the exclusion product with that multiplication and added Section 25. The following successor again found master `b7622164213055638ac43ca57889c26d41ce7f3c` the merge base, so no merge was needed. Commit `5814485b2c8e12aa5257a8360fbfd56277ad0f93` proved Newton reciprocals and division on any implemented multiplication. It ran the remainder trees and the tree screen with implemented products and divisions and added Section 26. Merge `4933344580ca35a2daf133d6b8e8248fd8587c3f` brought in master `f981c9505d270ebe0f08ed74f3a2032320ecf2c6` with PR #186. Every line of both parents' catalogue entries, library imports and contents was retained, and the merge changed no file of this family. Merge `42fc4813bf4c832c53fd21e366aaf0015b7d171e` brought in master `c6814852d249540ce0d5895e2ce5fa1bcc43a6ce` with PR #192. Every line of both parents' catalogue entries, library imports and contents was retained, and the merge changed no file of this family. Commit `5e18980784b6eba39383c16f0eea7476979362de` charged the memory traffic, addresses, control steps and frame stack of the multiplication and division recursions and ran the product tree, the remainder trees, the exclusion product and the tree screen with them. Commit `c5b1f06e5149f69043d58f908a51151139404426` ran the leaf contraction on tallied values and proved its count of ring operations. Merge `637ba184789de89ffe15bf58bc99cccaa7d78c7e` brought in master `5833581e9cd6ad9c9cbfa30f918baccce80f3e07` with PR #193 before the support probes. Every line of both parents' catalogue entries, library imports and contents was retained, and the merge changed no file of this family. Commit `19b7e50db01d5c10b5bc3c4fc4486968cd70c11e` charged the sparse plan of a residue in residue words. Commit `23733aee01e689a3c2b6df0ffe1f5356761ba14d` charged the support probes of the plan at the column price of a count, splitting the abstract price of a plan into its membership tests and a probe-free price. The successor tranche found master `5833581e9cd6ad9c9cbfa30f918baccce80f3e07` still the merge base, so no merge was needed. Commit `8a1695b97d3443a54749eb811aaee9eccbc49a87` charged the plan of the host once across the residues of the signed run. Commits `3a77dd6b58f40fce03539b4d24a82d7bab63701e` and `d37f99f8b92ef0e33fe2d1d918d8424809fe2817` implemented the determinant on residue words by elimination and expansion along the first column, and audited it. The next tranche again found master `5833581e9cd6ad9c9cbfa30f918baccce80f3e07` the merge base, so no merge was needed. Commits `5fffc6a18d64cdd036f472b48a0e1b3770414443` `09223db6b431483a585d4016969f21d6e42291be` and `d50dd7e33c471a84abbb70fa1429a2bc1961b017` implemented the inverse on residue words by Gauss–Jordan elimination, built the adjugates at the characteristics coprime to the Gram determinant in the new module WordAdjugate, restricted the reconstruction lists to those characteristics, priced the plan at the width of the plan and added the adjugates to the abstract prices and the row rate. This tranche began by merging master `0129199622de0fe1223425348c5cbc4f51086f3b` with PR #191 into `bf471d2b461ca6c7b3e0b9fc36f0ab705c35b948`; every line of both parents' catalogue entries and library imports was retained, and the merge changed no file of this family. Commits `baed5149741362a574a651547e45eb0fbd68d0af`, `5229716d7c3ee421f1d6d845e6204e775b54f650` and `a70ad1017e56893eb116862e4d80f47679b25e8f` gave the projection in words its value: it returns the pairs of each reconstruction characteristic and the fed words, the fed words are the residues of the numerator, and their signed CRT is the stored integer table of the plan; its columns split into the tile products and the adjugates, the adjugates charged once per factor. They charge the trie lookups of the membership bits and, in the new module WordStrips, the conversion of the stored strips into the words of each residue inside every residue, and bound the signed run of at least two residues by their number times the abstract budget. This tranche found master `0129199622de0fe1223425348c5cbc4f51086f3b` still the merge base, so no merge was needed. Commits `52cd8e4929`, `bf4daf891f`, `4ce167f4b6` and `951e78a391` make the pivot searches of the determinant and of the inverse scans in explicit orders by zero tests of the adder, reconstruct the stored tables from the fed words by the mixed-radix CRT within a CRT price, reduce the stored strips once for the whole run by the remainder trees of Section 26 and form the words of each residue from that shared reduction at one cube per stored entry. Commits `fd632586c9` and `570a893fa9` make the shared reduction take, per stored entry, the cheaper of the remainder tree and the direct reduction of the magnitude at every prime on words, charge the traffic, addresses and control of the direct reduction, bound the signed run at two rates, and bound the run without the sharing. This record describes all of them.

The first verification tranche at `8d6906f13` closed the original regrouping step. [`occupiedMixedTrace`](lean/MathProofs/DyadicRank/TaggedBlock.lean) specializes the original lemmas to the actual products XB and BY and computes the occupied tag images. The block is represented by $B_{ij}=\beta(a_i,b_j)$. The supplied file remains intact and the library carries its two lemmas without its diagnostic command. [`fourth_trace`](lean/MathProofs/DyadicRank/Fourth.lean) proves the entire fourth-trace decomposition for symmetric rational blocks.

## Exact scope of the main statement

Fix a finite simple undirected host, its given order, $n$ vertices, $m$ edges and $r\ge1$ bounding all rational sibling cut ranks. Fixed patterns and signed integer unary weights with polylogarithmic bit length belong to the proposed bit model. The formal identities allow arbitrary rational weights. The host in Lean is a finite type with decidable equality. The path and copy statements use neighbor sets. The raw discovery and profile statements accept unsorted neighbor lists with repeats. A list covers the type without duplicates. The order splits after $\lfloor S/2\rfloor$ vertices at a node of size $S$. A neighbor set already represents membership, so it carries no list-reading cost.

* `parallel_literal` gives the full weighted homomorphism sum for $p$ paths with independent internal roles. For a simple theta take three paths with at most one single edge. Endpoints may coincide and internal assignments may repeat. `dyadic_eq` counts both orientations and controls the diagonal separately. It also applies to nonsymmetric kernels.
* `rank_cut` identifies zero-extended and rectangular ranks, including empty shores. `path_width` assumes the actual sibling rank promise on both orientations. It proves the bound $\ell H r$ on a length-$\ell$ weighted path at tree depth limit $H=\lceil\log_2 n\rceil$ (zero at $n=0$). The proof includes walks leaving a parent interval. `factor_exists` now follows from deterministic pivot discovery in an explicit order. `coord_bound` and `balanced_eq` bound the dimensions and prove the paired-moment contraction for that choice. No factor oracle is assumed in the counting identity. The contraction uses the pivot factors for its actual path matrices.
* `biclique_literal` on a loopless host proves the signed labeled injection sum for length-two paths. The two endpoints differ, the middle tuple is injective and avoids both endpoints, and each required adjacency is checked. `inj_step` subtracts the possible coincidences with an injective tail, giving a recurrence in place of explicit partition inversion. For symmetric adjacency and a linear order, `biclique_copies` proves the unit-weight total is $2p!$ times the number of pairs $x<y$ with a choice of a $p$-subset of their common neighbors. For $p\ge3$ these choices specify non-induced copies. At $p=2$ the shores can also be exchanged. The integer division for the distinguished shore is now proved. A formal identification with edge sets remains separate.
* `cycles_literal` handles any fixed length $k\ge3$ by testing all departures of a closed walk and alternating over deletions inside host $k$-subsets. Its output is a signed sum over injective labeled tuples. It has $\binom nk2^k$ terms. A separate raw-list theorem below proves the $2k$ orbit conversion. Neither enumerative specification implements the fast research quotient contractions.
* Write $s=\lfloor p/2\rfloor$, $t=p-s$, $e=p-s(3-w)$ and $E=\max(w,e)$. For $p\ge2$, $w\ge2$ and $R\ge1$, `treeCharge_le` bounds the sum of three case-defined charges by $HnR^e$. They are $SR S^{w-2}$ for $S<R$, $S^2R^{w-2}$ for $R\le S<R^s$ and $SR^t(R^s)^{w-2}$ otherwise. `theta_exponent` gives $e=w$ at three paths. Rounding the two variable tile counts gives at most four times this bound for one schedule per split, assuming a charge of $d^w$ per square tile. The general exponent remains open. The grid below realizes the arithmetic charge at $w=3$.
* [TileController](lean/MathProofs/DyadicRank/TileController.lean) implements the dimension choice for integer $R\ge1$, $p\ge2$, $2^b>\max(n,R^t)$. Two loops of `Wide.multiply` form $R^s,R^t$ once, including separate loops when $s=t$. At a split of size $S$ compare against both $y=R,R^s$ by the carry of $S+(2^b-1-y)+1$. A clear carry means $S<y$, so equality advances to the next case. The selected triples are $(S,R,S),(S,S,R),(S,R^t,R^s)$. `TileController.run_spec` gives exactly `treeTiles` at any depth, with at most $2pb^2+2b\max(n-1,0)$ adder columns for the choices. The products fit because all intermediate powers are at most $R^t$. The schedule prices the triples abstractly. It assumes supplied lengths, pattern parameters and width, and excludes complements, carry access, routing, recursion overhead and tile execution.
* [TileLengths](lean/MathProofs/DyadicRank/TileLengths.lean) removes the supplied lengths and width from the input to selection. Let $\ell$ be binary length with $\ell(0)=0$. For integer $R\ge1$, $p\ge2$, the counter adds one at the current length in bits and retains the carry. With $b=\max(\ell(n),t\ell(R))$, both $n$ and $R^t$ fit strictly below $2^b$. After the two power loops, the executable `TileController.compile` builds a tree of triples using sizes alone. A positive-depth visit tests $1<S$. A split also makes the two regime tests and forms the right size by adding the low bit to the shifted size. Thus each split costs $4b$ columns and each terminal visit at most $b$. `compile_spec` proves exact agreement of the abstract price with `treeTiles` and at most $n\ell(n)+2pb^2+b+5b\max(n-1,0)$ full-adder columns in total for selection. `compile_cost_le` bounds the abstract price by $4dnR^e$ for depth $d$ and $w\ge2$. Binary lengths, width arithmetic, shifts, bit access, wiring, plan allocation and recursion overhead remain unpriced.
* [TileGrid](lean/MathProofs/DyadicRank/TileGrid.lean) takes a supplied matrix triple at each split of the compiled tree. For outer lengths $a,c>0$ and inner length $d>0$, it computes $AB+C$ on canonical words modulo a prime at most $2^u$. The grid has $\lceil a/d\rceil\lceil c/d\rceil$ squares. An unused lane repeats the last row or column. The inverse address uses quotient and remainder by $d$ on both coordinates. The theorem named `read_run` verifies every valid entry, and `eval_correct` lifts readback to every split with positive inner length. The sum of the recorded arithmetic columns is exactly the plan price at $w=3$ multiplied by `Bits.macCost u` (`eval_price`). Hence `eval_compile_le` gives at most $4HnR^{e(p,3)}$ times that word rate. This is a functional model with nested output arrays. Forming the inputs, physical storage, address arithmetic, control and the identification of these jobs with the path and moment contractions remain open.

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

This charges the sparse plan afresh per residue. Each support membership probe costs one, each modular elimination at size $d$ costs $d^w$, and tile products use the same price with rounded dimensions. The traversal allows an additional $d^w$ for tile accumulation. The theorem bounds those prices without proving a field implementation attains them. The section on the sparse plan of a residue gives the support probes a column charge at the price of a count, the eliminations and the tile products a word charge and the path construction a column price. The bound has the proposed exponents up to logarithms for fixed patterns with polylogarithmic weight bits and $m'=O(m+n)$. Unbounded input repetitions cannot be read in time controlled by distinct edges alone.

## Ordered lists, word counts and the integer sieve

Sections 14–15 extend the checked results. The following distinctions matter for the time claim.

* **Dictionary construction.** On vertex type `Fin n`, the order may be any permutation. The algorithm filters and deduplicates each row using binary tries on the original IDs. It builds source dictionaries on both orientations of every sibling pair. With $H=\lceil\log_2 n\rceil$ it uses at most $A=H[(n+m')(3(H+1)+1)+n(H+2)+3n]$ logical construction steps. An overlap of rows $i,j$ takes $(2+d_i)(H+1)$ positions including the two row lookups, where $d_i$ is the filtered length. Each position allows one adder column. `Route.trace_le` bounds the logical bits with a record of $2+H+3\lceil\log_2(A+1)\rceil$ bits, plus the column allowance on probes. It uses the sparse schedule at exponent two as an upper bound on lookup counts. It assumes no rank algorithm at exponent two.
* **Modular selection.** A prime trial on $d$ candidates uses words of $b$ bits for residues and $k$ magnitude bits for input cells. Write $P=4(b+1)b$ and $G=4(b+1)k+b+(2b+1)P+2P+2(b+1)$. The upper bound is $d^3G$ columns including the zero-test allowance. The negated reciprocal is shared by all updates in one pivot. Every trial runs on the original candidate IDs, even when reduction lowers rank. `Route.order_selection` composes the dictionary overlap values with these trials and bounds their arithmetic by $G$ times the first line of the displayed bound at $w=3$. Here $k=\lceil\log_2(W+1)\rceil$, and $b$ is the ceiling log of the prime search limit at $(n+1)L(n)$. The separate word product with accumulation costs at most $d^3(P+2(b+1))$ arithmetic columns for all three dimensions at most $d$.
* **Bicliques.** At every leaf reconstruct over the integers using the masked endpoint theorem, then subtract coincidences. With $M\ge1$, $M'=M^{2^p}$ bounds all merged weights. For $a$ surviving paths the radius is $(nM')^{2+a}$. With $B$ the per-residue bound above at $k=p$, `Sieve.all_calls` bounds the entire operation price by $p![2+(p+2)(H+\lceil\log_2 M'\rceil)]B+p!\,p(p^2 n+p+1)$. This counts repeated calls separately. The last term accounts for role multiplications and integer combination operations. Every recursive result and each partial sum of merged branches has magnitude at most $p!(nM'+1)^{2+p}$. For the unit numerator the input length $1+H(2+p)$ suffices. Division by $2p!$ costs that many times $1+\lceil\log_2(2p!)\rceil$ adder columns. `Sieve.finish_spec` proves the zero remainder and quotient. Edge sets are represented by the two directed arcs of every selected edge. The two vertices of degree at least three identify the hubs.

## Reverse storage and four-cycle correction

* `Hier.dual_count` lifts the weight-independent field factors at a prime avoiding the common determinant product. Substituting arbitrary dual weights gives the literal parallel kernel sum with the original width bound. `Tape.storage` and `Tape.stacked_conditioned` implement the reverse pass on an explicit stack with one frame per instruction and at most two saved scalar values per frame. They apply to any supplied program meeting the dual-number specification. This leaves the efficient program construction open.
* `Four.corrected` equates $(\mathrm{tr}(A^4)-2\sum_v d_v^2+\sum_v d_v)/8$ to `Necklace.count 4 N` for symmetric loopless lists, where degrees count distinct neighbors. The two equality events on opposite vertices each contribute the squared-degree sum. Their intersection contributes the degree sum. The formula applies to the rational adjacency trace decomposed in `DyadicCycleCount.fourth_trace`.

* `Binary.early_spec` proves that a binary scan can stop on the first pivot beyond a specified limit, preserving the exact row IDs whenever it finishes. At a split of size $S>1$ use $\lfloor\log_2 S^2\rfloor$ as the pivot limit. The returned basis fits the table budget $2^{d_S}\le S^2$ or the algorithm falls back to a cubic charge and stops descending. Otherwise `Binary.prune_step` chooses the smaller of $S2^{d_S}$ and $m_S q+S q^2$ with $m_S$ counting directed internal incidences and $q$ the smaller occupied count, clamped to one. `Binary.prune_le` bounds the correction prices by $Hn2^d$ under a binary sibling rank bound $d$. This excludes finding the tags, measuring occupancies and implementing the selected corrections.

## Shared input array and word sieve

Sections 16–17 describe the following results. Write $H=\lceil\log_2 n\rceil$ with the Lean convention $H=0$ at zero, and count repetitions in $m'$.

* **Resident input.** An append-only array stores the linked key lists, tries and two directory cells per split. Path copying preserves all older lookups. Both orientations and a separate whole-host index for singleton data share the array. Let $D=2(2^H-1)$, $S=(H+1)[(n+m')(4H+2)+n(2H+1)]+D$ and $a=\lceil\log_2(n+S+1)\rceil$. Construction charges at most $S$ arena transfers, with conservative reservations for the two membership tests. The packed payload including both roots and the counter uses at most $(2S+3)a$ bits. The order and dimensions remain parameters. Decoding gives back the original image. All signed parallel-path totals and the determinant exclusions can be computed from it.
* **Selection.** For $r\ge1$ bounding the ordered sibling ranks, let $U$ denote `Route.accessBound N r` and let $E$ be the preceding modular selection allowance at $w=3$. `Arena.from_lists` bounds the construction and selection charge by $(S+D+U)(1+3a)+U+E$. Each transaction reserves a direction bit, one address and a two-word payload. The $U$ term outside the transfers covers adder columns for intersections. The schedule charges a single query per ordered pair in a batch, assumes its answer is shared across primes and includes the final row-to-basis queries. The proof checks identifiers, probe counts and elimination columns. Section 19 supplies the shared table of query answers and a separate bound for persistent factor payloads. The Section 16 charge omits subsequent assembly and traversal.
* **Signed field sieve.** For a loopless host and signed inputs bounded by $M\ge1$, use $B=(nM)^{2+p}$ from the literal injective sum. Use one list of $s\le T=2+(2+p)(H+\lceil\log_2 M\rceil)$ good primes with product greater than $2B$. This avoids a separate reconstruction at each leaf. `WordSieve.leaves_le` bounds the sum of the abstract leaf prices by $p!T$ times the per-residue budget with $p$ paths. In each prime field let $b$ be the common prime width from `WordSieve.bits`, $P=4(b+1)b$ and $A=2(b+1)$. The external recurrence has $C_0=0$ and $C_{j+1}=C_j+j(jnP+C_j+A)+P+A$. It multiplies merged rows, sums branches and subtracts in residue words.
* **One final CRT.** With $K=1+bT$, keep a shifted residue $x$ and modulus $m$, initially $0,1$. Given answer $y$ at $q$, compute $t=(y+B-x)m^{-1}\bmod q$ and replace $(x,m)$ by $(x+mt,mq)$. `Radix.recover_spec` proves agreement with signed CRT on any valid list. Each step costs $F=12(b+1)K+2A+(2b+2)P+2Kb+K+2K(b+1)$ columns. With $k=\lceil\log_2(M+1)\rceil$, `WordSieve.solve_eq` counts exactly $s[(2+p)n\,4(b+1)k+C_p+F]+K$ columns including signed input reduction and the final offset decode. `WordSieve.from_lists` proves the literal signed injection identity on the packed host. `WordSieve.divideCopies_spec` gives the edge-set count and zero remainder with the separate division charge above. The traversal of the leaf contraction now has a proved count of ring operations and a column price per operation; the other leaf prices are in different units and have not been converted to columns.

## Generated primes, shared intersections and stored factors

Sections 18–19 close the following parts of the previous implementation obligations. Let $c(x)=\lceil\log_2 x\rceil$, using $c(0)=0$, and $F(t)=8(t+1)(c(t+1)+1)$.

* **Marking.** For limit $L$, the array starts with $L+1$ false bits. For every $2\le d\le L+1$, start at $2d$ and mark by addition until past $L$. A scan starting at two recovers exactly the increasing primes. Dyadic grouping bounds repeated writes by $(1+c(L))L$. The table transfer allowance $J(L)=(c(L)+4)L+3$ includes initialization, inspection and output. With $\ell=c(2(L+1)+1)$, the initial doubles, increments and carry comparisons together use at most $Q(L)=2\ell(c(L)+2)L$ adder columns.
* **Two prime lists.** For $W=\max(1,n)$, selection uses one table at $L_0=F((n+1)(H+c(W)+2))$. Each merge with $d$ candidates takes the prefix of length $c(2d!W^d+1)$, preserving the original tie-breaking order. For the final reconstruction let $D$ be the positive product of the absolute selected Gram determinants, $s=c(2B+1)$ and $L=F(s+c(D))$. A second table screens by restoring division. `PrimeTable.find_spec` proves exact agreement with the sorted specification and charges at most $Q(L)+(L+1)c(D+1)(c(L)+1)$ arithmetic columns. The oracle receives primality proofs, so it needs no further primality test. The bound for `Cache.from_lists` adds the columns of the chosen screen to the preceding sieve allowance. Direct screening reads the full denominator magnitude per candidate, so this bound can be quadratic up to logarithms in its bit length. The next section replaces it.
* **Shared arrays.** `Cache.vote` uses an encoded square of overlaps for all its modular trials. It receives no host or query function. `Cache.choose` passes arrays of winning IDs up the tree. Each merge allocates at most $2d+d^2\le3d^2$ candidate, winner and data slots. The final rectangle has one entry per source and winner pair. The total charged slots are bounded by three times the selection and directory reads. `Cache.charge_le` adds at most $3(U+D_0)c(W+1)+Q(L_0)+(1+2c(2(L_0+1)+1))J(L_0)$ to the selection allowance of Section 16, where $D_0=2(2^H-1)$ counts directory cells. This counts the extra payload writes and the selection bank. The index equivalences, enumerations, conversions, reads of the working arrays and the elimination workspace need separate costs.
* **Persistent factors.** Restricting the final rectangle $C$ to the selected rows recovers $G$. The archive stores signed arrays for $C\operatorname{adj}(G)$ and $\det G$ and refers to the filtered host rows by ID. For $b_r=(c(r+1)+c(W))(r+1)+2$, the additional payload uses at most $Hn[H+(r+1)b_r]+D_0 b_r$ bits. The bound counts the payload of the IDs and signed words. Order, shapes, headers, physical allocation and transport beyond the earlier components are excluded. `Cache.openTree_eq` and `Cache.product_eq` recover the field hierarchy and exclusion product without rerunning selection. `Cache.parallel` proves the original signed path sum for arbitrary internal lengths. `Cache.from_lists` proves the literal signed injection sum with separate selection, storage and column bounds. `Cache.divideCopies_spec` gives the normalized edge-set count.

## Tree screening and the exclusion product

Section 20 of the paper describes the following results. Write $\beta(x)=c(x+1)$ for the bit length.

* **Rate.** A multiplication rate $\mu$ is monotone and superadditive (`Batch.Rate`). A product or remainder with operands of total length $N$ is charged $\mu(N)$. `Batch.quasi` proves that $\mu(N)=N(c(N)+1)$ is a rate. The rate is an assumption on the arithmetic. The section on Fermat-ring multiplication below implements multiplication at a rate with one further logarithm. No division routine is formalized.
* **Remainder trees.** For positive moduli $q_1,\ldots,q_\ell$ the balanced tree splits after $\lfloor\ell/2\rfloor$ entries. `Batch.remainders_spec` proves that it returns $y\bmod q_i$ in order at charge at most $\mu(\beta(y)+w)+3c(\ell)\mu(2w)$, where $w=1+\sum_i\beta(q_i)$. The bound covers one product per node, the root reduction and two remainders per node.
* **Screen.** `PrimeTable.batch_spec` reduces $D$ modulo the whole table to $L=F(s+c(D))$ and keeps the nonzero residues. The first $s$ survivors equal the sorted specification. Beyond $Q(L)$ the charge is at most $\mu(\beta(D)+T)+3c(L+1)\mu(2T)+T$ with $T=(L+1)\beta(L)+1$. The last term pays one column per bit of each listed prime for the zero tests. With the quasi-linear rate `PrimeTable.batch_quasi` gives at most $(3c(L+1)+2)X(c(X)+1)$ for $X=\beta(D)+2T$. Direct division costs $(L+1)\beta(D)(c(L)+1)$.
* **Screening parameter.** `PrimeTable.Screening` packages a list function, a bound and a proof of agreement with the specification and of the charge bound. `PrimeTable.direct` is the restoring-division screen and `PrimeTable.tree` is the tree screen for any rate. `Radix.generate`, `Cache.solve`, `Cache.paths`, `Cache.parallel`, `Cache.from_lists` and `Cache.divideCopies` take the screen as an argument. Their statements hold for every screen, and the earlier results are the direct instance. `Radix.generate_fst` shows that the value does not depend on the screen.
* **Exclusion product.** `Cache.exclusion_le` multiplies the two child products, the two stored determinants and the two results at each split. The result is the exclusion product `Sparse.common`. The charge is at most $3H\mu(P+2^H)$, where $P=(2S+3)a+Hn[H+(r+1)b_r]+D_0b_r$ is the bound of `Cache.retained` on the packed host and persistent payload. `Cache.exclusionWeight_le` bounds the leaf weight by the payload plus one bit per leaf of the order tree.

## Tree layout, traffic and control

Section 24 of the paper describes the following results. As in Section 20, write $h$ for the height of a product tree, $w$ for its leaf weight and $\ell$ for the number of moduli.

* **Arrays.** The node products and the residues of a reduction are stored in preorder, one entry per node. A balanced tree has $2\max(\ell,1)-1$ nodes (`Batch.balanced_nodes`). `ModTree.prods_bits` and `ModTree.resids_bits` bound each array by $(h+1)w$ bits. Each level splits the leaves, and a residue is smaller than its product.
* **Traffic.** `ModTree.buildLog` records the bit length of every entry read or written while forming the products, including the copy of each modulus into its slot. `ModTree.descentLog` does the same for the descent, including one final read of each leaf residue. The sums are at most $(2h+1)w$ and $(3h+1)w$, with at most three and five accesses per node. With the root reduction of $y$, `ModTree.accessLog_sum` and `ModTree.accessLog_length` give at most $\beta(y)+(5h+4)w$ bits in at most $8(2\max(\ell,1)-1)+3$ accesses.
* **Words.** An entry of $B$ bits fills $\lceil B/b\rceil$ words of $b\ge1$ bits. `Batch.wordsFor_sum` uses $\lfloor x/b\rfloor+\lfloor x'/b\rfloor\le\lfloor(x+x')/b\rfloor$ and adds at most one word per entry. With $c=\lceil\log_2\ell\rceil$, `Batch.laid_words` bounds each array by $\lfloor(c+1)w/b\rfloor+2\max(\ell,1)$ words and the traffic by $\lfloor(\beta(y)+(5c+4)w)/b\rfloor+16\max(\ell,1)$ words.
* **Charge.** `Batch.laidCost` adds the traffic, an address of $a=\beta((c+1)w)$ bits per access and one control step per entry in each phase and for the root to the arithmetic of `Batch.remainders`. `Batch.laidCost_le` bounds it by $\mu(\beta(y)+w)+3c\mu(2w)+\beta(y)+(5c+4)w+16a\max(\ell,1)+4\max(\ell,1)$. `PrimeTable.laid_spec` shows that the screen with this charge returns the sorted specification. Beyond the marking allowance its charge is at most the bound of Section 20 plus $\beta(D)+(5C+4)T+16(L+1)\beta((C+1)T)+4(L+1)$ with $C=c(L+1)$. With the quasi-linear rate, `PrimeTable.laid_quasi` gives at most $(8C+43)X(c(X)+1)$ for $X=\beta(D)+2T$. `PrimeTable.laidTree` is the corresponding screening procedure, so every theorem that takes a screen applies to it.
* **Exclusion product.** `Cache.exclusionLog` records the reads of the two child products and the two stored determinants, the writes of their products, the second reads, the write of the product of the split and one bit per leaf. `Cache.exclusionLog_sum` bounds the traffic by $4H+1$ times the exclusion weight, and `Cache.exclusionLog_length` counts exactly $10\cdot2^H-9$ accesses. With $A$ address bits per access and one control step per node, `Cache.exclusion_laid` bounds the product, its traffic and its control by $3H\mu(W)+(4H+1)W+10A2^H+2^{H+1}$ with $W=P+2^H$.

Addresses and control steps are charges on these schedules, not steps of a machine model. The next two sections implement the rates for multiplication and division.

## Fermat-ring multiplication

Section 25 of the paper describes the following results. Cells are full-adder cells as in `Bits`. Shifts, wiring and word selection are not counted.

* **Transform.** `Transform.fft` applies radix-2 butterflies to $2^m$ entries of a commutative ring at a root $\zeta$ with $\zeta^{2^{m-1}}=-1$. `Transform.fft_spec` proves that it returns the discrete transform, and `Transform.fft_cost` bounds its charge by $m2^{m-1}c$ for butterflies of charge at most $c$. `Transform.nconv_eq` weights both inputs by powers of $\theta$ with $\theta^n=-1$, transforms them at $\theta^2$, multiplies entrywise and transforms back at $\theta^{2(n-1)}$. Scaled by an inverse of $n\theta^j$, entry $j$ is the negacyclic convolution. `Transform.nconv_mul` identifies it with the product of the two polynomials modulo $T^n+1$.
* **Words modulo $2^K+1$.** `Fermat.minus_spec` subtracts in $2(K+2)$ cells. `Fermat.fold_spec` reduces a word by subtracting its high part, since $2^K=-1$. `Fermat.shift_spec` multiplies by $2^e$ in at most $4(K+2)$ cells, and `Fermat.butterfly_spec` performs a butterfly at a power of two in at most $8(K+2)$ cells.
* **One level.** For $k\ge4$ let $h=\lfloor k/2\rfloor+1$. `Fermat.step` cuts two words below $2^{2^k}$ into $2^h$ pieces of $2^{k-h}$ bits and transforms them modulo $2^{2^{k-h+2}}+1$. It multiplies pointwise by a supplied routine, transforms back and reads the sign of each entry from its top bits. Four interleaved words for each sign are added and folded, and one subtraction combines the signs. When the routine computes every inner product within $c$ cells, `Fermat.step_value` proves that the result is the product modulo $2^{2^k}+1$ within $2^hc+\mathrm{over}(k)$ cells. `Fermat.over_le` bounds $\mathrm{over}(k)$ by $(30k+149)2^k$.
* **Recursion.** `Fermat.mulAt` recurses with a budget of levels. It uses the schoolbook routine `Bits.times` below level four or when the budget is spent, and negation for the operand $2^{2^k}=-1$. `Fermat.mulAt_spec` proves every residue product within the cell recursion `Fermat.cellsAt`. For $v=k-3\ge1$, `Fermat.cellsAt_le` bounds the cells plus $2^k(30v+100)$ by $600v^22^k$. `Fermat.mulMod_spec` gives at most $600(k+1)^22^k$ cells for every $k$.
* **Integer rate.** `Fermat.natMul_spec` multiplies operands below $2^N$ exactly at level $c(N)+1$ within $\mu_F(N)=2400N(c(N)+2)^2$ cells. `Fermat.rate_spec` proves that $\mu_F$ is a rate, and `Fermat.multiplier` packages the routine as a `Batch.Multiplier` for it.
* **Products.** A `Batch.Multiplier` is a multiplication routine with a proved value and a charge bounded by its rate. With it, `ModTree.prodRun_spec` and `Batch.products_run` form the product tree within $c(\ell)\mu(w)$. `Cache.exclusionRun_spec` forms the exclusion product within the charge of `Cache.exclusion_le`, and `Cache.exclusionRun_laid` adds the traffic and control of the previous section. `Batch.products_fermat` and `Cache.exclusion_fermat` instantiate both with the recursion. The latter bounds the exclusion product, its traffic and its control by $3H\mu_F(W)+(4H+1)W+10A2^H+2^{H+1}$.

The rate $\mu_F$ is one logarithm above the quasi-linear instance of `Batch.quasi`. The next section divides with it, and the section on frames charges the memory traffic, addresses, control and frames of the recursion. Shifts and word selection are not charged.

## Newton division and implemented remainder trees

Section 26 of the paper describes the following results. Cells are full-adder cells as in `Bits`. Shifts, constants, complemented operands, bit lengths and word selection are not counted.

* **Newton step.** Let $n=h+k$ with $h\le k$ and $k\ge1$, and let $2^{n-1}\le a<2^n$. `Newton.top` shows that $b=\lfloor a/2^h\rfloor$ satisfies $2^{k-1}\le b<2^k$. For $r=\lfloor4^k/b\rfloor$ and $c=\lfloor ar^2/4^k\rfloor$, `Newton.step` proves $r\le2^{k+1}$ and $aR<4^n<a(R+9)$ for $R=2^{h+1}r-c-1$. Its integer core `Newton.core` rests on $Q(4^n-aR)=(PQ-ar)^2+a((c+1)Q-ar^2)$ with $P=2^h$ and $Q=4^k$. `Newton.fix_spec` adds the missing $\lfloor e/a\rfloor\le j$ units by trial subtraction within $(2j+1)W$ cells on words of $W$ bits.
* **Reciprocal.** `Newton.newton` forms $r^2$, $ar^2$ and $aR$ with a `Batch.Multiplier`, subtracts twice and corrects in at most eight rounds. For a rate $M$, `Newton.newton_spec` proves the exact value $\lfloor4^n/a\rfloor$ within $M(4k+3n+10)+20n+72$ cells. `Newton.recip` recurses on the top $\lceil n/2\rceil$ bits with a budget of $n$ levels. `Newton.recip_spec` gives $\lfloor4^n/a\rfloor$ within $M(32n)+136n$ cells.
* **Division.** For $q>0$ with $N=\beta(q)$ and $K=\beta(x)$, `Newton.divmod` multiplies $x$ by the reciprocal $\lfloor2^{2N+K}/q\rfloor$ of the shifted divisor $2^Kq$ and shifts back. `Newton.approx` shows that this misses $\lfloor x/q\rfloor$ by at most one. One product, one subtraction and one comparison correct it. `Newton.divmod_spec` proves the quotient and the remainder within $\delta(S)=M(36S)+144S$ cells for $S=\beta(x)+\beta(q)$. `Newton.rate_spec` shows that $\delta$ is again a rate, and `Newton.le_rate` that $M\le\delta$. `Newton.divider` packages the routine as a `Batch.Divider`, a division routine with a proved remainder and a charge bounded by its rate.
* **Remainder trees.** `ModTree.modRun` divides each residue by the two child products. Given a multiplier of rate $M$ and a divider of rate $D\ge M$, `ModTree.run_spec` forms the product tree, reduces $y$ at the root and descends. It returns `ModTree.residues` within `ModTree.cost D`. `Batch.remaindersRun_spec` gives the same for `Batch.remainders`. `PrimeTable.batchRun_le` and `PrimeTable.laidRun_le` show that the screens run this way return the lists of `PrimeTable.batch` and `PrimeTable.laid` within their charges at $D$. `PrimeTable.batchTree` and `PrimeTable.laidTreeRun` are the corresponding screening procedures. For any rate $\mu$ with $x(c(x)+1)\le\mu(x)$ for all $x$, `PrimeTable.laid_rate` bounds `PrimeTable.laidColumns` by $(8C+43)\mu(X)$.
* **Fermat instance.** `Fermat.divider` is Newton division on `Fermat.multiplier`, at the rate $\delta_F(S)=86400S(c(36S)+2)^2+144S$. `Fermat.quasi_le` gives $x(c(x)+1)\le\delta_F(x)$. `Batch.remainders_fermat` reduces $y$ modulo every listed positive modulus within $\delta_F(\beta(y)+w)+3c(\ell)\delta_F(2w)$ cells. `PrimeTable.fermatTree` is the screen with the layout of the previous sections, run by these products and divisions. `PrimeTable.fermat_spec` proves that it returns the requested primes within the marking allowance plus $(8C+43)\delta_F(X)$.

Like $\mu_F$, the rate $\delta_F$ is $O(S\log^2S)$, one logarithm above the quasi-linear instance. The section on frames charges the memory traffic, addresses, control and frames of both recursions. Shifts, constants and word selection are not charged.

## Frames of the two recursions

Section 27 of the paper describes the following results. The cells of Sections 25 and 26 are unchanged; this section charges memory traffic, addresses, control steps and the frame stack on the schedule. An access to a word of $B$ bits is charged $B$, one address and one control step. A shift or a word selection is wiring between a load and a store. A constant is not read.

* **Frames of the multiplication.** `Fermat.levelLog` lists the bit lengths of the words a level of `Fermat.mulAt` loads or stores outside its inner products: at most $19\cdot2^h+6h2^h$ words of at most $2^i+1$ bits and $27$ words of at most $2^k+2^i+2$ bits, for level $k$ and inner level $i$. `Fermat.levelSpace` is the frame of a level and `Fermat.spaceAt` the frame stack of a call with a budget of levels, with the inner products of a level sharing one frame. `Fermat.levelSpace_le` bounds a frame by $2^{k+6}$ and `Fermat.spaceAt_lt` proves that every address of a call at level $k$ has at most `addr k` $=k+7$ bits. `Fermat.level_le` bounds the charge of one level by $12k2^k+520\,2^k$ and `Fermat.layoutMod_le` the traffic, addresses and control of `mulMod` by $700(k+1)^22^k$.
* **Framed rate.** `Fermat.framedMul` adds the layout to the cells of `Fermat.natMul`. `Fermat.framedMul_spec` proves the product within $\varphi_F(N)=5200N(c(N)+2)^2$, `Fermat.framedRate_spec` that $\varphi_F$ is a `Batch.Rate` and `Fermat.rate_le_framed` that $\mu_F\le\varphi_F$. `Fermat.framed` packages it as a `Batch.Multiplier`, and `Fermat.natMul_space` bounds the memory of a product of $N$-bit operands by $512N$ bits.
* **Frames of Newton division.** `Newton.levelLog` charges sixty accesses of words of at most $3n+8$ bits to a level of `Newton.recipAt` outside its three multiplications, `Newton.frameAt` the ten words it keeps, `Newton.divLog` the twenty-eight accesses of `Newton.divmod` outside its reciprocal and multiplications, and `Newton.layoutAt` and `Newton.divLayout` the charges. `Newton.frameAt_le` bounds the frames by $200n$, `Newton.frameAt_lt` and `Newton.divSpace_lt` the addresses by `addr n` $=\beta(n)+8$ bits, `Newton.layoutAt_le` the reciprocal by $2250n$ outside its multiplications and `Newton.divLayout_le` a division by $2900S$ for $S\ge1$. `Newton.framedRate M S = M(36S)+3044S` is again a `Batch.Rate` above $M$ (`Newton.framedRate_spec`, `Newton.le_framedRate`), and `Newton.framed` packages a division as a `Batch.Divider` at that rate.
* **The screen with frames.** `Fermat.framedDivider` is Newton division on the framed multiplication. `Fermat.framed_rate_eq` evaluates the common rate $\rho$ of the framed products and remainders to $\rho(S)=187200S(c(36S)+2)^2+3044S$ and `Fermat.framed_quasi_le` shows that $S(c(S)+1)\le\rho(S)$. `Batch.remainders_framed`, `Batch.products_framed` and `Cache.exclusion_framed` form the remainders, the product tree and the exclusion product with both framed recursions. `PrimeTable.framedTree` is the tree screen of Section 24 run by them, and `PrimeTable.framed_spec` proves that it returns the sorted primes avoiding $D$ within the marking allowance $Q(N)$ plus $(8C+43)\rho(X)$, with $N$, $C$ and $X$ as in Section 24.

Every product and remainder of the screen now carries its cells with the traffic, addresses, control and frames of both recursions. Shifts, constants, bit lengths, word selection and wiring are still outside the count, and the frames are a charge on a schedule, not a machine model.

## The ring operations of the leaf contraction

Section 28 of the paper describes the following results. Cells are full-adder cells as in `Bits`; ring operations are additions and multiplications in a commutative ring.

* **Tallied values.** `Hier.Tallied` pairs a ring element with the number of ring operations spent on it. `Hier.addT` and `Hier.mulT` charge one. `Hier.sumT` charges one addition per term after the first and nothing on an empty set, `Hier.prodT` one multiplication per factor after the first, and `Hier.prodOf` nothing for the factors of a stored product.
* **Blocks.** `Hier.entryT` reconstructs a strip entry in $2w-1$ operations at width $w$ and `Hier.pointT` a point of $p$ strips in $\sum_w(2w-1)+p-1$. `Hier.leafT` is the leaf test of `StoredCount`, at most $p+3$ operations per pair (`Hier.leafT_ops_le`). `Hier.factorT` evaluates a block of one strip as the products of its two weighted columns in at most $2wS+2w$ operations, by `Hier.factor_sum`. `Hier.directT` reconstructs the point at every pair of a small block in at most $s\,t\,(\sum_w(2w-1)+p+2)+s(t-1)+s$ operations. `Hier.pairT` evaluates a large block in three stages, the weighted features of both groups once on each shore, the two moment tables and their pairing, each stage reading the earlier ones as stored values, within $(|a|+|b|)(s+t)(X+Y)+4X Y(s+t)+(X+Y)$ operations for index sets of sizes $X$ and $Y$ (`Hier.pairT_ops_le`).
* **The traversal.** `Hier.blockT` is the tallied form of `Hier.rectangle`, with its three regimes, and `Hier.blockT_val` proves its value. `Hier.blockT_ops_le` bounds the operations of a cross block of $p$ strips of width at most $R\ge1$ on shores of total size $S$ by $(10p+20)SR^p$: the small regime $S<R^{\lfloor p/2\rfloor}$ turns the pair sum into one factor of $R^p$, and in the paired regime the two index sets have at most $R^p$ pairs. `Hier.countT` follows `Hier.count`, and an empty vertex list returns zero without charging the additions of a split. `Hier.countT_val` proves that its value is `Hier.count`. `Hier.countT_ops_le` bounds its operations on $S$ vertices at depth $d$ by $S(p+3+d(2(10p+20)R^p+3))$ when every stored strip fits $R$, and `Hier.countT_rate` identifies this number with $S$ times `traversalRate d p R 3`. `Hier.countT_ops_rate` states the bound over the reals. `Hier.storedT` runs the traversal on the kernels that `Sparse.buildOver` stores from a host; `Hier.storedT_ops_le` and `Hier.storedT_ops_rate` prove the same bounds under the width bound $R$ of the sparse plan, so this count is the traversal term of the per-residue bound of the section on signed integer output.
* **Columns.** `Hier.opColumns b` $=2(b+1)(2b+1)$ bounds both the $2(b+1)$ columns of a sum by `Bits.plus` (`Hier.plus_le_columns`) and the $4b(b+1)$ columns of a product by `Bits.times` (`Hier.times_le_columns`) modulo a prime at most $2^b$. `Hier.countT_columns_le` charges the traversal at that price per operation.

The value of the tallied traversal is exact and its count is proved, including the one-path case, whose block of one strip is `factorT`. The choice between the regimes, the memory, addresses and control of the traversal, the access costs of the reduced roles and of the field factors, the output encoding and the normalization of Section 17 are not charged. The section on the sparse plan of a residue charges the modular eliminations and the tile products of the projection in residue words, the support probes at the column price of a count and the path construction at the column price of a ring operation.

## The sparse plan of a residue in residue words

The new module [WordProbes](lean/MathProofs/DyadicRank/WordProbes.lean) charges the support probes; MergeTree, ProjectionCost, Routing, WordPlan and WordProjection split the abstract price of a plan into its membership tests and a probe-free price, and WordBudget charges the plan once, charges every residue and bounds the signed run of at least two residues. Section 29 of the paper describes the following results. Columns are full-adder cells as in `Bits`. The word rate is `gramRate` of the section on generated primes: the cube of reduction, zero tests and elimination arithmetic on words of the width of `wordWidth`.

* **Three prices.** The charge of a batch of a plan is its membership tests plus an elimination charge (`Sparse.charge_eq`), and the bill of a plan is the sum of the two parts (`Sparse.bill_eq`). Each part of a tree is bounded by its own term of the allowance: the tests by $(d+1)\,2r$ times the support mass (`Sparse.tree_tests`, `Sparse.plan_tests`) and the eliminations at exponent $w$ by $(d+1)$ times the row count times $L(n)(2r)^w$ (`Sparse.tree_elim`, `Sparse.plan_elim`). A factor price is its tests plus a probe-free price of the eliminations, the projection overlaps, the tile products, the adjugates and the reconstruction of the stored table (`Sparse.factorPrice_eq`), and that price is at most the elimination term, $r$ times the support mass, the projection bound, the adjugate bound $18\,|I|\,L(n+1)\,r^3$ and the CRT bound $143\,|I|\,L(n+1)^2\,r^3$ (`Sparse.factorElim_le`, `Sparse.adjugatePrice_le`, `Sparse.crtPrice_le`). Across a host, `Sparse.prices_eq` writes the abstract price as the tests of all plans plus the probe-free price; the tests of all plans are at most $(\lceil\log_2 n\rceil+1)\,2r$ times the input length (`Sparse.testsWords_le`, `Sparse.testsWords_total`) and the probe-free price at most $r$ times the input length plus the row rate on every vertex at every level (`Sparse.pricesElim_le`, `Sparse.totalElimPrice`).
* **Support probes.** `Sparse.overlapT` is the overlap of two rows as a tally on the integers: over the left support, the product of one and the stored membership bit of the right support, one multiplication per element and one addition per element after the first. `Sparse.overlapT_val` proves its value and `Sparse.overlapT_ops` its count $|R i|+(|R i|-1)$, at most $2|R i|$ (`Sparse.overlapT_ops_le`). `Sparse.gramT` is the Gram matrix of a batch on tallied values, with the value of `gram` (`Sparse.gramT_val`). The Gram entries of a batch take at most $2\cdot\mathrm{probes}$ ring operations (`Sparse.gramOps_le`), those of all batches of a plan at most twice its membership tests (`Sparse.gramBill_le`) and at most $(\mathrm{depth}+1)\,4r$ times the support mass (`Sparse.gramBill_plan_le`). `Sparse.countColumns W` is $\lceil\log_2 W\rceil+2$: a sum of two counts at most $W$ is exact in $\lceil\log_2 W\rceil+1$ columns by `Bits.adc` (`Sparse.adc_columns`). The word width is at least one (`Sparse.wordWidth_pos`) and one cube of the word rate pays for two such operations (`Sparse.gramRate_two`). `Sparse.probesWords` sums the tallied Gram entries of the plans of both orientations at every split; they are at most twice the tests of all plans (`Sparse.probesWords_le_tests`), so at most $2(\lceil\log_2 n\rceil+1)\,2r\,m'$ columns per $(c(W)+2)$, the closed form `Sparse.probeColumns` (`Sparse.probesWords_columns`), which is within the first term of the probe rate times the input length per cube of the word rate of $|V|+1$ (`Sparse.probeColumns_le`). With the projection overlaps $r\,m'$ per cube, this is within the whole probe term (`Sparse.probeLine_le`, `Sparse.probesWords_columns_le`). The membership bits come from the route, and their trie lookups are charged as in Section 14: a read of a membership trie inspects $\lceil\log_2 n\rceil+1$ nodes (`Route.fetch_cost`, `Sparse.readColumns_le`), one read per membership test at one column per node, so the reads of the plans at every split stay within the lookup columns $(\lceil\log_2 n\rceil+1)\,2r\,m'(\lceil\log_2 n\rceil+1)$ (`Sparse.lookupColumns`, `Sparse.testsWords_lookups`). Two operations on counts and one read fit one cube of the word rate (`Sparse.gramRate_probes`), so the tallies and the reads together stay within the first term of the probe rate times the input length per cube of the word rate of $|V|+1$ (`Sparse.probesColumns_le`) and of the plan of $|V|+1$ (`Sparse.probesColumns_le_plan`), and with the projection overlaps within the whole probe term (`Sparse.probeLine_le`).
* **The projection products.** For supports `R : I → Finset J`, a basis `s` of size $d$, words of $b$ bits and $k$ magnitude bits, `Bits.feed` reduces the overlaps `cross R s` to words and multiplies them by a supplied matrix of words with accumulation. `Bits.feed_val` and `Bits.feed_cost` prove the value and the cost $|I|(d\,4(b+1)k+d^2\,\mathrm{macCost}\,b)$. Every overlap is at most $\max(1,|J|)$ (`Bits.cross_bound`) and fits $k=\lceil\log_2(\max(1,|J|)+1)\rceil$ bits (`Bits.cross_lt`). With the adjugate of the reduced Gram matrix as the supplied words, the result holds the residues of the integer numerator $C\operatorname{adj}(G)$ of the section on sparse factors (`Bits.reduce_numerator`, `Bits.feed_numerator`). `Bits.feed_columns` proves the cost for any supplied words, `Bits.feed_columns_le` the bound $|I|d^2$ cubes for $d\ge1$, and with the adjugate built on words at a characteristic coprime to the determinant of the Gram matrix the fed words are again the residues of the numerator (`Bits.feed_adjugateWords`, Section 31).
* **Every characteristic.** Every prime of a modulus list bounded by the cap $d!W^d$ at size $n$ is at most $2$ to the word width of $n$, whatever the dimension (`Bits.prime_fits_of`). One characteristic costs at most $|I|d^2$ cubes for $d\ge1$ (`Bits.feed_le`), and $|I|d^2\le\lceil|I|/d\rceil d^3$. `Bits.projectWords` runs the products at every prime of the reconstruction list at the word width of $|I|+1$, and `Bits.projectWords_le` bounds their columns by the abstract projection price at the schoolbook exponent times `gramRate` of $|I|+1`. `Bits.projectWords` now runs the products at every prime of the reconstruction list that avoids the determinant of the Gram matrix (`moduli (gram R s).det.natAbs (radius J d)`, of the same length as the unrestricted list; a singular Gram matrix has none), together with the adjugate built on words at that characteristic (`Bits.adjugateWords`, Section 31), in the word width of the plan of $|I|+1$, `planWidth (|I|+1) = 2(|I|+1)`; its primes fit that width (`Bits.prime_fits_det`). It returns, with its columns, the pairs of each characteristic and the fed words (`Bits.WordProjection`): every pair is a characteristic with the words fed by the adjugate on words (`Bits.projectWords_mem`), every characteristic is the prime of a pair (`Bits.projectWords_exists`), and the fed words are the residues of the integer numerator at their prime (`Bits.projectWords_residue`). At an entry, the residue of the first pair at a prime is the residue of the words of all pairs at that prime (`Bits.entryResidue_eq`), so the signed CRT of the fed words at an entry over the characteristics of the basis of a plan, whose Gram determinant is nonzero (`Sparse.plan_det`), is the integer entry (`Bits.wordTable_eq`): the stored integer table of the plan is the signed CRT of the fed words (`Bits.wordTable_table`, `Sparse.cutWordTable_eq`), the word-level analogue of `Sparse.table_eq`. One characteristic costs at most $|I|d^2$ cubes for $d\ge1$ and its adjugate $9d^3$ cubes (`Bits.charWords_le`, together `Bits.characteristic_le`). The columns of the projection are the tile products of every characteristic and the adjugate of every characteristic: the tile products stay within the abstract projection price (`Bits.projectWords_feeds_le`) and the adjugates, charged once for the factor, within the adjugate price `Sparse.adjugatePrice`, nine cubes per characteristic (`Bits.projectWords_adjugates_le`), both at the schoolbook exponent times `gramRate` of the plan of $|I|+1$, and so does their sum (`Bits.projectWords_le`). An empty basis costs nothing.
* **The stored table reconstructed.** `Bits.entryTable` reconstructs one entry of the stored table of a basis from the fed words by the mixed-radix signed CRT of Section 17 (`Radix.recover`), at the word width $b$ of the plan and the width $b\ell+1$ that holds the product of the $\ell$ reconstruction characteristics; `Bits.tableWords` does so per entry, with the columns of the entries. At a plan the value is the stored integer table (`Bits.tableWords_val`, `Sparse.cutTableWords`), and the columns of an entry are $\ell$ steps at the fee of Section 17 and one decode, $\ell\cdot\mathrm{fee}\,b\,(b\ell+1)+b\ell+1$ (`Bits.recover_columns`, `Bits.tableEntryColumns`), at most $23\ell^2+25\ell+1$ cubes of the word rate at any magnitude: a step is $(2b+3)$ products and at most $23(b+1)^2$ columns at the magnitude $\ell+1$, and a cube holds a product and $(b+1)^2$ columns (`Bits.tableEntryColumns_le`). So the reconstruction of the stored table of a basis stays within the CRT price `Sparse.crtPrice`, $23\ell^2+25\ell+1$ cubes per entry, once per basis (`Bits.projectWords_tables_le`); `Sparse.crtPrice_le` bounds that price by $143\,a\,L(n+1)^2\,r^3$ for $a$ rows and a basis of size at most $r$. The accesses of the reconstruction are now charged as in Section 24: per characteristic the read of the fed word, of `b` bits, and the read and the write of the partial residue, of `b\ell+1` bits, then the write of the entry (`Bits.tableLog`, `Bits.tableLog_sum`, `Bits.tableLog_length`). Charging each access its bits, an address of `\alpha` bits and one control step gives the laid entry `Bits.tableEntryLaid`, at most twice the columns of its steps and its decode plus an address and a control step per access, since one step's fee covers the bits it moves (`Bits.tableEntryLaid_le`); so the laid reconstruction of a stored table (`Bits.tableWordsLaid`, the same table) stays within twice the CRT price times the word rate of the plan plus the addresses and control of its accesses, $|I|\,d\,(\alpha+1)(3\ell+1)$ (`Bits.crtAddressPrice`, `Bits.projectWords_tables_laid_le`).
* **One factor and one host.** The word eliminations of a merge cost at most its elimination charge, without the probes, times the word rate (`Bits.merge_elim`), and those of a tree the elimination charge of its batches times the word rate (`Bits.tree_elim_price`); the former bounds by the bill (`Bits.merge_price`, `Bits.tree_price`) follow. `Sparse.factorWords` pairs the basis of `Bits.wordTree` with the sum of the columns of its eliminations and of its projection products. The probe-free factor price `Sparse.factorElim` now includes the adjugate price and the CRT price, and `Sparse.factorElim_le` bounds it by the former terms plus $18\,|I|\,L(n+1)\,r^3$ (`Sparse.adjugatePrice_le`: at most $2d\,L(n+1)$ characteristics and nine cubes each) and $143\,|I|\,L(n+1)^2\,r^3$ (`Sparse.crtPrice_le`). `Sparse.factorWords_spec` proves that the word plan returns the basis of `Sparse.plan` within that price at the schoolbook exponent times `gramRate` of the plan of $|I|+1$. `Sparse.cutWords` and `Sparse.pricesWords` sum the plans of both orientations at every split, and `Sparse.pricesWords_le` bounds them by `Sparse.pricesElim` at the schoolbook exponent times `gramRate` of the plan of $|V|+1$, hence by $r\,m'+nHR_3$ times that rate (`Hier.pricesWords_line`), where the row rate `Sparse.rowRate` now has the terms $18\,L(n+1)\,r^3$ for the adjugates and $143\,L(n+1)^2\,r^3$ for the reconstructions at the schoolbook exponent. `Sparse.factorWords_columns` and `Sparse.cutWords_columns` state the columns of a factor and of a directed cut as the eliminations of its merges, the tile products of its projection at every characteristic, the adjugate of its basis at every characteristic and the reconstruction of its stored table from the fed words, the adjugate and the reconstruction charged once per directed cut, each part within its abstract price (`Sparse.factorWords_feeds_le`, `Sparse.factorWords_adjugates_le`, `Bits.projectWords_tables_le`).

* **The plan once and the word budget.** `Hier.traversalRate_three` evaluates the traversal rate at the schoolbook exponent, and `Hier.liftPath_length` shows that lifting the weights to a field keeps the path count. The plan of the host, `Hier.planColumnsOf`, is the Gram entries of its plans at the column price of a count, the trie lookups of their membership bits at one column per node of a read and the plans in words without them; it depends on the host alone, not on the characteristic or on the weights, and `Hier.planColumnsOf_le` keeps it within the closed-form first line `Hier.planColumns`, the probe columns and the lookup columns (`Sparse.probesColumns_le_plan`) plus $r\,m'$ and the row rate at the schoolbook exponent times `gramRate` of the plan of $|V|+1$. With words of $b$ bits, `Hier.residueColumns` charges one residue at a prime by the words of the stored strips formed from the shared reduction when there are paths to evaluate (`Hier.conversionBudget`, the next section), the path construction and the tallied traversal of LeafTally at $2(b+1)(2b+1)$ columns each; a composite modulus costs nothing, and `Hier.residueTally_val` proves that the tallied traversal has the value of the field run. `Hier.residueBudget` is the natural bound of these counts times the column price, `Hier.residueColumns_le` bounds every residue by it, and one cube of the word rate at any magnitude pays for one ring operation on words of $b$ bits (`Hier.perCube_le_opColumns`). The signed run `Hier.runColumns` is the plan once, the shared reduction of the stored strips to the words of the chosen primes once (`Hier.sharedColumns`, the next section) and every residue of the chosen primes. `Hier.signed_schedule_words` proves the exact signed total with the run at most the plan, the shared reduction and `primeCountBound` times the residue budget (`Hier.runColumns_le`), and `Hier.runColumns_le_budget` and `Hier.signed_schedule_words_budget` bound it by `primeCountBound` times the abstract budget at the schoolbook exponent times the larger of the plan's word rate and the residue cube rate at the magnitude of the stored entries, two rates (the next section); with the remainder tree alone `Hier.runColumns_le_budget_tree` and `Hier.signed_schedule_words_budget_tree` need the third rate, twice the rank bound times `treeCube` over the row rate.

The adjugates at the reconstruction characteristics coprime to the Gram determinant are built on words (Section 31) and charged, once per factor; the separate row-replacement routine also covers singular reductions, although a singular Gram matrix has no reconstruction characteristics. The stored table is reconstructed from the fed words in Section 32, and the stored strips are reduced to the words of every chosen prime there.

## An implemented determinant on residue words

The new module [WordInverse](lean/MathProofs/DyadicRank/WordInverse.lean) implements the determinant of a square matrix over a prime field on residue words. Section 30 of the paper describes the following results. Columns are full-adder cells as in `Bits`.

* **Elimination and expansion.** For a square matrix $A$ of order $d+1$ over a field with a nonzero entry $a=A_{i0}$ in the first column, `Bits.cleared` keeps the pivot row and replaces every other row $k$ by $A_k-(A_{k0}/a)A_i$. `Bits.cleared_det` proves that this keeps the determinant, one row at a time by `Matrix.det_updateRow_add_smul_self`, and `Bits.det_eq_cleared` expands the cleared matrix along its first column by `Matrix.det_succ_column_zero`: the determinant is $(-1)^i$ times $a$ times the determinant of the minor that leaves out the pivot row and the first column. The sign $(-1)^i$ is the word $1$ or $p-1$ (`Bits.signWord`, `Bits.signWord_val`).
* **The words.** `Bits.negRecip` returns the negated reciprocal of a nonzero word and its columns, $(2b+1)\,\mathrm{productCost}\,b$ (`Bits.negRecip_spec`). `Bits.clearedWords` is the cleared minor on words, one `Bits.cell` per entry at $\mathrm{cellCost}\,b$ columns each (`Bits.clearedWords_spec`, `Bits.clearedWords_cost`). `Bits.zeroTest` tests a word of at most $b$ bits by adding it to the all-ones word of $b$ bits with the adder `Bits.adc`: the carry out of the $b$ columns is set exactly for a nonzero word, the constant and the read of the carry being wiring (`Bits.zeroTest_spec`). `Bits.pivotScan` scans a list in an explicit order and stops at the first nonzero word (`Bits.pivotScan_value`, `Bits.pivotScan_mem`), at most $b$ columns per element of the order (`Bits.pivotScan_cost_le`). `Bits.detW` scans the rows of the first column in their order, returns zero when there is none, and otherwise applies `Bits.detStep`: the determinant of the minor, times the pivot, times the sign, at the cost of the pivot search, the columns of the zero tests up to the pivot, the negated reciprocal, the cells, the recursion and two products. `Bits.detW_spec` proves that the value is the determinant and that the cost stays within `Bits.detCost`, the sum over $k\le d$ of the levels $bk+(2b+3)\,\mathrm{productCost}\,b+(k-1)^2\,\mathrm{cellCost}\,b$ (`Bits.detCost_succ`). `Bits.plus_cost`, `Bits.times_cost` and `Bits.cell_cost` show that the columns of a modular sum, a modular product and an elimination cell do not depend on their operands.
* **The rate.** `Bits.detCost_le` bounds the determinant by $3d^3$ cubes of the word rate of Section 15: a level at dimension $k+1$ is at most the growth $(k+1)^3-k^3$ of the cube times $b+(2b+3)\,\mathrm{productCost}\,b+\mathrm{cellCost}\,b$ (`Bits.detLevel_le`), the growth telescopes to $d^3$, and the factor is at most the cube plus twice the product cost, which is within the cube (`Bits.productCost_le_perCube`).

At a characteristic not dividing the determinant the adjugate is the determinant times the inverse; the inverse on words, the adjugates at these characteristics and the restriction of the reconstruction list to them are the subject of the next section.

## The inverse and the adjugates on words

The inverse is implemented in [WordInverse](lean/MathProofs/DyadicRank/WordInverse.lean), the adjugates and the reconstruction lists in the new module [WordAdjugate](lean/MathProofs/DyadicRank/WordAdjugate.lean), and ProjectionCost, Routing, WordProjection, WordProbes and WordBudget carry the new prices. Section 31 of the paper describes the following results. Columns are full-adder cells as in `Bits`.

* **Gauss–Jordan on a field.** For an augmented matrix `M` on `I ⊕ I`, `Bits.gjClearAcc` clears a column of one row against the pivot row with a multiplier, and `Bits.gjStep t i c M` scales row `i` by `t` and clears the column `c` of every other row against the scaled row (`Bits.gjStep_apply`). Each step is left multiplication on both blocks: the left block stays the product of the right block and `A` (`Bits.gjStep_prod`) and the determinant of the right block is scaled by `t` (`Bits.gjStep_det`, by `Matrix.det_updateRow_add_smul_self` and `Matrix.det_updateRow_smul`). The structure `Bits.GJInv` records the invariant of a state: the product identity, a nonsingular right block, a unit in the pivot row of every finished column, pivot rows that are not pending, an injective pivot map off the pending columns, as many pending columns as rows and rows without repetition. The augmented matrix `[A | 1]` satisfies it (`Bits.augment_inv`), a pending row always has a nonzero pending column when `A` is nonsingular (`Bits.GJInv.pivot`: otherwise its row of the left block vanishes and the determinant of the left block, the product of two nonzero determinants, is zero), and one step preserves it (`Bits.GJInv.step`). The run `Bits.gj` processes the rows in order, each on its first pending nonzero column, and stops at a row without a pivot; it keeps the invariant and ends without pending rows or columns (`Bits.gj_inv`), the right block read along the pivot map is a left inverse of `A` (`Bits.GJInv.out`) and so the inverse (`Bits.gj_out`, by `Matrix.inv_eq_left_inv`).
* **The inverse on words.** `Bits.augWords` is `[W | 1]` on words. A scaled row costs `2d` products (`Bits.gjScaleWords`, `gjScaleCost`) and a cleared row `2d` cells with the negated unit as the fourth factor of `Bits.cell` (`Bits.gjClearWords`, `gjClearCost`), so a step at `d` rows costs `gjStepCost b d`, the scaled row and the `d-1` cleared rows, whatever the words (`Bits.gjStepW_columns`), and it is the step on the field matrix (`Bits.gjStepW_spec`). The run `Bits.gjW` takes the rows in their order and scans the pending columns of each row in their order by the zero tests of Section 30 (`Bits.pivotScan`), at most `b` columns per tested word and so per pending column, and stops at a row without a pivot; it is the run on the field matrix (`Bits.gjW_spec`) and, with as many pending columns as rows, costs at most `m·gjStepCost b |I| + b·m²` after `m` rows (`Bits.gjW_cost`). `Bits.invert` reads the right block along the pivot map (`Bits.gjOutW`): `Bits.invert_val` proves that for a nonsingular matrix over a prime field the words are the inverse, and `Bits.invert_cost` that the columns stay within `invertCost b d = b·d² + d·gjStepCost b d`, at most `4d³` cubes of the word rate of Section 15 (`Bits.invertCost_le`).
* **The adjugate at a good characteristic.** Over a field the adjugate of a nonsingular matrix is the determinant times the inverse (`Bits.adjugate_eq_det_smul_inv`, from `Matrix.inv_def`). `Bits.gramWords` reduces the Gram entries of a basis to words in `d²·4(b+1)k` columns (`Bits.gramWords_spec`; the entries fit the magnitude bits, `Bits.gram_lt`); `Bits.gramDetWords` is their determinant on words, within `detCost` (`Bits.gramDetWords_spec`); `Bits.gramInvWords` is their inverse by Gauss–Jordan, the inverse of the reduced Gram matrix at a characteristic coprime to its determinant (`Gram.good_det`), within `invertCost` (`Bits.gramInvWords_spec`); `Bits.scaleWords` scales a matrix of words by a word in one product per entry (`Bits.scaleWords_spec`). `Bits.adjugateWords` composes them: the words are the adjugate of the reduced Gram matrix and the columns stay within `adjugateCost b k d = d²·4(b+1)k + detCost b d + invertCost b d + d²·productCost b`, at most `9d³` cubes of the word rate (`Bits.adjugateWords_spec`, `Bits.adjugateCost_le`). With these words supplied, `Bits.feed` produces the residues of the integer numerator of the projection at every such characteristic (`Bits.feed_adjugateWords`), which closes the adjugates wherever the Gram matrix is nonsingular modulo the characteristic.
* **The reconstruction characteristics.** The reconstruction list of a basis is now `moduli (gram R s).det.natAbs (radius J d)`, the primes of the signed CRT list that avoid the determinant of the Gram matrix; it has the same length as before, since the length of a modulus list does not depend on the denominator (`reconstruction_count`, at most `2d·L(n+1)`), every one of its primes is prime (`Bits.moduli_prime`) and a singular Gram matrix has no characteristics (`Bits.moduli_zero`). The primes that avoid a determinant below the cap at size `n` fit the word width of `planWidth n = 2n` (`Bits.prime_fits_det`): the search limit grows by the binary logarithm of the determinant, at most `n(clog n + clog W)`, and the width parameter doubles. So the plans in words are priced at `gramRate` of the plan of `|I|+1`, `Sparse.adjugatePrice` charges nine cubes per characteristic, `Sparse.factorPrice` and `Sparse.factorElim` include it and the CRT price `Sparse.crtPrice`, `Sparse.factorPrice_le` and `Sparse.factorElim_le` gain the terms `18·|I|·L(n+1)·r³` and `143·|I|·L(n+1)²·r³` (`Sparse.adjugatePrice_le`, `Sparse.crtPrice_le`), the row rate `Sparse.rowRate` gains `18·L(n+1)·r³` and `143·L(n+1)²·r³` at the schoolbook exponent, and the chain `factorWords_spec`, `cutWords_le`, `pricesWords_le`, `pricesWords_line`, `planColumnsOf_le`, `runColumns_le_budget` and `signed_schedule_words` holds with these constants.

* **All characteristics.** For an arbitrary square matrix over a prime field, `Bits.cofactorW_spec` computes adjugate entry $(i,j)$ by replacing row $j$ with unit row $i$ and calling the determinant on words. The identity `Matrix.adjugate_apply` requires no inverse. Summing the actual charges for the $d^2$ entries gives at most $d^2$ times `detCost b d` (`Bits.cofactorWords_spec`). Reducing the Gram matrix once and using this routine takes at most $4d^5$ cubes in total (`Bits.gramCofactorWords_spec`). The fed words give the numerator modulo any fitting prime (`Bits.feed_gramCofactorWords`), even when the determinant vanishes there. These are separate statements. The reconstruction lists and the cubic budget still use only good primes. The uniform construction below reaches exponent three.

* **Cubic adjugate on supplied words.** [Singular](lean/MathProofs/DyadicRank/Singular.lean) proves Section 33. For singular $A$, the number of pending columns locates the first failed row in the augmented run. The right half is a nonzero dependence. Two runs and two scans give $vA=uA^\top=0$ with $v_j,u_i\ne0$. Writing $C=\operatorname{adj}(A)$, replacing row $j$ of the identity by $v$ gives $C_{xj}v_y=v_j C_{xy}$. Transposition gives $C_{xy}=C_{ij}u_i^{-1}v_j^{-1}u_xv_y$, including $C_{ij}=0$. One row replacement supplies the cofactor. With $P=$ `Bits.perCube b k`, the singular branch takes at most $19d^3P$ columns. The determinant, its zero test and the selected branch together take at most $b+22d^3P$ for any square matrix over a prime field with $p\le2^b$ (including order zero), by `Bits.uniformAdjW_spec`. This excludes input reduction, index construction, memory and control.

## The stored strips at every chosen prime

For a singleton list $[p]$ with $0<p\le2^b$, `Hier.singletonLaidColumns_le_budget` bounds the run including the plan and the laid shared reduction by one schoolbook budget times $g$. It requires $g$ at least twice the plan rate and at least $2P+2a+2$ for the residue cube rate $P$ at the stored entry width and address width $a$. Charging the plan at $g/2$ leaves two quarters of the row allowance for reduction and conversion. This is a column bound, independent of whether one modulus suffices for reconstruction.

The module [WordStrips](lean/MathProofs/DyadicRank/WordStrips.lean), now after the framed recursions, reduces the stored strips of a host to the words of every chosen prime once for the whole signed run and forms the words of each residue from that reduction, and WordBudget charges the plan and the shared reduction once and bounds the signed run. Section 32 of the paper describes the following results. Columns are full-adder cells as in `Bits`.

* **Hierarchy fold.** `Sparse.entriesColumnsOf` adds both directed charges at each split. `Sparse.entriesColumnsOf_le` lifts a bound of $C$ per entry, amortized over a directed cut, to $rndC$ columns. The three reduction charges use `Sparse.cutEntriesColumns_le` on signed numerators. The strip conversion retains its list length and one reciprocal per nonempty basis. All four hierarchy bounds use the same induction.
* **Stored entries.** For every directed cut at every split, the archive stores the numerator of its projection, one integer per vertex of the source shore and element of the basis, and the determinant of the Gram matrix of the basis; `asStrip` reads them and the boards of Section 19 store them. At a prime $p\le2^b$ of the chosen list, the word of a stored entry $z$ is formed from its residue $a$ at that prime by one negation of a negative entry and one product by the reciprocal of the determinant word (`Sparse.entryWordOf`): the word is the residue of $z$ divided by the residue of the determinant (`Sparse.entryWordOf_spec`), in at most two products (`Sparse.entryWordOf_columns`). The reciprocal is the power $p-2$ of the reduced determinant, $4(b+1)k+2b\,\mathrm{productCost}\,b$ columns, once per directed cut whose basis is nonempty (`Sparse.inverseWord_spec`, `Sparse.inverseWord_columns`). At the $j$-th prime of a list of positive moduli, that prime being coprime to the determinant, the entry of the stored strip at a vertex of the source shore is the sum over the basis of these words, formed from the shared reduction at that prime (`Sparse.entryWordAt`), times the binary column (`Sparse.asStrip_entry_words`). The binary columns are read from the host by identifier.
* **Magnitude and count.** `Sparse.entryBits V r` is $\lceil\log_2(\mathrm{radius}(r)+1)\rceil$: every numerator entry of a basis of size at most $r$ is bounded by the radius at $r$ (`Sparse.numerator_lt_entryBits`) and the determinant of the Gram matrix of a nonempty basis by the radius at its size (`Sparse.det_lt_entryBits`). `Sparse.stripEntries` counts the stored entries of the hierarchy, at most $r$ times the vertices times the depth at rank bound $r$ (`Sparse.stripEntries_le`), the bound of the boards of Section 19. The words of a directed cut at one prime cost per stored entry at most two products, with the determinant and its reciprocal paid by the entries of the cut: at most one cube of the word rate per stored entry (`Sparse.cutStripColumns_le`), so the words of all stored strips of a host at depth $d$ cost at most $r\,n\,d$ cubes of the word rate at the magnitude of the stored entries (`Sparse.stripColumns_le`).
* **The direct reduction on words.** `Sparse.reduceCube b k` is `4(b+1)k`, the columns of `Bits.reduce`: one pass over the magnitude bits on words. `Sparse.directWord` reduces the magnitude of an entry at a prime to its residue (`Sparse.directWord_eq`) and `Sparse.entryDirect` does so at every prime of a list (`Sparse.entryDirect_words`), keeping the sign of the entry (`Sparse.entryDirect_sign`) at `Sparse.reduceCube b k` columns per prime of the list (`Sparse.entryDirect_columns`), one cube of the word rate (`Sparse.reduceCube_le_perCube`).
* **The shared reduction.** Per stored entry, the reduction takes the cheaper of two routes (`Sparse.entryShared`): one remainder tree of Section 26 over the magnitude of the entry, run by the framed recursions of Section 27 (`Sparse.entryResidues`, `Batch.remaindersRun` with `Fermat.framed` and `Fermat.framedDivider`), which returns its word at every prime of the list (`Sparse.entryResidues_words`) within the bound of `Batch.remainders_framed` (`Sparse.entryResidues_columns`) and so within `treeCube b k T` for at most `T` primes of at most `2^b` bits and an entry of at most `k` magnitude bits (`Sparse.entryResidues_le`): the framed rate `ρ` at the total length `k+T(b+1)+1` plus three times `⌈log₂T⌉` times `ρ` at twice that length, one reduction per entry at the total length of the list (`treeCube` is positive and monotone in the count of primes, `Sparse.treeCube_pos`, `Sparse.treeCube_mono`); or the direct reduction at every prime. The cheaper cube `Sparse.sharedCube b k T` is the smaller of `treeCube b k T` and `T` times `Sparse.reduceCube b k` (`Sparse.sharedCube_le_tree`, `Sparse.sharedCube_le_direct`), at most `T` cubes of the word rate (`Sparse.sharedCube_le_cube`) and monotone in the count of primes (`Sparse.sharedCube_mono`). The two bounds depend on the widths alone, and the route with the smaller bound is taken; both routes return the residues of the magnitude with the sign of the entry (`Sparse.entryShared_words`, `Sparse.entryShared_sign`), and the columns of the entry are within the cheaper cube of its list (`Sparse.entryShared_le`). `Sparse.residueAt` reads the word of the `j`-th prime (`Sparse.residueAt_eq`). `Sparse.cutSharedColumns` sums the shared reductions of the stored entries of a directed cut, at most one cheaper cube per stored entry (`Sparse.cutSharedColumns_le`), and `Sparse.sharedColumnsOf` those of the hierarchy, at most `r n d` cheaper cubes (`Sparse.sharedColumnsOf_le`), at most `r n d` cubes of the word rate per prime of the list (`Sparse.sharedColumnsOf_le_cube`) and, by the tree alone, at most `r n d` `treeCube`s (`Sparse.sharedColumnsOf_le_tree`).
* **The layout of the direct reduction.** Per prime the direct reduction reads the magnitude, of `k` bits, and writes the word, of `b` bits (`Sparse.directLog`, `Sparse.directLog_sum`, `Sparse.directLog_length`). An access to a word is charged its bits, one address of `a` bits and one control step, as in Section 24: `Sparse.entryLaid` is the direct reduction with that layout, `T(4(b+1)k+k+b+2(a+1))` columns for `T` primes (`Sparse.entryLaid_columns`), the same words and sign (`Sparse.entryLaid_words`, `Sparse.entryLaid_sign`), at most two cubes of the word rate and twice the address width plus two per prime (`Sparse.entryLaid_le`). `Sparse.cutLaidColumns` and `Sparse.laidColumnsOf` sum it over a directed cut and over the hierarchy, at most `r n d` times `T(2·perCube+2a+2)` (`Sparse.cutLaidColumns_le`, `Sparse.laidColumnsOf_le`).
* **The layout of the remainder-tree route.** The tree route is laid out the same way: per entry the read of the magnitude, of `k` bits, and per modulus the read of the modulus, of `b+1` bits, and the write of its residue word, of `b` bits (`Sparse.treeLog`, `Sparse.treeLog_sum`, `Sparse.treeLog_length`), so its laid cube is `treeCube` plus `k+T(2b+1)` bits and `2T+1` accesses (`Sparse.treeLaidCube`, `Sparse.entryTreeLaid`, `Sparse.entryTreeLaid_words`, `Sparse.entryTreeLaid_sign`, `Sparse.entryTreeLaid_le`), against `Sparse.directLaidCube` for the laid direct route. The laid shared reduction takes the route with the smaller laid bound (`Sparse.entrySharedLaid`, `Sparse.laidCube` the cheaper of the two, `Sparse.laidCube_le_tree`, `Sparse.laidCube_le_direct`, monotone in the count of moduli `Sparse.laidCube_mono`); both routes return the residues of the magnitude with the sign of the entry (`Sparse.entrySharedLaid_words`, `Sparse.entrySharedLaid_sign`) within that cube (`Sparse.entrySharedLaid_le`), which is at most two cubes of the word rate and twice the address width plus two per modulus (`Sparse.laidCube_le_cube`). `Sparse.cutLaidSharedColumns` and `Sparse.laidSharedColumnsOf` sum it over a directed cut and over the hierarchy: at most `r n d` cheaper laid cubes (`Sparse.laidSharedColumnsOf_le`), hence at most `r n d` times `T(2·perCube+2a+2)` (`Sparse.laidSharedColumnsOf_le_cube`) and at most `r n d` laid tree cubes by the tree alone (`Sparse.laidSharedColumnsOf_le_tree`).
* **The run with the layout of both routes.** `Hier.laidSharedColumns` charges the laid shared reduction of the stored strips of a host, at most `r n d` cheaper laid cubes (`Hier.laidSharedColumns_cube_le`) and, by the laid direct route, within a quarter of the row rate over the host for every prime of the list at any rate `g` above two cubes of the word rate and twice the address width plus two (`Hier.laidSharedColumns_direct_le`). The run with that layout, the plan once, the laid shared reduction once and the residues of the list (`Hier.runLaidColumns`, `Hier.runLaidColumns_le`), stays for at least two primes within their number times the abstract budget at the schoolbook exponent times any rate above the plan's word rate and that laid price (`Hier.runLaidColumns_le_budget`), and over the chosen primes within the prime count bound times the budget times the larger of the two (`Hier.signed_schedule_words_budget_laid`): the two-rate bound of the run, now with the traffic, the addresses and the control of whichever route the shared reduction takes.
* **The residue and the run.** `Hier.conversionBudget` is the words of the stored strips of a host when there is at least one path to evaluate and nothing without a path, since the strips are not read; `Hier.residueColumns` charges it before the path construction and the tallied traversal. The words of a residue, the rank bound per vertex and level at the cube rate, are at most a quarter of the row rate over the host at any rate `g` above the cube rate, since four times the rank bound is within the adjugate term `18 L(n+1)r³` of the row rate (`Hier.rowRate_four_le`, `Hier.conversionBudget_le`). `Hier.sharedColumns` is the charge of the shared reduction of the stored strips of the host; it is at most `r n d` cheaper cubes (`Hier.sharedColumns_cube_le`), hence at most half the row rate over the host at rate `g` whenever twice the rank bound times the cheaper cube is within the row rate at `g` (`Hier.sharedColumns_le`), the row rate being positive (`Hier.rowRate_pos`), and by the direct reduction at most `T` times a quarter of the row rate over the host at rate `g` above the cube rate (`Hier.sharedColumns_direct_le`). The abstract budget pays the whole first line at every residue; the word run pays the plan once, the shared reduction once and every residue within a quarter of the row rate plus the path and traversal part (`Hier.pathPart` is that part; `Hier.runColumns_le`, `Hier.residueColumns_le` and `Hier.conversionBudget_le` state the three bounds), and for at least two residues the signed run, the plan once, the shared reduction once and the residues of at most `T≥2` primes, stays within `T` times the abstract budget at the schoolbook exponent times any rate `g` above the word rate of the plan of `|V|+1` and the residue cube rate at the magnitude of the stored entries (`Hier.runColumns_le_budget`): two rates, since the shared reduction takes the cheaper route and by the direct reduction is one cube of the word rate per stored entry and per prime. In particular the run over the chosen primes of at most `b` bits stays within the prime count bound times the budget times the larger of the two rates (`Hier.signed_schedule_words_budget`). With the remainder tree alone the same bound holds at any rate `g` above the word rate of the plan, the residue cube rate and twice the rank bound times `treeCube` over the row rate (`Hier.runColumns_le_budget_tree`, `Hier.signed_schedule_words_budget_tree`): the former three-rate bound. The prime count bound is never below two (`Hier.primeCountBound_two`). The single-residue case is still not within the abstract budget, whose first line the plan and the shared reduction use.
* **The run without the sharing.** `Hier.residueDirectColumns` charges one residue at a prime by the laid direct reduction of the stored strips at that prime, with the layout of address width `a`, when there are paths to evaluate, then the words of the strips, the path construction and the tallied traversal; a composite modulus costs nothing. `Hier.residueDirectBudget` bounds it (`Hier.residueDirectColumns_le`, `Hier.residueDirectColumns_sum_le`): the conversion `Hier.directConversionBudget` is three cubes of the word rate and twice the address width plus two per stored entry, within a quarter of the row rate over the host at that price (`Hier.directConversionBudget_le`). `Hier.laidColumns` is the laid direct reduction of the stored strips of the host at a list of primes, at most `r n d` times `T(2·perCube+2a+2)` (`Hier.laidColumns_le`). The run `Hier.runDirectColumns`, the plan once and the residues of a list of primes, stays within the plan once and the number of primes times the direct residue budget (`Hier.runDirectColumns_le`), and for at least two primes within their number times the abstract budget at the schoolbook exponent times any rate above the word rate of the plan and three cubes of the word rate at the magnitude of the stored entries plus twice the address width and two (`Hier.runDirectColumns_le_budget`); over the chosen primes this is the prime count bound times the budget times the larger of the two, with the exact signed total (`Hier.signed_schedule_direct_budget`).

The remainder tree at the framed rate `ρ(S)=187200S(⌈log₂36S⌉+2)²+3044S` is the dearer route on every grid of the independent check below: its constant is large against a cube of the word rate, and its products grow with the list. Its bound `treeCube` is kept as the alternative for wide lists, and the bound of the run takes the larger of two rates. Both routes now carry the layout of their arrays, and the choice between them is made by the laid bounds; on the grids of the independent check below the laid tree route is never the cheaper one, costing $1.14\cdot10^5$ to $6.63\cdot10^8$ times the laid direct route. The memory, addresses and control of the plan, of the words formed from the residues and of the traversal, the other regime selections, and the encoding and normalization of Section 17 are still not charged.

Sections 21–23 of the paper describe the following results. Let $A$ be the adjacency matrix of symmetric loopless lists and $d_v$ the number of distinct neighbors of $v$.

* **Kernel identity.** `CycleKernel` treats closed walks of any length $k$. A walk without equal neighbors has a loopless partition of the positions as its kernel. A list of shapes gives one representative for each orbit under the $2k$ rotations and reflections. Each representative carries its Möbius weight times its orbit size. Given a `CycleKernel.Table`, `CycleKernel.pattern_eq` proves that the weighted kernel tests, summed over all motions and representatives, equal $2k$ times injectivity. The table checks the identity on one labeling per orbit. Its certificate moves every loopless labeling by least positions onto one of them by a motion. A motion only permutes the tests (`CycleKernel.pattern_turn`), and replacing each value by the least position carrying it leaves them unchanged. `CycleKernel.canon_mem` places the result among the labelings by least positions, one per partition. `Six.table`, `Seven.table` and `Eight.table` decide 12, 20 and 81 labelings and certificates for 41, 162 and 715 labelings by kernel reduction, without native code. Six positions have 41 loopless partitions in 12 orbits, seven have 162 in 20 and eight have 715 in 81. The eight-position labelings are checked in three parts of 27.
* **Restricted sums.** A rotation or reflection preserves walk weights for a symmetric matrix (`CycleKernel.walk_turn`). `CycleKernel.labeled_eq` therefore writes the labeled $k$-cycle count as the signed sum of the walk sums restricted to the representatives.
* **Quotient graphs.** `CycleKernel.hom_folds` evaluates a restricted sum as the homomorphism sum `CycleKernel.ghom` of a graph on the blocks, for a symmetric matrix with idempotent entries. Its hypothesis `CycleKernel.Folds` is decidable. It gives each position a block and each block a chosen position. The equations must stay inside the blocks and join each position to its block’s chosen one. The edge list must name each pair of blocks met by consecutive positions exactly once. The proof reindexes the walks by the blocks and collects repeated edges by idempotence (`CycleKernel.walk_folds`).
* **Six-cycle closed forms.** For a symmetric matrix with idempotent entries, `Six.hom_nil` through `Six.hom_02241335` evaluate the restricted sums as $\mathrm{tr}(A^6)$, $\sum_v d_v(A^4)_{vv}$, $\sum_v(A^3)_{vv}^2$, $\mathrm{tr}(A^4)$, $\sum_{u,v}d_uA_{uv}d_v$, $\sum_{u,v}A_{uv}(A^2)_{uv}^2$ twice, $\mathrm{tr}(A^3)$ twice, $\sum_v d_v^3$, $\sum_v d_v^2$ and $\sum_v d_v$. These are the ten shapes of the census below with the same aggregate coefficients.
* **Seven-cycle closed forms.** `Seven.hom_nil` through `Seven.hom_02251436` evaluate the 20 restricted sums. They give $\mathrm{tr}(A^7)$, $\sum_v d_v(A^5)_{vv}$, $\sum_v(A^3)_{vv}(A^4)_{vv}$, $\mathrm{tr}(A^5)$ and $\sum_{u,v}A_{uv}(A^2)_{uv}(A^3)_{uv}$ twice. They also give $\sum_v d_v^2(A^3)_{vv}$, $\sum_{u,v}d_uA_{uv}d_v(A^2)_{uv}$, $\sum_{u,v}d_uA_{uv}(A^3)_{vv}$ and $\sum_{u,v}A_{uv}(A^2)_{uv}^3$. The remaining sums are $\sum_v d_v(A^3)_{vv}$ four times, $\sum_{u,v}A_{uv}(A^2)_{uv}^2$ three times and $\mathrm{tr}(A^3)$ three times. Each representative lists its surviving positions in the summation order of its closed form. One row also uses the symmetry of $A^3$ (`Seven.pow_three_comm`). The twelve resulting shapes and their hom counts are those listed in the [C₇ packet](research/rational-boundary-tensors-c7/PROOF.md). The aggregate coefficients equal the partition coefficients in its `C7.log`.
* **Eight-cycle quotients.** `Eight.fold_nil` through `Eight.fold_020406131517` fold the 81 restricted sums onto 35 quotient graphs, each by a kernel decision of `CycleKernel.Folds`. The graphs range from the octagon to a single edge and include $K_4$, $K_{2,3}$, $K_{2,4}$ and four further theta graphs. Their aggregate coefficients equal the 35 quotient coefficients logged in `VERIFY-PORTABLE.log` of the [C₈ packet](research/rational-cut-rank-c8/PROOF.md).
* **Corrected counts.** `Six.corrected` proves that `Necklace.count 6 N` is one twelfth of $\mathrm{tr}(A^6)-6\sum_v d_v(A^4)_{vv}-3\sum_v(A^3)_{vv}^2+9\sum_{u,v}A_{uv}(A^2)_{uv}^2+6\,\mathrm{tr}(A^4)-4\,\mathrm{tr}(A^3)+4\sum_v d_v^3+3\sum_{u,v}d_uA_{uv}d_v-12\sum_v d_v^2+4\sum_v d_v$. `Seven.corrected` proves that `Necklace.count 7 N` is one fourteenth of $\mathrm{tr}(A^7)-7\sum_v d_v(A^5)_{vv}-7\sum_v(A^3)_{vv}(A^4)_{vv}+7\,\mathrm{tr}(A^5)+21\sum_{u,v}A_{uv}(A^2)_{uv}(A^3)_{uv}+14\sum_v d_v^2(A^3)_{vv}+7\sum_{u,v}d_uA_{uv}d_v(A^2)_{uv}+7\sum_{u,v}d_uA_{uv}(A^3)_{vv}+7\sum_{u,v}A_{uv}(A^2)_{uv}^3-77\sum_v d_v(A^3)_{vv}-28\sum_{u,v}A_{uv}(A^2)_{uv}^2+56\,\mathrm{tr}(A^3)$. `Eight.corrected` proves that `Necklace.count 8 N` is one sixteenth of `Eight.closed`, the signed sum $\sum_F c_F\hom(F,A)$ over the 35 graphs with the coefficients of Section 23.

## Tranche 23 · Grid arithmetic and candidate union

* [SevenProduct](lean/MathProofs/DyadicRank/SevenProduct.lean) splits the indices of a power-of-two side into consecutive halves. Seven recursive calls share their results. The recurrence counts one multiplication at the scalar base and 18 block additions or subtractions per internal node. For $m=\lceil\log_2 d\rceil$, zero padding and cropping give the exact square product with $T(m)+6\cdot 4^m=7\cdot 7^m$. For positive dimensions, `SevenProduct.read_grid` and `SevenProduct.grid_rate` prove readback of $AB+C$ and a bound of $7\cdot 2^w$ times the tiled price for $w\ge0$, $7\le2^w$. This covers the ring operation count at $\log_2 7$ on supplied operands.
* [CandidateIndex](lean/MathProofs/DyadicRank/CandidateIndex.lean) scans from the right, retaining the last occurrence of every key. For arrays of combined length $L$, the union has no duplicates and uses at most $L(L-1)/2$ equality tests. Array access and linear search are inverse on the resulting keys. This separate merge does not yet replace the abstract enumeration in selection.

## Tranche 24 · Residue words, selection and reconstruction

* [SevenWords](lean/MathProofs/DyadicRank/SevenWords.lean) evaluates Section 34 on natural representatives modulo a prime $p\le2^b$. Addition uses $A=2(b+1)$ columns, multiplication $M=4(b+1)b$, and subtraction $P=M+A$ via multiplication by $p-1$. The static charge is $M$ at a scalar leaf and seven child charges plus $(12A+6P)4^j$ for a split into side $2^j$. With cropping and accumulation, the grid charge is at most $7\cdot2^w P$ times the tiled price for $w\ge0$ and $7\le2^w$. Readback accepts any correct square word routine. The generic budget lemma needs a supplied per-tile bound including accumulation.
* [SlotSelection](lean/MathProofs/DyadicRank/SlotSelection.lean) packs the overlap square with the two explicit position maps and filters the merged array by the ballot result. The selected set, reads, adder and algebra counters match the original recursive execution. On a duplicate-free list the comparisons in duplicate elimination are at most twice the reads. On a resident panel the signed board with distinct source rows and selected columns decodes to the Gram determinant and integer table. The archive still uses its original layout.
* [WordProjection](lean/MathProofs/DyadicRank/WordProjection.lean) adds a determinant-independent numerator route. For radius $B$ use $\operatorname{moduli}(1,B)$ and $b=\operatorname{wordWidth}(d+1,\operatorname{limit}(J))$. At every prime the Gram reduction, uniform adjugate and feed give the numerator residue, with the three charges bounded in `Bits.uniformFeed_spec`. Mixed-radix recovery returns each integer numerator at `tableEntryColumns` by `Bits.recoverAny_spec`, including for singular Gram matrices. The signed run and its budget have not been switched to this route.

## Tranche 25 · A smaller grid exponent and a signed traversal

This records the previous implementation. Tranche 26 below supersedes the setup, archive and width limitations.

* [Rank48](lean/MathProofs/DyadicRank/Rank48.lean) uses the [Dumas–Pernet–Sedoglavic decomposition](https://arxiv.org/abs/2506.13242), Section 5 and Appendix A, with [PLinOpt coefficient data](https://github.com/jgdumas/plinopt/tree/master/data) named 4x4x4_48_rational_{L,R,P}.sms. Store rows of twice L, R and eight times the transpose of P. The kernel reduces the packed equality with ordinary Lean decision and proves signed digit uniqueness at base 16384. The 4096 coefficients are those of 16 times multiplication. The recursion uses supplied words for the scaled left and right coefficients and the output coefficients divided by 16 in the field. Each split uses 48 shared products and 2304 multiply-adds per child lane. For M and P of Section 35 the exact static recurrence solves to V(m) + 72·16^m P = 48^m (M+72P). Including padding, cropping and accumulation the column bound is the tiled price times 73·4^w P when w ≥ 0 and 4^w ≥ 48. Lean checks w = 14/5 and 2^w < 7. For binary multiplication supply an odd prime strictly larger than the inner length and use its width. The low bit is free wiring. Generating the auxiliary prime or constants and implementing sharing in memory are outside that charge.
* [GridMoments](lean/MathProofs/DyadicRank/GridMoments.lean) forms weighted strip-group matrices and reads their rectangular products, returning zero for empty inner dimensions. Both shores feed the entrywise contraction. The path traversal agrees with the stored sum for either diagonal convention. It always pairs the two groups and takes the shore size as inner length. It does not implement the three cost regimes of the target schedule.
* [SlotArchive](lean/MathProofs/DyadicRank/SlotArchive.lean) records the signed boards with their slot orders, recovers the same common divisor product and opens the same field hierarchy. The odd-prime oracle uses grid moments. At two it uses the original count. The signed path result from compiled lists agrees with the integer total for bounded weights. The counter in this equality covers setup and CRT only. This archive still forms the board numerator by the matrix expression of Section 35.
* [SchurWords](lean/MathProofs/DyadicRank/SchurWords.lean) returns determinant, rank and adjugate on side 2^m for prime-field words with a static bound (4b+26)·7^m P. The input promise recurses on the leading block A and the Schur complement, requiring A invertible at every split. A singular final scalar is allowed. Adding one to the last diagonal entry then repairs the matrix. The last row and column of the repaired inverse and its determinant give the original adjugate. General pivot selection and larger nullity remain open at this rate.
* [UniformTable](lean/MathProofs/DyadicRank/UniformTable.lean) forms the entire integer numerator with one list of uniform feeds and one laid CRT per entry. Section 37 gives the bound in Bits.uniformBudget. The cubic adjugate runs once per prime. This proof assumes supplied supports and is separate from the slot archive.
* [WidthWords](lean/MathProofs/DyadicRank/WidthWords.lean) uses structural bit lengths and a header of k bits, the sum of the lengths of the lengths of n and R and the length of p. Word halving, multiplication and carry comparison add 2k + 2k·length(p) columns to compile_spec. Extraction of lengths, wiring and physical plan storage remain outside the model.

## Tranche 26 · Guarded elimination and slot injection

* [FastSchur](lean/MathProofs/DyadicRank/FastSchur.lean) specializes the parameterized Schur proof to the padded rank-48 multiplier. Pairing dyadic levels bounds both solves, the zero test, repair and output by $(8b+3442)48^{⌊m/2⌋}P$ on admissible inputs of order $2^m$, with $16≠0$ in the field.
* [PivotGuard](lean/MathProofs/DyadicRank/PivotGuard.lean) tests the recursive promise on words. Charging both recursive checks and a full solve at each internal node gives a combined accepted-branch bound of $(28b+12022)48^{⌊m/2⌋}P$ before coefficient setup. The guard and solve need no cross-call sharing. The adaptive result holds at odd primes for arbitrary matrices and arbitrary canonical witness words.
* [RankCertificate](lean/MathProofs/DyadicRank/RankCertificate.lean) checks $LAR=D_S$ and $UD_SV=A$ on words, where $D_S$ is the diagonal mask of a supplied subset. Rank normal form proves witness existence. The two inequalities force rank $|S|$. A deficit of at least two forces zero determinant and adjugate. Without such a certificate the fallback uses the existing pivot scan, determinant and general adjugate. The certificate check takes four square products and equality tests. It does not find witnesses or give a subcubic worst-case bound.
* [RankSetup](lean/MathProofs/DyadicRank/RankSetup.lean) reduces five-bit magnitudes and forms the reciprocal of 16 for the scaled coefficient words. For binary squares of side $d$, the marked sieve through searchLimit$(d+18)$ finds a prime above $d+16$. The combined product uses its own width and generated coefficients. The square bound excludes this setup and physical sharing.
* [SlotArchive](lean/MathProofs/DyadicRank/SlotArchive.lean) now reads supports by a dense trie scan and packs the uniform table into each signed board. The per-panel charge in saveRun_spec covers the feeds and CRT alone. [SlotSieve](lean/MathProofs/DyadicRank/SlotSieve.lean) reuses the reopened factors for the injection leaves, with grid moments at odd primes and the original count at two. The signed total and normalized edge-set count follow on compiled lists. The sieve counter omits leaf contraction.
* [WidthWords](lean/MathProofs/DyadicRank/WidthWords.lean) counts the canonical bit lists for $n,R,p$ and the first two lengths with ripple increments. Each input $x$ contributes at most size$(x)$ times size$(\mathrm{size}(x))$ columns. List delimiters, wiring, counter widths and memory remain structural.

## Tranche 27 · Four recursive pivots

[Quadrants](lean/MathProofs/DyadicRank/Quadrants.lean) takes a square of order $2^m$. No witnesses or leading-block conditions are inputs. Each pivot uses the recursive generalized inverse of the current quadrant, embedded in the transposed position. The update $H-HXH$ clears that quadrant. After four steps the residual vanishes. The return step $X+(I-XH)Y(I-HX)$ yields both $AGA=A$ and $GAG=G$. The range of $H$ splits as the direct sum of the ranges of $HX$ and the residual. The first summand has the pivot rank. Thus the sum of child ranks is exact even in small characteristic. The separate projector trace recovers rank modulo the prime.

* `joint_ok` returns the generalized inverse and natural rank on words. `odd_joint` uses generated rank-48 coefficients. `total_work` bounds a static schedule of four child calls and three parent layers plus a final layer by $(8b+148000)48^{⌊m/2⌋}P$. This counts modular arithmetic with named products shared. Natural rank additions and comparisons, physical access, setup and realization of sharing are outside this recurrence.
* `outer_ok` uses a nonzero column of $I-GA$ and a nonzero row of $I-AG$ and a determinant after a single entry increment. It applies to every singular square. Over the binary field full rank gives the determinant bit. `bitAll_ok` therefore recovers determinant, rank and adjugate by at most two joint calls. `liftKernel` uses the root auxiliary prime and width for every descendant. `binaryWork_le` bounds twice the static schedule at that width. The code does not meter the scans or prove a complete cost for the binary routine.

## Tranche 28 · Original pivot indices

[Original](lean/MathProofs/DyadicRank/Original.lean) pads an $a$ by $c$ matrix to order $2^{\lceil\log_2\max(1,a,c)\rceil}$. Cropping in reverse dimensions gives a reflexive inverse of the same rank. The zero tests on its columns and rows recover two sets of original indices. The support bound uses the four child ranks and the expansion of the return expression. Restricting the identity $GAG=G$ to the surviving summands proves that the selected minor has rank and both dimensions equal to the input rank. This does not prescribe the same order or tie breaking as the archive ballot.

[CountPivots](lean/MathProofs/DyadicRank/CountPivots.lean) uses the inverse-only recursion. The support tests and final carry tally take $2acb+a\lceil\log_2(a+1)\rceil$ columns, separate from the recursive arithmetic and excluding flag reduction and data movement. The binary determinant and adjugate now work at any square order. The first nonzero projector entries can be located by scans with at most $bn^2$ columns each. This is a separate refinement of the searches, not a total cost for the binary routine.

## Tranche 29 · Panel pivoting and rational row selection

[PanelDet](lean/MathProofs/DyadicRank/PanelDet.lean) reduces the whole left panel first. If the square is invertible the panel has a left inverse. A full set of pivot rows therefore exists whenever the determinant is nonzero. The selected rows and their complement in increasing order give a permutation. Its sign corrects the product of the leading determinant and the Schur determinant. Both recursive calls are unrestricted. Identity padding covers all orders, including zero. The singular adjugate uses a second determinant on a single-entry modification. The generated odd-prime tables give all three outputs in `odd_ok`.

The static modular schedule in `allCost_le` is at most $(76b+1332000)48^{\lfloor m/2\rfloor}P$ at padded side $2^m$. It assumes shared products. The bound excludes sorting, computing the sign, coefficient setup, natural counters, flag reductions, indexing, storage and control. It is separate from the binary lift.

[PanelVote](lean/MathProofs/DyadicRank/PanelVote.lean) reduces an integer square on the prime list and compares original row sets, retaining the earlier prime on ties. Each set remains independent over the rationals and one reaches the rational rank. The flag fold counts one OR per zero test. The separate comparison implementation charges two tallies and one carry comparison. The selected basis need not match the current slot archive. Its transport, cost and use in the stored traversal remain open.

## Tranche 30 · Ordering and storing the winners

[PanelOrder](lean/MathProofs/DyadicRank/PanelOrder.lean) proves that two increasing flag scans give the two halves of the Section 41 permutation. Exchanging values fixes one more position per step. Counting two equality tests per image entry plus one equality and one bit update per position gives at most $8(2^m)^2$ index operations including the two scans over one determinant recursion. The bound in `combined_le` adds two such allowances to the Section 41 schedule. It leaves the cost of moving entries and the conversion from index operations to bits open.

[PanelLedger](lean/MathProofs/DyadicRank/PanelLedger.lean) implements the Section 42 ballot with signed reductions, nonzero flags and carry comparisons. For $q$ trials the charge for those operations is $q[d^2(4(b+1)k+b+1)+(2d+1)\lceil\log_2(d+1)\rceil]$. This excludes generalized inverses, coefficient generation and traffic.

[PanelSlots](lean/MathProofs/DyadicRank/PanelSlots.lean) uses the prefix of the shared prime bank on packed candidate overlaps. Transport along the position equivalence preserves the Gram rank. The selected original rows span at each recursive merge, even when tie breaking changes the basis. `Cache.Slots.store_spec` proves that the board reads back the new Gram determinant and projection table. The board uses the mathematical adjugate. At tranche 30 the uniform traversal and sieve still used the prior selection. Their exclusion product cannot be reused on the strength of equal ranks alone.

## Tranche 32 · Index movement and uniform feeds

[PanelTraffic](lean/MathProofs/DyadicRank/PanelTraffic.lean) proves the opposite-carry equality and exchange identities, the two-recursion bound of Section 44 and stable gathering in array order. The charge assumes flags and combines columns, gates and payload transfers. [PanelFeed](lean/MathProofs/DyadicRank/PanelFeed.lean) proves that the uniform coefficient computation yields the Section 43 board, with its table counter bounded by `uniformBudget`. Tranche 33 below replaces the mathematical board determinant.

[Projection](lean/MathProofs/DyadicRank/Projection.lean) now proves the scaled integer identity for every full row basis. [PanelArchive](lean/MathProofs/DyadicRank/PanelArchive.lean) uses that result on the boards returned by the uniform feed. The product of absolute determinants is positive, satisfies the same logarithmic bound as before and certifies all opened entries at each coprime prime. This proof never equates the new product with the old one.

[PanelSolve](lean/MathProofs/DyadicRank/PanelSolve.lean) proves signed recovery and the exact screening and reconstruction counter for the masked path sum. [PanelInject](lean/MathProofs/DyadicRank/PanelInject.lean) adds input reductions and sieve arithmetic once per requested prime. Its labeled result specializes by binary division to the edge-set count for a simple host and at least three middle vertices. The grid branch uses the ordinary visit when 16 vanishes in the field. Neither counter includes building the boards, forming their product or executing the leaves.

## Tranche 33 · Signed divisors and product formation

[PanelFeed](lean/MathProofs/DyadicRank/PanelFeed.lean) computes the selected Gram determinant with a separate list for the bound $s!L^s$, where $s$ is the winner count and $L=\max(1,n)$. This covers the empty board. Every trial pays for Gram reduction and cubic word elimination, including singular reductions. The mixed-radix recovery adds one scalar reconstruction. The actual board in `capture` now uses this result. Its arithmetic bound in `chosenRun_spec` is the sum of `uniformBudget` and `divisorBudget`. This assumes available prime lists and supports and excludes packing, enumeration and metadata.

[PanelProduct](lean/MathProofs/DyadicRank/PanelProduct.lean) retains the chosen arrays as a logical view of the Section 24 forest. At depth $d$ on $S$ vertices its exclusion weight is at most $dS\,\mathrm{perRow}+3\cdot 2^d-2$, including empty products. `formProduct_spec` uses framed Fermat multiplication with tree traffic, addresses and control. `formAndScreen_spec` adds that charge once to the screening, oracle and recovery charge for any oracle meeting Section 45's hypotheses. This result does not charge construction of the archive or prove the hypotheses for a priced traversal.

## Tranche 35 · Gram radius and divisor bit lengths

For a selected board with $s$ rows and $L=\max(1,n)$, the signed divisor reconstruction now uses $B=L^s$. The real Gram matrix is positive semidefinite, its trace is at most $sL$, and the product of its eigenvalues is its determinant. AM–GM bounds that product by $L^s$ for $s>0$. Both the bound and the determinant equal one for the empty matrix. The general integer theorem takes a bound on each squared row norm. [GramRadius](lean/MathProofs/DyadicRank/GramRadius.lean)

The separate determinant feed now uses exactly $\lceil\log_2(2L^s+1)\rceil\le s\lceil\log_2 L\rceil+2$ primes. Its existing word width still suffices because $L^s\le s!L^s$. Summing over the two boards at every split gives $\lceil\log_2 D\rceil\le dS\lceil\log_2 L\rceil$ across the tree. The same improvement reaches the framed product charge via `panelWeight`. Per-prime determinant elimination remains cubic. The specified dimension exponent and the total bit time from adjacency lists remain open. [PanelFeed](lean/MathProofs/DyadicRank/PanelFeed.lean) · [PanelArchive](lean/MathProofs/DyadicRank/PanelArchive.lean) · [PanelProduct](lean/MathProofs/DyadicRank/PanelProduct.lean)

An independent Leibniz expansion checked all 2,702 subsets of at most four distinct binary rows at widths zero through four, including 1,143 singular boards. The radius and prime-count bounds held for every subset. Compared with the factorial radius, 2,666 cases used fewer requested primes, with a maximum saving of four over this range.

Bakkie freshly compiled all 175 family modules at the Lean sources of `f30ca32f0` with Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, `-M 49152`, trust zero, synchronous elaboration and warnings as errors. The 175 source modules and the audit matched the worktree by SHA-256. The exhaustive audit reported 7,484 declarations and 4,718 theorems, using only `propext`, `Classical.choice` and `Quot.sound`. The family and audit source scan found zero whole-word occurrences of `sorry`, `admit` or `native_decide`. Kernel replay exited zero and its sorted module names matched all 175 expected names. The missing-module negative control failed as expected.

Build evidence on bakkie is in `/home/derekblair/projects/math/scratch/math-formalize35-182-WohPwHfW/full/`. The compile logs are `dependencies.log` and `full.log`. SHA-256 for `audit.log` is `02553cdd20e4928292fa10beaa8b2d3c00dc0763df89bf889a8048e917c45d5e`, and for `replay.log` it is `b1a2aa6bcef25126e7af89b75148c917813afe0b74785a8825b130da76092ef0`. Sections 45–46 of the LaTeX source contain the revised bounds. The checked-in PDF is the preceding edition. Its rebuild is pending on a coordinator-approved TeX host.

## Tranche 36 · Odd-prime board divisors

**PARTIAL.** The coordinator reports a passing fresh build, standard axioms and a PDF present for tranche 36 at `4cd2936def4a` on bakkie on 2026-12-25 around 18:10 PST. The logs above cover tranche 35. The earlier source review at `001db14493bf77f63336dd6b26c64fada1cf3de6` preceded this confirmation. The three new modules bring the expected audit scope to 178 including the umbrella. At that revision the source graph and reproduction order covered all 177 family files. A static scan of those files, the umbrella, the audit and the research proof found no whole-word occurrences of `sorry`, `admit` or `native_decide`. The 15 added theorem statements have explicit `#print axioms` directives.

[PanelSchedule](lean/MathProofs/DyadicRank/PanelSchedule.lean) charges one reduction and inversion of 16 plus three reductions and one scaling product at each of $48\cdot16$ coefficient positions. One trial reserves a Gram reduction, this setup, the single determinant schedule of Section 41 and the index sweeps of Section 44. The trial rate uses the word widths and the padded index width. [PanelDivisor](lean/MathProofs/DyadicRank/PanelDivisor.lean) selects the odd primes by marking and screening with exclusion integer two. There is no restriction on which primes divide the determinant. [Certified](lean/MathProofs/DyadicRank/Certified.lean) supplies the single CRT argument used for the divisor and for the final path and injection streams in [PanelSolve](lean/MathProofs/DyadicRank/PanelSolve.lean).

[PanelFeed](lean/MathProofs/DyadicRank/PanelFeed.lean) keeps `divisorRun` as the supplied-list cubic reference. The actual `chosenRun` now packs `boardDivisor` and uses `uniformBudget + boardBudget`. For $s$ winners, $L=\max(1,n)$, $u=\lceil\log_2 L\rceil$ and $m=\lceil\log_2\max(1,s)\rceil$, [PanelBound](lean/MathProofs/DyadicRank/PanelBound.lean) targets the following bound for the divisor portion.
$$
 (us+4)\,48^{\lfloor m/2\rfloor}\,\mathrm{boardRate}(J,s).
$$
Here $J$ is the column type. Section 48 gives the rate explicitly in terms of bit lengths. The integer estimate includes $s=0$. For $s>0$ the power of 48 is at most $(2s)^{14/5}$. This prices the list generation, residue schedules and scalar CRT of one board. The schedule assumes shared products. It excludes overlap construction, packed constant decoding, flag reductions, rank counters, general memory traffic, addressing and control. The statement does not give an arbitrary matrix exponent or a cost for building the archive. The withdrawn tranche 34 draft remains withdrawn.

The [LaTeX source](preprints/dyadic-rank/paper.tex) at `65bcdaeab` includes the worked example and schedule proof in Sections 47–48. Its SHA-256 is `fc5c5a02c530fc1615c128eea15a6d2cd213d7edc9b1e75632ee7ff862e307c7`. The checked-in PDF is the tranche 33 edition pending a coordinator build.

## Tranche 37 · The selected archive from lists

**PARTIAL · UNVERIFIED.** This increment starts at `4cd2936def4a`. The Lean inputs through `abdd935e50b5e32ad9facd016166c9126ec33a4a` have only source checks here. No build, installation or PDF render ran on xanthe. The withdrawn tranche 34 draft remains withdrawn.

[PanelBlock](lean/MathProofs/DyadicRank/PanelBlock.lean) takes the projection primes from the existing selection bank. The longer projection radius still fits its prefix by `projection_prefix`. One packed rectangle of overlap words gives both the numerator and its Gram submatrix. `packedRun_eq` targets equality of the signed board and both counters with the support-based reference. The new builder passes the same cells to the counter and the two feeds. The older dense support scan occurs only on the reference side of this comparison. The determinant still generates its own odd primes.

[PanelRates](lean/MathProofs/DyadicRank/PanelRates.lean) uses two bounds on the length of the projection list. If the cut has $a$ rows, $s$ winners and rank at most $r$, then $s\le a$ pays for the square work once per prime, while $s\le r$ bounds the charge for each row. The determinant uses the monotonicity of the Section 48 rate and a separate allowance for $s=0$. The uniform projection still has a cubic per-row rate up to logarithmic factors. The $14/5$ dimension exponent for a panel trial does not establish that exponent for the archive.

[PanelEngine](lean/MathProofs/DyadicRank/PanelEngine.lean) reserves an inverse, setup, marking columns and scan at a width covering the ordinary and auxiliary primes. [PanelSlots](lean/MathProofs/DyadicRank/PanelSlots.lean) skips empty ballots and gathers positional flags in candidate order. [PanelSelection](lean/MathProofs/DyadicRank/PanelSelection.lean) charges the actual candidate squares, trials, duplicate tests and stable gather. Candidate rows belong to the source set at every node. Two child bases give at most $2r$ candidates. Their source sets partition the rows and their support masses add, even if the chosen bases differ from earlier plans.

[PanelBuild](lean/MathProofs/DyadicRank/PanelBuild.lean) starts with the order and raw lists. The builder needs neither the rank bound nor a supplied basis. For the estimate, assume $r\ge1$ bounds the rational ranks in both sibling directions. Let $n$ be the vertex count, $m_0$ the total number of list entries with repetitions, $H$ the depth, $w$ the arena address width and $\tau=1+3w$. Using the Section 51 rates $E,R,C$, `buildArchive_spec` targets equality with `boards` and the following upper bound.
$$
  \mathrm{setup}(n,m_0)\tau+\mathrm{bankBudget}(n)
    +m_0E+HnR+2(2^H-1)(C+\tau).
$$
The two directed crossing masses and the two child counts partition the distinct internal incidences. This yields the $m_0$ term without a further factor for host depth. Directory reads and the fixed board allowance are charged even on padded splits. The written $\widetilde O(m_0r+nr^3)$ interpretation assumes polylogarithmic address widths. Lean targets the explicit natural-number bound.

[PanelPipeline](lean/MathProofs/DyadicRank/PanelPipeline.lean) carries the same tree into the framed product and the oracle. `runPaths_spec` adds screening and CRT to preparation for masked signed paths. `runInject_spec` assumes a loopless host and adds weight reductions and sieve arithmetic once per prime. `runCopies_spec` assumes symmetry, unit weights and $p\ge3$, retaining the injection cost and adding the division counter with zero remainder. The counter omits evaluation of the oracle leaves. The inverse allowance is a schedule with shared subproducts. It does not implement every transfer or verify physical sharing.

The [audit](lean/DyadicRankAudit.lean) expects 184 family modules including the umbrella. The six new files contribute 27 theorem statements. The 29 new `#print axioms` directives also cover `Cache.panelBatch_spec` and the newly public `Sparse.reconstruction_count_nat`. The source import order below includes all 183 files before the umbrella. The whole-word scan found no `sorry`, `admit` or `native_decide` across those files, the umbrella, the audit and the research proof. These checks cannot establish elaboration or axiom dependencies. On bakkie, freshly compile the full set, run the exhaustive audit and compare the replay list with the complete source graph. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.

[Sections 49–52](preprints/dyadic-rank/paper.tex) at `c00f4b91e` have source SHA-256 `96210ee68b7e5259de1c9c4fe88015aeade823be4a08e70282313c228a1067a3`. The checked-in PDF remains the tranche 33 edition pending coordinator rendering and comparison.

## Tranche 38 · Opening and traversal costs

**PARTIAL · UNVERIFIED.** This increment starts at `f56b55e57ae8`. The Lean inputs through `e817ce2c175057165936e190a0caf632020817a4` have source checks only. Tranche 37 is also unverified. No Lean invocation, build, installation or PDF render ran on xanthe.

**Opening the selected archive.** [PanelOpen](lean/MathProofs/DyadicRank/PanelOpen.lean) reduces the stored signed words, computes one reciprocal per directed panel, and reads winning columns through the row directory, descriptor and membership trie. The width proof uses the winners of this ballot. [PanelResident](lean/MathProofs/DyadicRank/PanelResident.lean) adds both boards, the two directory reads per split and the singleton probes. For every prime coprime to the product of this same tree, `decodeBoards_spec` gives the edge kernel on the relevant shores, the rank bound on the stored widths and the Section 53 opening budget $\mathcal O_q$. A zero-width board still pays for the reciprocal.

**Path construction and contraction.** [Traversal](lean/MathProofs/DyadicRank/Traversal.lean) bounds the sum of the chain costs on an arbitrary stored hierarchy of bounded width. [LeafTally](lean/MathProofs/DyadicRank/LeafTally.lean) separates the cutoff from the width bound. Setting the cutoff base to one removes the need to supply a rank estimate. [PanelInputs](lean/MathProofs/DyadicRank/PanelInputs.lean) reduces the signed endpoints and all internal rows. [PanelLeaves](lean/MathProofs/DyadicRank/PanelLeaves.lean) charges both construction and schoolbook contraction at $2(b+1)(2b+1)$ columns per ring operation. The bound $L(k,m,j)$ of Section 54 uses $j$ paths with $m$ internal roles in total and at most $k$ on any path.

**Signed branches.** [WordSum](lean/MathProofs/DyadicRank/WordSum.lean) and [WordVisit](lean/MathProofs/DyadicRank/WordVisit.lean) carry each leaf charge alongside its residue. In `runWith_spec` the cost is the old combining charge plus the unsigned sum over all leaves. For injections take $F(j)=L(1,j,j)$. The bound satisfies
$$
 B_0(F)=F(0),\qquad B_{i+1}(F)=B_i(j\mapsto F(j+1))+iB_i(F),
 \qquad B_p(F)\le p!F(p).
$$
Even a zero residue incurs its full leaf cost. One merge producing $i$ rows costs $(2i+1)n$ word transfers. Two scalar reads and one write per accumulation and subtraction give at most $3\,\mathrm{overheadCost}(n,p)$ transfers over the sieve, excluding inputs and leaves.

**End results.** [Certified](lean/MathProofs/DyadicRank/Certified.lean), [PanelSolve](lean/MathProofs/DyadicRank/PanelSolve.lean) and [PanelPipeline](lean/MathProofs/DyadicRank/PanelPipeline.lean) sum variable charges on the selected moduli. In [PanelMeasured](lean/MathProofs/DyadicRank/PanelMeasured.lean), `runOpened_spec` bounds preparation, $Q$ openings, original row transfers, queries and screening with reconstruction by $\mathcal P+Q(\mathcal O_q+W_m+C)+S$. Neighbor lists can have repeats. The algorithm receives the order. The estimates assume a bound $r\ge1$ on both sibling ranks. The three specializations use the following hypotheses.

| Statement | Output and hypotheses | Query charge $C$ |
|---|---|---|
| `measuredPaths_spec` | Masked signed sum for either mask, arbitrary path lists and weight bound $M\ge0$ | $(2+m)J+L(m,m,j)$ |
| `measuredInject_spec` | Signed labeled injections on a loopless host, $M\ge1$ | `WordSieve.columns` plus $B_p(F)$ and the transfer bound at $b+\alpha+1$ per word |
| `measuredCopies_spec` | Distinct edge sets on a symmetric loopless host, unit weights and $p\ge3$ | Injection charge at $M=1$, with one final division outside the prime loop and remainder zero |

These statements price a schoolbook traversal at every characteristic. The earlier `runPaths`, `runInject` and `runCopies` still exclude their oracle leaves. No charge for the rank-48 moment implementation follows from this argument. The bounds describe shared mathematical operations with given address widths. Allocation, enforcing sharing, access to intermediate rows and moment tables, index arithmetic, the remaining selection costs, control and output encoding are open.

**Source checks and pending verification.** All 188 files are reachable from the umbrella and the reproduction list respects all 294 family import edges. The [audit](lean/DyadicRankAudit.lean) expects 189 modules with the umbrella and adds 36 `#print axioms` directives, one for each new public theorem statement. The whole-word scan across the family, umbrella, audit and research proof (191 files) found zero `sorry`, `admit` or `native_decide` markers. A fresh bakkie build must check elaboration, run the exhaustive declaration audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and compare the complete kernel replay list with the source graph.

[Sections 53–56](preprints/dyadic-rank/paper.tex) at `6c461cc72` have source SHA-256 `668d6ecaa4cf4c5759ad63ebbb16707e17dc6040635526ec7cec02f68d799df7`. The TeX braces and environments balance. Rendering and PDF comparison remain pending on the coordinator side.

## Tranche 39 · Blocked moment products

**PARTIAL · UNVERIFIED.** This increment starts at `486635b8fbb2`. The Lean inputs through `9e720cab7709132be5174edb823970d2629decb4` have source checks only. The coordinator later reported the failed tranche 38 build described under tranche 40. No Lean invocation, build, installation or PDF render ran on xanthe.

**Products.** [MomentGrid](lean/MathProofs/DyadicRank/MomentGrid.lean) injects each finite index set into a block number and lane. It zero-extends all three axes independently. `laneSum_spec` uses the canonical word adder over the inner blocks, including the initial addition to zero. With an empty summation index the output is zero. At characteristic two the auxiliary prime exceeds the largest possible tile side, even if a strip has more than $n$ columns. The low bit is taken per tile before binary summation. The setup allowance reserves marking, a scan and the generated coefficients once per prime.

**Choice of side.** [MomentBlocks](lean/MathProofs/DyadicRank/MomentBlocks.lean) uses the maximum $\rho$ of one and the actual strip lengths in one direction. For $j\ge2$, $s=\lfloor j/2\rfloor$ and a nontrivial split of total size $S$, its cases are as follows.

| Size | Side | Products |
|---|---|---|
| $S<\rho$ | $S$ | Reconstruct each strip. Split the strip's inner axis. |
| $\rho\le S<\rho^s$ | $\rho$ | Reconstruct each strip. Split the two vertex axes. |
| $\rho^s\le S$ | $\rho^s$ | Form both weighted moments. Split the shore and second feature axes. |

[MomentRates](lean/MathProofs/DyadicRank/MomentRates.lean) compares the actual counts of tile triples with `rectCost`. [MomentVisit](lean/MathProofs/DyadicRank/MomentVisit.lean) charges both directions and all joins. The target at $w=14/5$, $R\ge\rho$, word width $B$ and $P=2(B+1)(2B+1)$ is
$$
 n\big[j+3+H\big(2(10j+20)R^{j-s/5}+3\big)\big](73\cdot4^w+1)P .
$$
For three paths the traversal exponent is $14/5$. The separate projection rate is still cubic per source row up to logarithms.

**Transfers and control.** [MomentControl](lean/MathProofs/DyadicRank/MomentControl.lean) targets equality between the result at the word-selected side and that of `cross`. At supplied length-field width $\ell(\rho)$ the controller scans the lengths by comparing carries, forms the power and tests both thresholds. Reserve both directions at every padded split. [MomentTraffic](lean/MathProofs/DyadicRank/MomentTraffic.lean) counts reads and writes for shared rank-48 products, gathering, cropping, accumulation and scalar operations. [MomentLeaves](lean/MathProofs/DyadicRank/MomentLeaves.lean) combines the path, traversal, controller and logical traffic charges. The estimate uses $1+5(1+\lceil\alpha/(B+1)\rceil)$ times the arithmetic columns plus the controller charge. It assumes shared products, a supplied address width $\alpha$ and padding views as wiring.

**Stream.** [PanelLeaves](lean/MathProofs/DyadicRank/PanelLeaves.lean) factors out `WordSieve.evalRows_spec` for both schoolbook and tiled leaves. [MomentQuery](lean/MathProofs/DyadicRank/MomentQuery.lean) uses the original word width for input reductions and signed merges. It uses $B=\max(b,c(\mathrm{searchLimit}(n+18)))$ inside each path leaf. The setup sits outside the recurrence. [PanelTiled](lean/MathProofs/DyadicRank/PanelTiled.lean) targets `tiledPaths_spec` for either mask, `tiledInject_spec` for a loopless host with $M\ge1$ and `tiledCopies_spec` for unit weights, a symmetric loopless host and $p\ge3$. The same ordered raw lists, rational sibling rank hypothesis and screening interface as in Section 56 apply. The algorithm receives no rank estimate. Physical sharing, length metadata, allocation, indexing, remaining selection and control costs, profiles and the full bit-time theorem remain open.

**Pending bakkie verification.** At the tranche 39 head the source order covered 197 modules and all 309 family import edges. The audit expected 198 modules including the umbrella. The 50 new public theorem statements each have an explicit axiom-printing directive. A whole-word scan across the 197 modules, the umbrella, the audit and the preserved research proof found zero `sorry`, `admit` or `native_decide` markers. Fresh compilation, the exhaustive audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and matching the kernel replay to the complete source graph are still required.

[Sections 57–60](preprints/dyadic-rank/paper.tex) at `8af842b4b` have source SHA-256 `9138c12bdcf0496bc066c388c7edccf5b74f1b37476ac0a5f1a5f6a3ae03ed98`. TeX grouping and environments balance. The checked-in PDF is the tranche 33 edition pending coordinator regeneration and comparison.

## Tranche 40 · Deferred projection

**PARTIAL · UNVERIFIED.** This tranche resumed a clean worktree at `6651432a49935e6195a55357bcfc88759e9c44d7`. On 2026-12-25 around 19:55 PST the coordinator reported 169 built modules and a single failed target on the tranche 38 head `486635b8fbb2`. The last `gcongr` in [PanelEngine](lean/MathProofs/DyadicRank/PanelEngine.lean) made no progress at line 77. Commit `6975fa380` constructs both inequalities for the overhead and the one for the comparison and adds them to the inverse bound. The compiler result for this replacement is pending. No Lean command, installation, build or PDF render ran on xanthe.

**Preparation.** [DeferredBlock](lean/MathProofs/DyadicRank/DeferredBlock.lean) retains the winners, their signed Gram determinant and the $k=c(\max(1,n)+1)$ bit counts in $C=AU^\top$. Its builder restricts the rectangle to the selected rows to get $G=UU^\top$ and uses the Section 47 odd-prime routine for the divisor. [DeferredTree](lean/MathProofs/DyadicRank/DeferredTree.lean) builds both directions at every split and supplies the framed product with a view containing empty coefficient arrays. In the comparison with the older archive the selected rows, product and exclusion weight agree. Neither the projection prime prefix nor the mixed-radix recovery of every numerator entry occurs in the new builder. The ballot and divisor allowance remain. The source row rate in Section 51 changes to $2E+(H+1)F+D_r+H+rk$.

**Storage.** [DeferredLayout](lean/MathProofs/DyadicRank/DeferredLayout.lean) concatenates the count rectangles in postorder. For $t$ count words, every base and length uses $c(t+1)$ bits, including an empty interval at the end. `readCounts_writeCounts` targets equality of the entire archive after decoding. [DeferredSpace](lean/MathProofs/DyadicRank/DeferredSpace.lean) targets $t\le Hnr$. In addition to the packed host, `retained_le` allows
$$
 Hn(H+rk)+2(2^H-1)\,[B_r+2c(Hnr+1)]
$$
bits for the identifiers, signed divisors, count words, bases and lengths. The order, tree shape, accounting fields, allocator metadata and temporary copies are outside this bound. The pass allowance includes a logical copy, the two fields and cursor operations. The implementation of the controller, concatenation and offset construction remains open.

**Projection.** At an output prime $q\le 2^b$, [DeferredFeed](lean/MathProofs/DyadicRank/DeferredFeed.lean) reduces the two blocks and forms $C\operatorname{adj}(G)$ on canonical words. The word reciprocal exists because the screen excludes every prime dividing the selected product. With $s\le\min(x,r)$ winners among $x$ rows, the square charge uses $s^3\le xr^2$. Writing $h=4(b+1)k$, $V=\mathrm{perCube}(b,k)$ and $P_b=4b(b+1)+2(b+1)$, `feedFee_le` targets
$$
 s^2h+b+22s^3V+x(sh+s^2P_b)\le b+x[2rh+r^2(22V+P_b)].
$$
The column term $b$ remains at zero width. [DeferredOpen](lean/MathProofs/DyadicRank/DeferredOpen.lean) charges count reads, scaling, column queries and both directions of the hierarchy. For fixed roles and polynomially bounded weights, the number of output primes is logarithmic. Thus the new projection schedule has a quadratic per-row rate up to logarithms at polylogarithmic address widths. This bound concerns projection alone. The reusable integer-table route in Section 49 retains its cubic rate.

**Signed stream.** [DeferredStream](lean/MathProofs/DyadicRank/DeferredStream.lean) uses one packing pass per run, then one readback and one opening per actual output prime. [DeferredQuery](lean/MathProofs/DyadicRank/DeferredQuery.lean) specializes `solve_spec` in `DyadicRank.Cache.Slots.Deferred` to `countPaths_spec` for either mask, `countInject_spec` on a loopless host and `countCopies_spec` for unit weights, symmetry, looplessness and $p\ge3$. The order and repeated neighbor lists are inputs. The proofs use a bound $r\ge1$ on the rational sibling ranks. The rank estimate does not enter the algorithm. The existing signed recurrence and final division are unchanged.

**Bakkie handoff.** The Lean sources through `81dae51393e4f86eb3c012206aa6829e368cd6db` have static checks only. The reproduction order covers 205 family files and 323 internal import edges. All files are reachable from the umbrella. The [audit](lean/DyadicRankAudit.lean) expects 206 modules including the umbrella and has 30 new explicit axiom reports, one per new theorem. The whole-word scan across 208 files including the umbrella, audit and preserved research proof found zero `sorry`, `admit` or `native_decide` markers. Fresh compilation, the full declaration audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and comparison of the full kernel replay with the source graph are pending.

[Sections 61–64](preprints/dyadic-rank/paper.tex) at `da4a351d8` have source SHA-256 `24d66b70b8545a5b0510c7710688246a34be614f30e83be5a9a307d6dd0b9f44`. Grouping, math delimiters and environments balance in the source. The PDF remains the tranche 33 edition pending coordinator rendering and comparison.

## Tranche 41 · Direct array queries

**PARTIAL · UNVERIFIED.** Work resumed on the clean PR head `f47d4b0a96a3b04508649ee4dbddc05a40029e77`. The Lean sources through `4a9ac2d4cd208ab10cc006d3794fa414c0f30fd1` have source checks only. No Lean invocation, installation, build or PDF render ran on xanthe.

**Capacity and addressing.** [CountCursor](lean/MathProofs/DyadicRank/CountCursor.lean) uses a carry test, full-adder increments for the local and global cursors, and an array push for each successful iteration. [CountWriter](lean/MathProofs/DyadicRank/CountWriter.lean) sizes the destination by visiting the lengths once, then emits both children and both directed rectangles. Neither pass calls `flatten`. The specification relates the result to Section 62's segments and offsets. [CountCapacity](lean/MathProofs/DyadicRank/CountCapacity.lean) checks every proper prefix of the copy loop in `capacity_spec`. The destination size and cursor agree and are strictly below the requested capacity before each push. The width $\lambda=c(Hn^2+1)$ accommodates the end cursor without taking $r$ as input. At $H=0$ the width is zero.

[CountView](lean/MathProofs/DyadicRank/CountView.lean) adds the offset of each row-major slot to the base with the same adder. This supplies a matrix directly from the array. The two passes cost
$$
 t[T_\alpha(k)+T_\lambda(k)+3\lambda+1]+J[4T_\alpha(\lambda)+2\lambda+1]
$$
for $J=2(2^H-1)$ rectangles, $t\le Hnr$ counts and $T_a(u)=u+a+1$. Allowing two copies of the counts and one copy of the identifiers, divisors and directory gives a bound of $Hn(H+2rk)+J(B_r+2\lambda)$ data bits in addition to the host. These statements concern array indices and fields. A runtime allocation and sharing bound remains open.

**Projection at a screened prime.** [ScreenedInverse](lean/MathProofs/DyadicRank/ScreenedInverse.lean) reduces the count rectangle once and takes its selected rows as the Gram square. A zero extension can be singular. After cropping the result of the quadrant recursion and restoring the indices, $G_q X G_q=G_q$. The screen supplies $\det G_q\ne0$, so $X=G_q^{-1}$. The blocked product $C_q X$ agrees with the signed numerator divided by the divisor. The opening uses neither the integer numerator table nor a per-entry scaling step. It reserves one auxiliary search and coefficient setup at the padded host side $2^H$ per prime, separate from the traversal setup.

**Rate.** [ProjectionMoves](lean/MathProofs/DyadicRank/ProjectionMoves.lean) counts logical reads and writes in the inverse and rectangular grid. [ProjectionRate](lean/MathProofs/DyadicRank/ProjectionRate.lean) takes $s\le\min(x,r)$ winners in $x$ source rows. At $s>0$ there are $a=\lceil x/s\rceil$ tile triples. Since $as\le 2x$,
$$
 a\,48^{\lfloor c(s)/2\rfloor}\le4x\,12^{\lfloor c(r)/2\rfloor}
 \le4x(2r)^{9/5}.
$$
At $s=0$ a scalar inverse allowance remains. This improves the projection term of Section 63 under the same shared arithmetic convention. It leaves the original integer-table and adjugate routes available, with their previous costs.

**Integration.** [DirectSlice](lean/MathProofs/DyadicRank/DirectSlice.lean) and [DirectTree](lean/MathProofs/DyadicRank/DirectTree.lean) use a segment invariant for every subtree. [DirectStream](lean/MathProofs/DyadicRank/DirectStream.lean) pays for one sizing scan and one write before screening. Each prime gets one opened store with no separate count readback pass. In [DirectQuery](lean/MathProofs/DyadicRank/DirectQuery.lean) the new `DyadicRank.Cache.Slots.Deferred.Direct` statements are `runPaths_spec` for both masks, `runInject_spec` on a loopless host with $M\ge1$ and `runCopies_spec` with symmetry, unit weights and $p\ge3$. The original hypotheses on the order, rational cut ranks and screening interface apply.

**Bakkie handoff.** The reproduction order covers 216 family modules and all 338 internal import edges. The umbrella reaches all of them. The audit expects 217 modules with the umbrella. All 42 new public theorems in the 11 new modules have explicit axiom-printing directives. A static scan of the 216 modules, umbrella, audit and preserved research source found no whole-word `sorry`, `admit` or `native_decide` markers. Fresh compilation, the declaration audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and exact comparison of the kernel replay with the module set are pending.

[Sections 65–68](preprints/dyadic-rank/paper.tex) at `271133882` have source SHA-256 `0abb12c8eb8c317f9a4377dcf03d42c01547ce5640a51c4099a4e18b98342992`. Grouping, math delimiters and environments balance. The checked-in PDF remains the tranche 33 edition pending coordinator rendering and comparison.

## Tranche 42 · Shared projection products

**PARTIAL · UNVERIFIED.** Resumed from clean PR head `70530790a25bfe119f288f167361282469df773c`. No Lean invocation, build, install or PDF render ran on xanthe. Tranches 37–41 retain their previous verification status.

**What needed sharing.** Section 67 priced one computation of each child product regardless of how many output entries request its lanes. A matrix-valued function alone leaves that reuse unspecified. [SharedSquare](lean/MathProofs/DyadicRank/SharedSquare.lean) stores the coefficient bank, the two mixtures, all 48 charged child results and the post-combination. `batch_eq` reads from the same array whose charges it sums. The crop stores either the residue or its low bit. [SharedInverse](lean/MathProofs/DyadicRank/SharedInverse.lean) names and stores the intermediate differences, sums and products of the four-quadrant recursion. Each residual uses two products, each join four. If $K_d$ is the charge for a cropped square of side $d$, $\eta=B+\alpha+1$ and $P_B$ is the multiply-add allowance, `inverse_balance` isolates the unused part of the old estimate,
$$
E_0=0,\qquad E_{m+1}=4E_m+3(K_{2^{m+1}}+P_B+6\eta).
$$

**Projection and queries.** [SharedGrid](lean/MathProofs/DyadicRank/SharedGrid.lean) materializes a square per triple of block indices before reading its lanes. [SharedProjection](lean/MathProofs/DyadicRank/SharedProjection.lean) reduces the rectangle into one array, shared by the Gram view and grid. `projectBlock_eq` identifies the returned values with the screened solve. `project_balance` gives the previous calculation less $E_{c(s)}$ before adding pointer columns. [DirectStream](lean/MathProofs/DyadicRank/DirectStream.lean) prepares one engine for the opening at each prime. [DirectTree](lean/MathProofs/DyadicRank/DirectTree.lean) passes it through both directions and both children. [DirectSlice](lean/MathProofs/DyadicRank/DirectSlice.lean) uses the returned product charge in all three direct queries. The traversal keeps its own setup and sharing assumptions.

**Temporary words and cursor.** [BufferStack](lean/MathProofs/DyadicRank/BufferStack.lean) executes a list of nested reservations with a capacity test on push and a carry test on pop. [ProjectionFrames](lean/MathProofs/DyadicRank/ProjectionFrames.lean) reserves 48 child squares and two mixes at each tensor node. Inversion reserves one full square for the four children and 30 for the intermediate products and combinations. Sequential calls reuse the area above the current frame. The planned scratch is at most $1+522xs$ matrix words for $s$ winners among $x$ rows. [ProjectionCursor](lean/MathProofs/DyadicRank/ProjectionCursor.lean) uses $\ell=c(2+522n^2)$ bits independently of $r$. There are at most two moves plus the Section 67 operand count. In Section 68 add $2\ell$ to the fixed term and use $\alpha+\ell$ for the argument of $\Phi$. The row exponent stays $9/5$ under the stated cost conventions.

[ProjectionTree](lean/MathProofs/DyadicRank/ProjectionTree.lean) derives the postorder schedule from the written directory. `layout_price` charges the cursor in the opening and `written_layout` relates the retained left-factor entries exactly to the size of the tape. The proposed bound for left factors and scratch together is $Hnr+1+522nr$ words. The bank has 2,304 more coefficient words. These bounds concern a schedule for matrix entries. Lean still needs a proof that all reads and writes of the value computation use the assigned addresses without aliasing. The data counts exclude headers, closures, scalar workspace, right factors, control records and the rest of the program. Capacity comparisons and producing the frame instructions need separate costs.

**Bakkie handoff.** Lean sources through `c65091b8033ef33264c1cf427d07afa5fff4b127` have family tree `22b2306b28583537381714dd7fdbf187c56a0c4d`, umbrella blob `f4608e44a01a25ce29ae3453b1133e4db89effb2` and audit blob `d6b289895cc2e52e3defd23071769d172bdb61a2`. Static checks covered all 224 family modules and 348 internal import edges in the reproduction order. The umbrella reaches every module. The audit expects 225 modules including the umbrella and contains 1,456 explicit axiom directives, covering all 44 new public theorems. No whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers occurred across the 224 modules, umbrella, audit and preserved research file. A fresh build, actual axiom reports and exhaustive traversal allowing only `propext`, `Classical.choice` and `Quot.sound`, and exact replay of the expected kernel module set are pending.

[Sections 69–72](preprints/dyadic-rank/paper.tex) at `91cba523b` have source SHA-256 `008a5bae8814ddfda0cb2eae6aaac67bd57b807aafe7d1cc525df12ccb01b6a2`. TeX grouping, delimiters and environments balance. The checked-in PDF remains the tranche 33 edition pending coordinator rendering and comparison.

## Tranche 43 · Projection memory and capacity checks

**PARTIAL · UNVERIFIED.** Resumed clean at `45aa58de71ccc3c6c6c36957bd26bc6dbc4d2879`. No Lean invocation, build, installation or PDF render ran on xanthe. The following are claims of the written sources, pending verification on bakkie.

**What the product charge assumes.** Each of the 48 children must run once, even when many post-combination entries read its lanes. [SquareMemory](lean/MathProofs/DyadicRank/SquareMemory.lean) models one array updated one cell at a time. A write reads its input from the current array. [SquareJobs](lean/MathProofs/DyadicRank/SquareJobs.lean) gives the first $N$ slots to the products and the next two to the current inputs, with nested scratch above them. `loop_spec` keeps all earlier answers intact. [TensorRam](lean/MathProofs/DyadicRank/TensorRam.lean) and [CropRam](lean/MathProofs/DyadicRank/CropRam.lean) compare both the answer and the returned charge with the materialized schedule, including the low-bit write at two. `product_spec` specializes to resident operands under the field, dimension and width bounds.

**Grid and persistent destinations.** [GridRam](lean/MathProofs/DyadicRank/GridRam.lean) and [GridOutput](lean/MathProofs/DyadicRank/GridOutput.lean) linearize the block triples, then accumulate from the stored tiles directly into a disjoint output. [ProjectionRam](lean/MathProofs/DyadicRank/ProjectionRam.lean) uses the same reduced rectangle for the Gram view and grid. The cropped inverse is a separately stored input to the grid. [ProjectionWrite](lean/MathProofs/DyadicRank/ProjectionWrite.lean) passes a common coefficient bank to both engines. The reference solve is delayed in the specifications. `Work.run` computes each projection once.

[ProjectionPass](lean/MathProofs/DyadicRank/ProjectionPass.lean) uses the actual bases from the written count directory in the same postorder. The first $T$ cells of a separate array are the destinations for a tape of length $T$. `directory_pass` needs $T$ plus the peak of that layout, with no rank argument. `directory_bound` compares this length to $Hnr+1+522nr$ words and fits it in $c(Hn^2+2+522n^2)$ bits. [ProjectionRead](lean/MathProofs/DyadicRank/ProjectionRead.lean) reads the left factors from the final array with the right factors and leaves from the original heap. `stored_opening` states the edge and width properties at a screened prime and compares the product and cursor charges plus setup to the direct opening.

**Control.** [StackChecks](lean/MathProofs/DyadicRank/StackChecks.lean) tests push overflow before subtracting the new cursor from capacity and tests underflow on pop. With one dispatch per move and one test per carry, a frame costs $3\ell+5$ for $\ell=c(2+522n^2)$. Reserve $\rho=2\ell+3$ per move. `checked_rows` absorbs the checks by using $\alpha+\rho$ in the transfer factor and adding $2\rho$ to the fixed term. The [slice fees](lean/MathProofs/DyadicRank/DirectSlice.lean) carry that allowance into all three functional signed queries. The pass is a separate refinement of the projection, with a common plan and budget. It does not execute the entire signed stream on one memory.

**Remaining assumptions.** The array bound excludes the quadrant inverse, tape, descriptors, bank, heap, scalar temporaries and traversal. Each inverse still uses the shared functional residuals and joins of Section 70. A full physical realization needs to place these intermediates, implement index maps and address arithmetic, produce and control the instruction stream, account for storage and allocation, and connect these costs with selection, traversal, profiles and output. The exponent concerns projection per source row only.

**Bakkie handoff.** At `cdf2faf3914e4bda1f11c524c7ca34415b1b4e6c` the family tree is `d7d64c9d6cc7d988320c8436d7cf247be5f179c1`, the umbrella blob is `dd73c24d7a3897414abb3d6d5c542c7da7b4513f` and the audit blob is `58c6857df72600da3d25d982a4ff2a74beeb59ef`. Static checks found 235 family modules reachable and all 361 internal imports in reproduction order. The audit expects 236 modules including the umbrella and has 1,511 explicit axiom directives covering all 55 new public theorems. No whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers occurred across the 238 Lean files including the umbrella, audit and preserved research file. Pending are the fresh build with warnings as errors, actual reports and exhaustive traversal permitting only `propext`, `Classical.choice` and `Quot.sound`, and exact kernel replay with the missing-module control.

[Sections 73–76](preprints/dyadic-rank/paper.tex) have source SHA-256 `a84427e1b2e5e6156531e6c36c2c06447174b7d41104ad549fb40968c4040348`. The TeX groups, delimiters and environments balance. The historical tranche 33 PDF awaits coordinator rendering and comparison.

## Tranche 44 · Addressed inversion and signed queries

**PARTIAL · UNVERIFIED.** The clean starting head was `5be5b58053bea577759cbb754d595b4e3122bd35`. No Lean invocation, build, installation or PDF render ran on xanthe. The following statements describe written sources. Verification through tranche 36 is unchanged.

**Inverse storage.** [SquareLine](lean/MathProofs/DyadicRank/SquareLine.lean) advances the next result address and keeps a common scratch base. `Sound.link` reads the first result from current memory at that address. [InverseBlocks](lean/MathProofs/DyadicRank/InverseBlocks.lean) appends three full squares per residual and seven per join. [InverseFrame](lean/MathProofs/DyadicRank/InverseFrame.lean) interleaves the four half-size children, putting the two off-diagonal answers on opposite sides. `frame_words`, `frame_code` and `frame_peak` compare the resulting frame with the scheduled 31 squares, move order and nested peak. [InverseRam](lean/MathProofs/DyadicRank/InverseRam.lean) copies the final sum out of the frame. The twelve pointwise combinations and this copy use at most $38d^2$ of their $72d^2$ reserved transfers. `invertOn_spec` allows the destination to alias the input. [ProjectionRam](lean/MathProofs/DyadicRank/ProjectionRam.lean) takes only the addressed driver. The inverse starts at $T+2xs$. The grid reads both operands below its first slot. The directory bound of $Hnr+1+522nr$ writable matrix words now includes the inverse.

**Sharing audit.** At side $d$ each pivot computes $AX$ in the residual and again in the join. Both calls count. The three residuals take six cropped products and the three joins take twelve. The stored terms serve all later reads. Each tensor node writes 48 child answers, and each grid triple writes one tile. The binary and odd routes both use one prepared bank per opening. The finite index equivalences and view operations are still treated as wiring. The projection estimate assumes stored words can be reused at the stated transfer price and all widths are polylogarithmic. It makes no claim about the reduction strategy of Lean, the memory traffic of a particular array runtime or sharing inside the moment traversal.

**Stack program.** [StackProgram](lean/MathProofs/DyadicRank/StackProgram.lean) emits instructions by prepending to a continuation and interprets them with checked carry operations. [ProjectionControl](lean/MathProofs/DyadicRank/ProjectionControl.lean) and `layout_visits` in [ProjectionTree](lean/MathProofs/DyadicRank/ProjectionTree.lean) bound constructor visits by $3s+1$ for a directory with $s$ moves. [ProjectionPass](lean/MathProofs/DyadicRank/ProjectionPass.lean) bounds all size fields by the cursor width $\ell$. The check including one branch per constructor, emission and fetch of each tag and payload and the terminal test costs at most $(4\ell+8)s+2$. The generator starts from a plan. Determining dimensions and peak, implementing the list storage and addressing it are separate costs.

**Signed stream.** [RamOpening](lean/MathProofs/DyadicRank/RamOpening.lean) gives `ramOpen_spec` for the actual directory. The program accepts before the pass. One transfer per initialized word is charged at the actual tape length plus peak. `tape_split` removes reference solves from the calculation of all other opening charges. [DirectStream](lean/MathProofs/DyadicRank/DirectStream.lean) uses this opening for paths, injections and normalized copies. The counter for the writer, opening and initial role transfers uses the larger of the supplied address width and $c(Hn^2+2+522n^2)$, with the latter at most $10+3c(n)$. The traversal retains its own width parameter. The $9/5$ projection exponent survives the extra charges under the stated assumptions. The word array excludes the count tape, coefficient bank, move list, heap, descriptors, traversal and scalar workspace. The interpreter and data pass are separate computations.

**Bakkie handoff.** Lean sources at `bf91d691cffe5276b2bfedf1b2343622f13e7b41` have family tree `233887585702c726e608f1fb83a4b18599bd00fc`, umbrella blob `1c1c4f9e6f441bb77eedc9ea9c377074a5f14f71` and audit blob `1d5ebae76d3dac72911612262a7e39f684bda258`. Static checks found 242 reachable modules and 369 internal imports in reproduction order. The audit expects 243 modules including the umbrella and has 1,551 explicit axiom directives covering all 40 new theorem declarations. No whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers occurred across the 245 Lean files including the umbrella, audit and preserved research file. Pending on bakkie are fresh compilation with warnings as errors, actual reports and exhaustive dependency traversal allowing only `propext`, `Classical.choice` and `Quot.sound`, and exact kernel replay with the missing-module control. The reproduction order below moves DirectStream and DirectQuery after RamOpening.

[Sections 77–80](preprints/dyadic-rank/paper.tex) at `0a0855313` have source SHA-256 `a8c16ccb2715b4f073363c23e437a5cc100e2f538064e46d33374f81c780f0ce`. TeX groups, math delimiters and environments balance. The tranche 33 PDF still awaits coordinator regeneration and comparison.

## Tranche 45 · Stack survey and opening charge

**PARTIAL · UNVERIFIED.** The clean starting head was `28f8bb93f560b34d78cfc80b8ec272644f06fc06`. The coordinator added the tranche 44 PDF in `33932220b`. No Lean invocation, installation, build or PDF render ran on xanthe.

**Predecessor diagnostics.** On bakkie, `lake build MathProofs.DyadicRank` returned 1 at `28f8bb93f560`. The coordinator log `~/projects/math/verify-20261225b/182.log` contains five errors at the sites below. Commits `f93bbc5da` and `1b7e2598b` address all listed sites by inspection before adding the survey. The line numbers refer to the failing revision. The status of each repair awaits a new compiler run.

| File and line | Diagnostic | Source change |
|---|---|---|
| [MomentGrid](lean/MathProofs/DyadicRank/MomentGrid.lean) 123 | Unsolved sum equality in `laneSum_spec` | Use `Finset.sum_congr` on the outer block index and `Matrix.mul_apply` with explicit matrices and indices for each term. |
| MomentGrid 51, 82, 94, 138 | Local instance and deprecated conditional rewrite warnings | Use a local `let` and `dite_eq_left` or `dite_eq_right`. |
| [BufferStack](lean/MathProofs/DyadicRank/BufferStack.lean) 99, 75, 78 | Invalid applied rewrite at 99 and two deprecation warnings | Apply `address_lt` directly at the zero column and use current conditional lemmas. |
| [PanelSlots](lean/MathProofs/DyadicRank/PanelSlots.lean) 131, 160–162, 167 | Record syntax, `rfl` on a simplified goal and failed fee rewrite, plus deprecated conditionals | Construct all six fields of `Selected`, retaining the inverse fee. Separate the empty basis and charge goals. In the nonempty case rewrite the bank and distribute the round count. |
| [WordInverse](lean/MathProofs/DyadicRank/WordInverse.lean) 337, 401 | Informational tactic suggestions | Prove equality inside `ZMod.val` using the ring identity or associativity, then use congruence. |

The conditional rewrites were also updated in later modules. Inspection found the same applied-definition rewrite problem in [TensorRam](lean/MathProofs/DyadicRank/TensorRam.lean) `square_step`. Commit `30d9274b2` unfolds both recurrences on the parent side. Import warnings elsewhere remain outside this repair. The failed build provides no evidence about modules it never reached.

**Measuring the stack.** [StackSurvey](lean/MathProofs/DyadicRank/StackSurvey.lean) uses a carry comparison after each push and restores the entering cursor on success. `survey_spec` states that the returned peak and price match `peak` and `controlCost`. At width $\ell$, with representable frame sizes and capacity, `survey_reject_iff` characterizes failure by insufficient slots or excessive peak. The right child reuses the slot of the returning left child. [ProjectionSurvey](lean/MathProofs/DyadicRank/ProjectionSurvey.lean) bounds the logical slots at remaining depth $d$ by $2d+4H+6$, where $H=\mathrm{clog}_2(n)$. The root therefore uses at most $6H+6$. The host bound $1+522n^2$ suffices for the survey independently of the rank.

**One opening.** [RamOpening](lean/MathProofs/DyadicRank/RamOpening.lean) now takes the measured capacity and price from the same walk. The signed paths, injections and normalized copies all use this opening. The emitted list remains a reference. The walk requires the supplied plan and the same $(4\ell+8)s+2$ allowance for $s$ moves. Initialization covers the tape length plus the measured peak, at most $Hnr+1+522nr$ matrix words on a ready rank-bounded input.

**Rank dependence.** [RamRate](lean/MathProofs/DyadicRank/RamRate.lean) collects the auxiliary prime search and setup, probes and transfers, initialization, stack checks and products. At a screened prime on ready input with $r\ge1$, `ramOpen_exponent` states the edge identity, width bound, strict address fit and the fee bound $(n+1)(F+rL+(2r)^{9/5}P)$. The coefficients are independent of $r$ at fixed widths. This is a bound on the returned fee. The proposed asymptotic rate assumes polylogarithmic widths, a resident coefficient bank, reads of shared products at the stated transfer price and finite index maps as wiring. Actual array copying, building and addressing the plan, representing pending calls, other loop control, selection and traversal storage, profiles and the complete bit-time theorem remain open.

**Bakkie handoff.** At `1d94250c5fec2cb5e2ec49abe0511a5be627379f` the family tree is `9b3e7c899ddea6a4f4a0634ee54ea7961b188802`, umbrella blob `87078c0b1e6f05918f344fcca1232298d45945d9` and audit blob `81c6d10a903fbd28027ec422a03e515372e5eafb`. All 245 family modules are reachable, with 374 internal imports in reproduction order. The audit expects 246 modules including the umbrella. Its 1,571 explicit `#print axioms` directives cover all 20 new theorems. A source scan of 248 Lean files including the umbrella, audit and research file found no whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` marker. Compilation, exhaustive dependency inspection for axioms outside `propext`, `Classical.choice` and `Quot.sound`, and kernel replay are pending.

**Paper.** [Sections 81–84](preprints/dyadic-rank/paper.tex) at `37f235c50` have source SHA-256 `85c7ab3f4ee8cdc04d1eeaeb7ce43f2b7c09ea75047558682e8fac836fabad78`. A static check found balanced TeX environments, braces and math delimiters. The coordinator's [PDF](preprints/dyadic-rank/paper.pdf) in `33932220b` ends at Section 80, with 84 pages and SHA-256 `9b625949c15bb713f26d63d063d97663b645c12dbb4d03f3bea9758ac72313e0`. Regeneration and comparison for the new source are pending.

## Tranche 46 · Compact answers and copy control

**PARTIAL · UNVERIFIED.** The clean worktree advanced from `a1f8d841cc67` to the coordinator's PDF-only commit `a31ebe9ab91f` before the repairs. No Lean invocation, installation, build or PDF render ran on xanthe.

**Predecessor diagnostics.** The coordinator reported exit code 1 for `lake build MathProofs.DyadicRank` at `a1f8d841cc67` on bakkie, log `~/projects/math/verify-20261226b/182.log`. Commit `906cb2511` addresses all four sites by inspection before any other changes. The line numbers refer to the failing revision. Compiler confirmation is pending for every row.

| File and line | Diagnostic | Source change |
|---|---|---|
| [MomentRates](lean/MathProofs/DyadicRank/MomentRates.lean) 133 and 145 | Instance synthesis failed at both uses of `cross` | In [MomentGrid](lean/MathProofs/DyadicRank/MomentGrid.lean) and [MomentBlocks](lean/MathProofs/DyadicRank/MomentBlocks.lean), require `Fact q.Prime` on the field correctness theorems. Evaluation, visits and prices can then use a general modulus. |
| MomentRates 153 | Failed to unfold `overhead` | State the real bound on the operation count first. Unfold `overhead` in that equality and apply the two nonnegative multiplication bounds separately. |
| [PanelRates](lean/MathProofs/DyadicRank/PanelRates.lean) 76 | Application type mismatch | Derive `0 < limit J` from `1 ≤ max 1 (Fintype.card J)` and pass it explicitly to `Nat.pow_le_pow_right`. |

**Answer values.** Commit `a7f5a646e` follows each raw natural from [GridOutput](lean/MathProofs/DyadicRank/GridOutput.lean) through the grid, slice and directory. For a screened prime at the stated widths, the raw answer is below $q$ before the field cast. [ProjectionWrite](lean/MathProofs/DyadicRank/ProjectionWrite.lean) composes this bound across adjacent intervals. The query may use any reader agreeing on that interval, independently of the scratch contents or the size of the original array.

**One copy per opening.** Commit `bdefc9a38` adds [ProjectionAnswers](lean/MathProofs/DyadicRank/ProjectionAnswers.lean). With $H=\mathrm{clog}_2(n)$, tape length $t\le Hnr$ and $\lambda=c(Hn^2+1)$, the cursor and length fit $\lambda$ bits even if $r>n$. Each iteration reads one answer, writes a $B$-bit word and increments the cursor. The test at $i=t$ includes the case $t=0$. At transfer price $A=B+\alpha'+1$ the fee is $C(t)=t(2A+2\lambda+1)+\lambda+1$. The three signed queries now use the packed answers, heap and guide. [RamRate](lean/MathProofs/DyadicRank/RamRate.lean) allows $C(Hnr)$ in the opening. For $r\ge1$ the proposed bound on ready inputs is $(n+1)(F'+rL'+(2r)^{9/5}P)$ with $F'=F+\lambda+1$ and $L'=L+H(2A+2\lambda+1)$. The asymptotic interpretation still assumes polylogarithmic widths, a resident coefficient bank, shared products at the transfer price and finite index maps as wiring.

**Storage.** Commit `7ec10c5df` tracks each intermediate cursor and bounds both addresses. With separate array bases each length is below $2^{\alpha'}$. [RamOpening](lean/MathProofs/DyadicRank/RamOpening.lean) `answer_space` counts at most $2Hnr+1+522nr$ simultaneous logical matrix words. The answer fields retain $Bt$ bits. For $m_0$ input list entries, `retainedBits` allows $(2\,\mathrm{setup}(n,m_0)+3)\,\mathrm{word}(n,m_0)+\mathrm{jointBits}(n,r,H)+HnrB$ for the packed host, original descriptors and rectangles, tape, directory and one prime's answers. This leaves temporary word widths outside the completed interval, physical allocation and copying, bank storage, plan construction and addressing, continuation representation, remaining control, selection and traversal workspace, role profiles and end-to-end bit time open.

**Bakkie handoff.** At `7ec10c5df6f57b4a435d4dfea45ec20632c30357` the family tree is `aab7e2748d44250ce18c0170582f68e0f2a401b3`, umbrella blob `87078c0b1e6f05918f344fcca1232298d45945d9` and audit blob `a126ac7f5a8369fbe07eea8bc38300288af99a0a`. All 246 family modules are reachable, with 375 internal imports in reproduction order. The audit expects 247 modules including the umbrella. The 1,581 explicit `#print axioms` directives cover all ten new public theorems. A static scan of 249 Lean files including the umbrella, audit and research file found no whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` marker. The coordinator still needs to build the current sources, check all dependencies for axioms outside `propext`, `Classical.choice` and `Quot.sound`, and replay the kernel checks.

**Paper.** Commit `ccbe8b31e` adds [Sections 85–88](preprints/dyadic-rank/paper.tex) and distinguishes the earlier opening fees from the new copy charge. The TeX SHA-256 is `0ebd81284d7746eaa5f1524624887ab27f496e5a173c22789d850b32d0d5eda5`. A static scan found balanced environments, groups, braces and math delimiters. The coordinator ran TinyTeX pdfLaTeX twice successfully on `a1f8d841cc67` and supplied the 88-page [PDF](preprints/dyadic-rank/paper.pdf) in `a31ebe9ab91f`, SHA-256 `3b9f4ea82e185fe6afc31751f760f1ddd621a159cff560116509237c30710364`. It ends at Section 84. Regeneration and comparison for Sections 85–88 are pending.

## Tranche 47 · One reservation per signed run

**PARTIAL · UNVERIFIED.** The worktree and PR branch both started at `811815a513c267419c6e01076e0b03a387c258a6` with no local changes. No Lean invocation, installation, build or PDF render ran on xanthe.

**Bakkie diagnostics.** The coordinator reported exit code 1 for `lake build MathProofs.DyadicRank` at the starting head, log `~/projects/math/verify-20261226d/182.log` on bakkie. The earlier MomentRates and PanelRates errors were absent. Commit `573e6dd1e` addresses all four new sites before the sizing changes. Every row needs compiler confirmation. The locations refer to the failing revision.

| Source location | Reported failure | Repair by inspection |
|---|---|---|
| [MomentVisit](lean/MathProofs/DyadicRank/MomentVisit.lean) 93:45 | Rewrite pattern missing | Cast the shore length identity in a separate equality. After factoring the two common multipliers, rewrite just the shore sum. This keeps the two recursive charges separate. |
| [PanelBuild](lean/MathProofs/DyadicRank/PanelBuild.lean) 48:4 | Type mismatch after simplification | Use the duplicate-free list and preservation of its set from `unique_spec` to prove `rowOrder_size`. Reuse the result in [DeferredBlock](lean/MathProofs/DyadicRank/DeferredBlock.lean). |
| PanelBuild 78:29 | Timeout reducing to weak head normal form at 200,000 heartbeats | Unfold the wrapper and rectangle encoding explicitly in the equality and both bounds. Project the equality before matching it against the builder. The heartbeat limit is unchanged. |
| PanelBuild 116:4 | Unsolved goals | Unfold both parent equations and combine the two child equalities and two panel equalities by congruence of the nested pairs. Apply the same construction to [DeferredTree](lean/MathProofs/DyadicRank/DeferredTree.lean). |

**Scratch bound.** Commit `d570fded0` tightens [ProjectionFrames](lean/MathProofs/DyadicRank/ProjectionFrames.lean). At dyadic side $d$ the next power of four is at most $2d$. The crop therefore needs at most $20d^2$ words and the inverse at most $51d^2$. The projection bound at $x$ rows and $s$ winners becomes $1+256xs$, including the padded scalar for $s=0$. The address allowance before taking the maximum with the caller's width is at most $9+3H$ for $H=\mathrm{clog}_2(n)$.

**One measurement.** Commit `e2794d9c8` adds [CountSizing](lean/MathProofs/DyadicRank/CountSizing.lean) and [ProjectionReserve](lean/MathProofs/DyadicRank/ProjectionReserve.lean). The first pass over the archive obtains both tape length $t$ and largest rectangle length $M$ using one descriptor read per rectangle. The writer still reserves exactly $t$ count slots. For a ready host with sibling ranks bounded by $r$, the proposed projection array length $Z=t+256M+1$ satisfies
$$t+h(P)\le Z\le Hnr+1+256nr,\qquad Z<2^{\alpha'}.$$
Here $h(P)$ is the exact scratch peak. The address inequality uses the automatic bound $r=n$. A fixed shift and an addition with incoming carry one produce the size word.

**Signed queries.** Commit `d0fe85295` factors the data pass into [RamOpening](lean/MathProofs/DyadicRank/RamOpening.lean) `openSized`. [DirectStream](lean/MathProofs/DyadicRank/DirectStream.lean) stores $Z$ before the prime loop and reads it once per call for paths, injections and normalized copies. The cost in addition to the count writer is $2J(\lambda+1)+\alpha'+D$ once, with $J=2(2^H-1)$ rectangles, $\lambda=c(Hn^2+1)$ and $D=2\alpha'+1$ per size transfer. Each prime pays $D$ for the size read and initializes all $Z$ words. The exact survey remains available separately via `ramOpen`.

**Space and charge.** Commit `bdeb623c4` includes unused words in the matrix total $Z+t\le 2Hnr+1+256nr$ at the copy, and adds $\alpha'$ bits to the retained payload for the size. [RamRate](lean/MathProofs/DyadicRank/RamRate.lean) `reserved_exponent` bounds a screened opening including the read by $(n+1)(F'+rL'+(2r)^{9/5}P)+D$ for $r\ge1$. The estimate assumes polylogarithmic widths, resident coefficients, shared reads at the transfer price and fixed shifts and finite index maps as wiring. The data pass and writer still need complete control, address and allocation costs. Bounds for temporary words, selection and traversal workspace, role profiles and the full bit time remain open.

**Bakkie handoff.** The Lean sources and checkers are at `bdeb623c4c437e9e5e7804989b38f3565772f4d3`. The family tree is `1efafc1da9e323842c81e873545376f875639bc0`, umbrella blob `cacb5140e55968d2564c57636dba8a780fb374db` and audit blob `67d546fa7586ab4ec5959587d0b2c21a0842da94`. The updated [reproduction order](#reproduction-and-evidence) covers all 248 reachable family modules and 379 internal imports. The audit expects 249 modules including the umbrella. Its 1,594 explicit `#print axioms` directives include all 13 new public theorems. Static scanning of the 251 Lean files including the umbrella, audit and preserved research source found zero whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers. A fresh build, the dependency audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay all await the coordinator.

**Paper.** Commit `d7c649389` adds [Sections 89–92](preprints/dyadic-rank/paper.tex) and carries the revised constants back through Sections 71–88. TeX SHA-256 `093f575cdaf4cb577935f506cfeeb64f52d317a622395ed7da40cc09f0313592`. Braces, groups, math delimiters and environments balance in a static scan. The coordinator's [PDF](preprints/dyadic-rank/paper.pdf) remains at Section 84 with the earlier constants. Regeneration and comparison are pending.

## Tranche 48 · One workspace across primes

**PARTIAL · UNVERIFIED.** The clean checkout started at `b3cee1c76315`. Fetch and fast-forward brought in the coordinator’s PDF-only change `1a9d1d3a2925` before any edits. No Lean invocation, build, installation or PDF render ran on xanthe.

**Bakkie diagnostics.** The coordinator reported exit code 1 for `lake build MathProofs.DyadicRank` at `b3cee1c76315`, with six diagnostics in `~/projects/math/verify-20261226e/182.log` on bakkie. The prior failures in MomentVisit and PanelBuild were absent. Those files are unchanged. Commit `bddb8f92a` addressed all six sites by inspection before the workspace work. The line numbers refer to the failing revision. Compiler confirmation is pending for every row.

| File and position | Reported issue | Source change |
|---|---|---|
| [PanelOpen](lean/MathProofs/DyadicRank/PanelOpen.lean) 17:6 | Ill-typed rewrite motive | Give the power expansion as a separate equality to the arithmetic proof. Preserve the type of the signed word. |
| PanelOpen 28:44 | Invalid simplification theorem | Remove the unqualified `get` from the simplifier. |
| PanelOpen 27:89 | Unsolved goals | Use definitional equality for the probe value and `Heap.seek_ticks` for the cost projection. |
| PanelOpen 79:85 | Unsolved goals | Specialize the ratio identity to this divisor and width, split values from cost and check the two column functions pointwise, including the off-shore case. |
| [MomentTraffic](lean/MathProofs/DyadicRank/MomentTraffic.lean) 53:4 | Arithmetic tactic failed | Bound the remainder by $B$, use the division identity and cancel the common summand. |
| [DeferredLayout](lean/MathProofs/DyadicRank/DeferredLayout.lean) 94:14 | Unsolved goals | Expand the two parent equations and compose the child and slice equalities using congruence of the nested pairs. |

**Implementation.** Commit `51ae18cf7` adds [WorkspaceInit](lean/MathProofs/DyadicRank/WorkspaceInit.lean) and [RadixWorkspace](lean/MathProofs/DyadicRank/RadixWorkspace.lean). At address width $a$ let $D=2a+1$ for the size fetch and $T=B+a+1$ for a matrix transfer. The loop pays $I(Z)=D+Z(T+2a+1)+a+1$ once, even for zero requests. At every successful test the next push and cursor have the same address. The last test exits at $Z$. The CRT consumes the tail first and passes its returned workspace to the head. A predicate on workspaces connects the result and the charge to the existing certified reconstruction.

Commit `056e41204` applies the predicate “array length equals $Z$” in [DirectStream](lean/MathProofs/DyadicRank/DirectStream.lean). Here $Z=t+1+256M$ for tape length $t$ and maximum rectangle length $M$. In [ProjectionReuse](lean/MathProofs/DyadicRank/ProjectionReuse.lean) the current hierarchy and opening charge are independent of all old contents. The query consumes the completed prefix before the next projection. Each pass preserves the length and all words above the exact requirement. The logical matrix workspace stays live during traversal and uses at most $Hnr+1+256nr$ slots. There is no second answer array in this solver. The separate compact reader can still release the workspace before the query.

**Charge comparison.** Commits `255b14aec` and `d389122bb` compare the current and compact readers and check both rate formulas. For identical array lengths, the compact opening adds $ZT+C(t)$ to the current charge, plus an external size fetch $D$. The new fixed and linear coefficients are $F-T$ and $L-(H+256)T$ using Section 83. [RamRate](lean/MathProofs/DyadicRank/RamRate.lean) compares the two upper budgets for at least three requests. Commit `5c266f4a7` extends the comparison of actual size, fill and copy charges to every positive host size and weight bound. If there are only two requests the host has one vertex and the reservation has one slot. This last argument uses the actual length. An empty prime list still incurs the full initialization price.

**Bakkie handoff.** The Lean sources, checkers and TeX are at `5c266f4a76c9a3efdf73cda53fe93ada095ed37d`. The family tree is `06b551e6f8dd85b964433ddf9e022fcb5bbf805b`, umbrella blob `46369aeb752cf188cd14ca7029636e96989b0dbb` and audit blob `0c1cea4d33bda40fc9488814b9ad00d5222bc83b`. The [reproduction order](#reproduction-and-evidence) covers 251 reachable family modules and 386 internal imports. The audit expects 252 modules including the umbrella. Its 1,610 explicit `#print axioms` directives cover all 16 new public theorems and the five repaired statements. A static scan of 254 Lean files including the umbrella, audit and preserved research source found zero whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers. A fresh build, axiom audit limited to `propext`, `Classical.choice`, `Quot.sound` and kernel replay await the coordinator.

**Paper and limits.** Commits `9cb3fc376` and `5c266f4a7` add [Sections 93–96](preprints/dyadic-rank/paper.tex). The TeX SHA-256 is `bb5f7b765730c19e8893a5304ad827e5574b50c2b9e8642437d9c2bec1467de8`. The coordinator’s 96-page [PDF](preprints/dyadic-rank/paper.pdf) covers Section 92 at `1a9d1d3a2925`. A fresh PDF and comparison remain pending. The $9/5$ rate still assumes polylogarithmic widths, a resident bank, shared reads at the transfer price and index maps as wiring. The code specifies a logical array schedule. Bounding intermediate bit widths, physical copies and allocation, the remaining control and address calculations, selection and traversal storage, role profiles and end-to-end bit time remains open.

## Tranche 49 · Reverse prime cursor

**PARTIAL · UNVERIFIED.** The clean checkout started at `fb156d802705`. Fetch and fast-forward brought in the coordinator’s PDF-only commit `b4af42c65954` before edits. No Lean process, build, installation or PDF render ran on xanthe.

**Bakkie diagnostics.** The coordinator reported exit code 1 at `fb156d802705`. Inspection of `~/projects/math/verify-20261226e/182b.log` confirmed the two failures below and a successful MomentTraffic build. Commit `4eb733759` addressed both failures before any new module. Both fixes still need compiler confirmation.

| Failing position | Evidence and repair |
|---|---|
| [PanelOpen](lean/MathProofs/DyadicRank/PanelOpen.lean) 96:2 | The two charges differed only at the row cardinality. The inferred index used the set coercion from `rowOrder`. Bind the sum directly over `xs.toFinset` and the selected finset so `Fintype.card_coe` matches. Commit `c61bc74c5` also makes the corresponding sum in [DeferredFeed](lean/MathProofs/DyadicRank/DeferredFeed.lean) explicit. |
| [DeferredLayout](lean/MathProofs/DyadicRank/DeferredLayout.lean) 104:14 | The second equation rewrite failed at `fetchTree`. The preceding `182.log` showed that simplifying the four component identities together reached the tuple of projections. Restore that simplification and close the residual product equality with `rfl`. |

**Prime delivery.** Commit `c647e5e18` adds [PrimeTape](lean/MathProofs/DyadicRank/PrimeTape.lean). The count $k$ comes from the request. The writer reserves $k$ cells and appends the primes in screen order. Commit `111885de5` uses [PrimeLoop](lean/MathProofs/DyadicRank/PrimeLoop.lean) in [DirectStream](lean/MathProofs/DyadicRank/DirectStream.lean). One addition tests the cursor and produces the preceding address. Every suffix agrees with the original tail-first recursion, including the workspace. Commit `5b51ae2c1` specializes the terminal test at the actual width.

For prime width $b$ and cursor width $L=\lceil\log_2(k+1)\rceil$, each prime takes $b+1$ bits. The signed path, injection and copy budgets add $J_b(k)=k(3b+4L+7)+L+2$ once. This includes sequential delivery, one write and one read per prime, both address updates and all branch tests. An empty list costs two tests. The source array stores certified naturals with a separate width bound. The independent checker packs the actual bit fields.

**Storage.** Commits `e4f6938a0`, `8e7516a42` and `ab1aa105f` connect [PrimeRegisters](lean/MathProofs/DyadicRank/PrimeRegisters.lean) to [PrimeSpace](lean/MathProofs/DyadicRank/PrimeSpace.lean). After $j$ calls the product and shifted value fit $bj+1$ bits, including at $j=0$. The workspace stays at the reserved length. With $K$ the width of one long CRT word, the prime table, one cursor and the two CRT registers together occupy at most $5K$ logical bits between calls. Prime transport costs at most $15K$ units. These subtotals exclude the screen’s internal storage, the projection workspace, arithmetic scratch, physical allocation and cost counters. Complete memory and control, role profiles and end-to-end bit time remain open.

**Bakkie handoff.** Lean, checkers and TeX are at `5b51ae2c18b255b0e96e342db822fbf79a876dd6`. The family tree is `a3b21efeec9d567e4597636dd47232ee782b3c1f`, umbrella blob `ad1edc1c7b5df8efb798e5c7ebfde99714cb10f4` and audit blob `ccf62ff395d71aba844ec9c07387d72186be62b9`. The [reproduction order](#reproduction-and-evidence) includes all 255 reachable family modules and respects all 392 internal imports. The audit expects 256 modules with the umbrella. Its 1,626 explicit `#print axioms` directives include all 16 new public theorems, both repaired statements, `openBlock_spec`, `screened_priced` and `solve_spec`. A static scan of 258 Lean files including the umbrella, audit and preserved research source found zero whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers. The coordinator still needs to run a fresh build, an axiom audit limited to `propext`, `Classical.choice` and `Quot.sound`, and kernel replay.

**Paper.** Commit `ee125175f` adds [Sections 97–100](preprints/dyadic-rank/paper.tex). The source SHA-256 is `37ead67298d336d73e0af34bb3831a21ee19eff8533ddb522759ca1c1a4178be`. The 100-page [PDF](preprints/dyadic-rank/paper.pdf) from `b4af42c65954` covers Section 96. Regeneration and comparison are pending on the coordinator side.

## Tranche 50 · Bounded prime controller

**PARTIAL · UNVERIFIED.** The clean worktree started at `ce0109cc5593`. Fetch and fast-forward brought in the coordinator’s PDF-only revision `86e943e6833b`. No installation, Lean invocation, build or PDF render ran on xanthe.

**Bakkie diagnostics.** The coordinator reported exit code 1 for `lake build MathProofs.DyadicRank` at `ce0109cc5593`. Inspection of the existing `~/projects/math/verify-20261226f/182.log` on bakkie confirmed the following seven errors. The earlier PanelOpen and DeferredLayout errors were absent. Both files remain unchanged. Commit `300a6376e` addresses all seven in source before the new modules. Compiler confirmation is pending for every row.

| Position at the failing revision | Diagnostic and repair |
|---|---|
| [PanelResident](lean/MathProofs/DyadicRank/PanelResident.lean) 63:4 | The two reconstructed nodes had the same four fields. Close the equality by reflexivity after simplification. |
| [CountWriter](lean/MathProofs/DyadicRank/CountWriter.lean) 60:9 | Close the remaining unit equality at depth zero by reflexivity. |
| CountWriter 81:4 | Do the same for the two guides with matching children and offsets. |
| [PrimeTape](lean/MathProofs/DyadicRank/PrimeTape.lean) 82:15 | Establish the size from the length of the mapped array at the underlying writer before folding `pack`. |
| PrimeTape 82:66 | Remove the initial zero charge by congruence at the writer, then use the resulting equality at the packed buffer. |
| [DeferredFeed](lean/MathProofs/DyadicRank/DeferredFeed.lean) 120:2 | The two column maps reduced to the same functions. Finish by reflexivity. |
| DeferredFeed 125:4 | The two sums still had the cardinality of the universal column set. Price the scaling independently of the numerator and simplify both sums on an arbitrary block before substituting the selected block. |

Commit `33de9a3bd` addresses analogous node equalities in DeferredOpen, DirectTree and ProjectionRead and compares the two column functions pointwise in DirectSlice. These were downstream inspection changes. The log did not report additional errors there.

**Implementation.** Commits `53a0bc673`, `685a20e24` and `bc1707099` separate the data in [PrimeController](lean/MathProofs/DyadicRank/PrimeController.lean) from the charged execution in [PrimeResume](lean/MathProofs/DyadicRank/PrimeResume.lean). The writer returns only the array and cursor. The reverse loop terminates on the strictly decreasing cursor. It carries the two long words and the workspace, with no fuel or running charge. The agreement at every cut includes the workspace, even when two calls would return different arrays in the opposite order.

Commit `9b3caac25` packs the control fields into $2K+\lambda$ bits in [PrimeImage](lean/MathProofs/DyadicRank/PrimeImage.lean). With the table and workspace retained, reloading any cut gives the same final state. Commit `5f1cfb882` in [PrimeWidths](lean/MathProofs/DyadicRank/PrimeWidths.lean) bounds the digit, wide addend, sum and new modulus before narrowing. At cursor $i$ the remaining prime transport is $i(T+\lambda+1)+\lambda+1$. This excludes persisting a checkpoint or moving the workspace.

Commit `2be9086d3` shares preparation in [DirectStream](lean/MathProofs/DyadicRank/DirectStream.lean). In [LiveSolver](lean/MathProofs/DyadicRank/LiveSolver.lean), `solveLive_spec` returns the signed target under the same hypotheses as `solve_spec` and bounds the charge of the corresponding reference run. The $5K$ subtotal includes the prime payload and control fields between calls. The screen and arithmetic routines still have their own internal costs. The solver uses certified natural primes with a separate width bound. The independent checker represents them by consecutive bit fields. Complete memory, control, role profiles, physical implementation and end-to-end bit time remain open.

**Bakkie handoff.** Lean, checkers and TeX are at `cf20958c1637f9abb435bfd3f6f9dac1f1e755a8`. The family tree is `95e8943401114cdeb91af3d2cd3ac4346aa039b3`, umbrella blob `8d4eced62b861496e74038a2914e4cda0fbd779f` and audit blob `2bb2075a4eeb17f03447c646b70c19531842f5e8`. The [reproduction order](#reproduction-and-evidence) covers 260 reachable family modules and 399 internal imports. The audit expects 261 modules including the umbrella. Its 1,652 explicit `#print axioms` directives cover all 26 new public theorems, the four statements with reported failures, the downstream changes and `solve_spec`. A static scan of 263 Lean files including the umbrella, audit and preserved research source found zero whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers. The coordinator still needs a fresh build, axiom audit limited to `propext`, `Classical.choice` and `Quot.sound`, and kernel replay.

**Paper.** Commit `cf20958c1` adds [Sections 101–104](preprints/dyadic-rank/paper.tex). The TeX SHA-256 is `d40ce4aca091268c7719d17e8246abe3ab61bc237ed56dde0558e1e5e8504a71`. The 104-page [PDF](preprints/dyadic-rank/paper.pdf) at `86e943e6833b` covers Section 100. Regeneration and comparison are pending on the coordinator side.

## Tranche 51 · Shared prime storage

**PARTIAL · UNVERIFIED.** The worktree was clean at `3471f3655916`. Fetch and fast-forward brought in the PDF-only commit `3569c46436c3`. No software was installed and no Lean invocation, build or PDF render ran on xanthe.

**Bakkie diagnostics.** The coordinator reported exit code 1 at `3471f3655916` in `~/projects/math/verify-20261226i/182.log` for `lake build MathProofs.DyadicRank`. Commit `ab28e026c` addresses all three reported errors before the new modules. Bakkie has yet to confirm the repairs. The earlier PanelResident, CountWriter, PrimeTape and DeferredFeed diagnostics were absent from that report. Those files are unchanged.

| Position at the failing revision | Source change |
|---|---|
| [PrimeController](lean/MathProofs/DyadicRank/PrimeController.lean) 104:2 | The simplifier made no progress in `runLive_stop`. Split the dependent match, close the stop branch by reflexivity and exclude a successful tick by the given equation. |
| PrimeController 109:2 | The same simplification stalled in `runLive_next`. Exclude a stop, then use injectivity of `some` to identify the successor passed to the recursive call. |
| [ScreenedInverse](lean/MathProofs/DyadicRank/ScreenedInverse.lean) 60:2 | The definitional simplification made no progress in `invert_ok`. Apply the two submatrix multiplication rewrites directly to the transported identity, as in Original. |

**Storage.** Commit `94c542c95` adds the word writer and field readback in [PrimeOverlay](lean/MathProofs/DyadicRank/PrimeOverlay.lean). Commit `002838505` gives the quotient and remainder identity and the [reverse loop](lean/MathProofs/DyadicRank/OverlayRun.lean). Each prime receives $2b$ bits. At cursor $i$ the unread prefix occupies the top $2bi$ bits and each CRT field uses $K-bi$ bits. The next prime is adjacent to the two fields. It is consumed before they expand. Primality evidence is in Prop. The reverse loop receives no list or external prime array.

Commit `3bc26806d` supplies the [restart and storage bounds](lean/MathProofs/DyadicRank/OverlaySpace.lean). With fixed parameters and query, the cursor, word and workspace at a valid cut suffice for the remaining calls. The high bits of all surviving entries stay fixed. The controller and unread primes together use $2K+\lambda\le 3K$ logical bits between calls, saving $k(b+1)$ bits relative to the previous layout for $k$ requests. In the new Lean modules $k$ is written `t` and $K$ is written `k`.

**Signed recovery and traffic.** Commit `c07b4b381` derives the stronger cut widths once in [LiveSolver](lean/MathProofs/DyadicRank/LiveSolver.lean) and uses them for both solvers. In [OverlaySolver](lean/MathProofs/DyadicRank/OverlaySolver.lean), `solveOverlay_spec` supplies the layout certificate under the hypotheses of `solveLive_spec`, recovers the signed target and bounds the original reference schedule. Commit `3aa7551b8` adds [OverlayTraffic](lean/MathProofs/DyadicRank/OverlayTraffic.lean). The next prime and both old fields can be read from the low block alone. On a schedule that reads and replaces this block, transfers of the logical payload total $k(4K+4b)+3K$ bits including stack construction, initial placement and the exit read. Computing block boundaries, routing, addressing, cursor control and the screen's own costs are separate. There is no claim that this count equals the earlier array fee or that it bounds physical running time.

**Bakkie handoff.** Lean, checkers and TeX are at `bec76f25f3404970d5c6c468c106e19058faa09e`. The family tree is `7b6dee4dd569f66cf5b600b5ece8f9209afb985d`, the umbrella blob `e31da6adb22daed2bf17866629706f5efc6a63e7` and the audit blob `4d007d18259eb6e3f963fe6fe21c5bc8b2fadc14`. The [reproduction order](#reproduction-and-evidence) includes all 265 reachable family modules and respects all 405 internal imports. The [audit](lean/DyadicRankAudit.lean) expects 266 modules with the umbrella. Its 1,683 explicit `#print axioms` directives include the three repaired theorems, all 31 new public theorems and the revised `solveLive_eq`. A static scan of 268 Lean files, including the umbrella, audit and preserved research source, found zero whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers. A fresh build, axiom audit limited to `propext`, `Classical.choice` and `Quot.sound`, and kernel replay remain pending on bakkie.

**Paper.** Commit `bec76f25f` adds [Sections 105–108](preprints/dyadic-rank/paper.tex). The TeX SHA-256 is `f4c8b7bf2d8e647dc2cb557bf08667651f997efa83671ffb4b75ee8914c72fca`. The coordinator’s 108-page [PDF](preprints/dyadic-rank/paper.pdf) at `3569c46436c3` covers Section 104. Regeneration and comparison remain pending.

## Tranche 52 · Routing the shared word

**PARTIAL · UNVERIFIED.** The xanthe worktree was clean at `8df0daf23dc7`. Fetch and fast-forward brought in the coordinator’s PDF-only commit `622f0fa3cc85`. No software was installed. No Lean invocation, build, kernel replay or PDF render ran on xanthe.

**Fixes first.** The coordinator reported exit code 1 and seven errors on bakkie at `8df0daf23dc7` in `~/projects/math/verify-20261226j/182.log` for `lake build MathProofs.DyadicRank`. Commit `80bbe8d73` addresses all seven by inspection. Confirmation of each fix is pending. The previous PrimeController and ScreenedInverse diagnostics were absent from that report.

| Failing positions | Source correction |
|---|---|
| [ProjectionMoves](lean/MathProofs/DyadicRank/ProjectionMoves.lean) 38:44 | Qualify `MomentGrid.columns` so the grid dimensions go to the rectangular product charge. The enclosing cache namespace also defines `columns` with a screening argument. Apply the same qualification at [ProjectionRate](lean/MathProofs/DyadicRank/ProjectionRate.lean) 27 and 106. |
| [PrimeOverlay](lean/MathProofs/DyadicRank/PrimeOverlay.lean) 83:18, 84:14 and 84:27 | Select `Arena.decode` throughout. The shadowing `DyadicRank.decode` takes a list of terms and returns a function, so its result has no pair projections. |
| PrimeOverlay 102:19, 102:25 and 102:77 | Use the same arena codec for construction and readback. Pass the width and the explicit value–modulus pair to `Arena.decode_encode`. |

Commit `f51f9de96` also qualifies `BufferStack.copies` in ProjectionFrames, ProjectionSurvey, GridRam, TensorRam and InverseFrame to avoid the graph counter `DyadicRank.copies`. This downstream precaution preceded the first new module.

**Controller.** [Sections 109–112](preprints/dyadic-rank/paper.tex) replace the variable low-block access assumption with a full $N=2K$ bit port. Write $a=\lceil\log_2(K+1)\rceil$. The only control register is the field width $d=K-bi$. Each forward push subtracts $b$, each reverse update adds $b$, and the carry of a comparison with $K$ detects the exit. Between calls $N+a\le3K$ bits suffice for control and payload, with the workspace separate. The width register can exceed the earlier prime cursor in size.

* `4c12a0525` and `5e95d4d8c` give [Barrel](lean/MathProofs/DyadicRank/Barrel.lean) and [OverlayPorts](lean/MathProofs/DyadicRank/OverlayPorts.lean). Each stage selects a fixed wiring or the identity. The two cuts and two joins recover and replace the two CRT fields and prime stack.
* `f6bb0ca13`, `19d1c3199` and `292719257` implement [writing](lean/MathProofs/DyadicRank/OverlayWriter.lean), [one step](lean/MathProofs/DyadicRank/OverlayTick.lean) and the [reverse loop](lean/MathProofs/DyadicRank/OverlayLoop.lean). The decreasing quantity is $K-d$. A trace from each cut gives the remaining charges and supplies the primality and termination evidence in Prop. The driver returns the shifted value and workspace. Commit `79ddf167b` makes the boundary equalities explicit.
* `9efe2eb42` and `80831c79b` give [OverlayRate](lean/MathProofs/DyadicRank/OverlayRate.lean) and [RoutedSolver](lean/MathProofs/DyadicRank/RoutedSolver.lean). The round bound yields $a\le2b$ at the solver widths. Counting one unit per bit selector, adder column, port bit, test, complemented data bit and delivered bit gives $k(12Ka+20K+3a+b+3)+4Ka+9K+a+2\le(2k+1)F$ with $F$ the CRT step fee. Under the signed query hypotheses, `solveRouted_spec` gives the target and the schedule budget of Section 100 less $J_b(k)$ plus $(2k+1)F$. The two delivery methods are alternatives. The observer charges the common workspace computation once.

**Scope.** The new schedule reads and writes the whole payload. The [checks](#tranche-52-checks) quantify the extra traffic. The subtotal assumes fixed wiring, constants and fan-out. It excludes reset, physical allocation, intermediate circuit storage, storage within the screen and queries, and remaining program control. The conditional projection exponent, role profiles and end-to-end bit time remain open.

**Bakkie handoff.** Lean, checkers and TeX are at `79ddf167bb5bdd48c591d63fda4b64899f60c28f`. The family tree is `571e1ad5adc11624f9d1f850ec8641278030ca73`, umbrella blob `be56ebee71f1fb3446462860e82381de2370662a` and audit blob `6aa0f23173d2e90f5ee718b8824a30785a4a9506`. The [reproduction order](#reproduction-and-evidence) covers 272 reachable family modules and respects all 416 internal imports. The [audit](lean/DyadicRankAudit.lean) expects 273 modules with the umbrella. Its 1,718 explicit `#print axioms` directives name 1,684 distinct declarations. The 35 added directives cover all new public theorems, including `round_capacity`. A static scan across 275 files including the umbrella, audit and preserved research proof found zero whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers. A fresh build, axiom audit limited to `propext`, `Classical.choice` and `Quot.sound`, and kernel replay are pending on bakkie.

**Paper.** Commit `e7ce145fe` brings the source through Section 112. TeX SHA-256 is `911408b59b417e501a07341d30c1a69621f9af88ea0e7b2acb55951f127dd545`. The coordinator’s 112-page [PDF](preprints/dyadic-rank/paper.pdf) at `622f0fa3cc85` covers Section 108. Its SHA-256 is `01f2b0ffe37cb811eee711d99792820fde668f70fc34a255549b50c716527b35`. Regeneration and comparison are pending.

## Tranche 53 · Fixed shifts and signed profiles

**PARTIAL · UNVERIFIED.** Fetch and fast-forward took the clean xanthe worktree from `736469644fa4` to the coordinator’s PDF revision `a5e6f8867d35`. No install, Lean invocation, build, kernel replay or PDF render ran on xanthe.

**Fixes first.** The coordinator’s `~/projects/math/verify-20261226k/182.log` on bakkie reported exit code 1 from `lake build MathProofs.DyadicRank` at `736469644fa4`. Its three error lines identified two unsolved proof sites. Commit `814a9cc30` changed both before adding any modules. The earlier ProjectionMoves and PrimeOverlay errors were absent. Both new corrections need confirmation.

| Reported site | Source correction |
|---|---|
| [OverlayPorts](lean/MathProofs/DyadicRank/OverlayPorts.lean) 37:2, `port_pair` | Specify the exact output of each cut, then combine selector and column counts with separate identities. Commit `2180da0c2` also states both quotient and remainder pairs explicitly. |
| [SharedProjection](lean/MathProofs/DyadicRank/SharedProjection.lean) 21:93, `solve_eq` | Keep the crop indices at `Original.depth a a`. Convert the size hypothesis and fee to this depth before applying `inverse_eq`. |

**Controller.** [Sections 113–115](preprints/dyadic-rank/paper.tex) keep the two CRT fields at fixed width $K$. A bank of $L=bk$ bits holds the $k$ primes. A phase bit distinguishes pushes from pops. The [proof map](lean/docs/dyadic-rank.md) lists the statements by module.

* Commits `b5690bc83` and `de715eda6` store $q-1$ in each cell, including when $q=2^b$. Exactly $k$ pushes overwrite an arbitrary initial bank. The carry of the low cell plus $2^b-1$ supplies the reverse guard. At each cut the remaining loop agrees with the array schedule on query order, registers and workspace. No assumption that updates commute is needed.
* Commits `e4c4c709c` and `99658d7a0` count transfers, selectors and binary copies for both shift directions, the phase reset and switch, tests, prime delivery and recovery, CRT ports, seeds and exit. The bank, registers and phase bit occupy $L+2K+1\le3K$ bits between calls. At solver widths $T=k(14L+4K+4b+6)+3K+5b+6$ is strictly below the full-port charge of Section 111 and $5T\le\max(1,k)F$ for CRT step fee $F$. The [runs](#tranche-53-checks) used more stored bits with fixed shifts.
* Commit `261f94e30` connects the bank to the screened primes and the signed solver. Under the existing query hypotheses, `solveShift_spec` returns the signed target for any initial bank. The schedule pays at most $\mathcal B-J_b(k)+\lfloor\max(1,k)F/5\rfloor$, replacing array delivery once.

**Profiles.** Section 116 concerns labeled injections with two endpoints and $p$ middle roles on a loopless host. Commit `1263bdc16` restricts a single role to a single vertex while retaining its signed weight. The entry equals the literal sum of injections with that image. Each row sums to the signed total. At $h=2+p$ and per-solve bound $J$, the solve charges sum to at most $hnJ$. Commits `b93a277d1` and `2180da0c2` test the magnitude of each input weight. For $s_0$ nonzero weights and $\ell=\lceil\log_2(M+1)\rceil$, `supportCharge_le` bounds probes, branches and solves by $hn(\operatorname{transfer}(\alpha,\ell+1)+\ell+1)+s_0J$. This charges preparation and screening on each active pin, including pins whose contributions cancel.

**Scope.** The counter assumes fixed wiring. Wire lengths, timing, physical allocation, peak scratch in screening, queries and CRT arithmetic, and other program control remain open. The profile charge excludes constructing the masks, enumerating coordinates and writing outputs. A fast joint profile algorithm, unconditional projection rate and full bit-time bound remain open.

**Bakkie handoff.** Lean, checkers and TeX are at `df1cb94227a23c7f52724d27fabd81e70637ddf9`. The family tree is `46edd0dba65846d347f3414e18c4c4ba2f21a9f6`, umbrella blob `dde80026325f7ad942745b44e3b96840c7dbb6be` and audit blob `e5700584ed7d5caa0e5283bcaf9724d58e35071c`. The [reproduction order](#reproduction-and-evidence) includes all 282 reachable family modules and respects 431 internal imports. The [audit](lean/DyadicRankAudit.lean) expects 283 modules including the umbrella. Its 1,772 `#print axioms` directives name 1,738 distinct declarations. The 54 additions cover all new public theorems across ten new modules and `Overlay.fee_lower`. A static scan of 285 files including the umbrella, audit and preserved research proof found zero whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers. Bakkie still needs a fresh build, an audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay.

**Paper.** Commit `df1cb9422` extends TeX through Section 116. SHA-256 is `a5a77b6c51c8390798cf9ae4094e408636b7c0d531bf9459403836c921be8e63`. The coordinator’s 116-page [PDF](preprints/dyadic-rank/paper.pdf) at `a5e6f8867d35` covers Section 112, SHA-256 `06987ec24ada07b809906661ecdf27c7d042482f435416eedeefc2b09a0bc2c3`. Regeneration and comparison are pending.

## Tranche 54 · Joint signed profiles

**PARTIAL · UNVERIFIED.** The clean xanthe worktree fast-forwarded from `c3bc80be17e1` to the coordinator’s PDF revision `531c1072c36a`. No installation, Lean invocation, build, kernel replay or PDF render ran on xanthe.

**Fixes first.** The coordinator’s bakkie log `~/projects/math/verify-20261226m/182.log` recorded exit code 1 for `lake build MathProofs.DyadicRank` at `c3bc80be17e1`. OverlayPorts and SharedProjection built there. Commit `918ca6ed2` addressed the following six diagnostics before adding modules. All six corrections await a fresh build.

| Reported site at `c3bc80be17e1` | Source correction |
|---|---|
| [PinnedRoles](lean/MathProofs/DyadicRank/PinnedRoles.lean) 37:10, 41:4, 49:4, `pin_monomial` | Split on the image equality first. On a match compare both endpoint factors and apply `prod_congr` to the middle factors. On a mismatch use the zero factor lemma shared with `entry_zero`. |
| [ProjectionFrames](lean/MathProofs/DyadicRank/ProjectionFrames.lean) 123:4, `tile_area` | Unfold `triples` when simplifying the two single-tile bounds. |
| [OverlayTick](lean/MathProofs/DyadicRank/OverlayTick.lean) 87:48, `portStep_eq` | Establish the selector and column sums separately. Compare the payload and workspace by product extensionality. |
| [ShiftWriter](lean/MathProofs/DyadicRank/ShiftWriter.lean) 58:4, `writeUnits_eq` | Apply `Nat.succ_mul` specifically to `qs.length` so the arithmetic tactic sees the recurrence for the list length. |

**One stream.** The [proof map](lean/docs/dyadic-rank.md) lists the new statements for [Sections 117–120](preprints/dyadic-rank/paper.tex). The paper uses $k$ for the number of primes, $b$ for prime width, $K$ for CRT width and $s$ for the number of active coordinates.

* Commits `53d2071d6`, `a8fbb143f` and `e0f7a1c43` drive an arbitrary client from the fixed bank, project each coordinate onto the scalar CRT and recover the signed values. The remaining prefix finishes the same frame at every cut. The bank, phase, common modulus and $s$ values occupy $bk+1+(s+1)K\le(s+2)K$ logical bits between calls. The register ports charge one read and one write per wide word in each round.
* Commits `822460d32`, `17e4a52e9`, `f2022eadf` and `a8017266c` factor host preparation out of the scalar solver and connect the same preparation to the joint stream. One screen feeds the bank. Each prime opens the host once, serves every query from that projection and multiplies the common modulus once. Each digit still uses the old modulus.
* Commits `0ec567ad6`, `41124ae35` and `e7fbed4e0` specialize to arbitrary sets of signed injection pins and then to the support of the input. Zero weights give zero entries. Empty support skips even the host preparation. Each row sums to the full signed count. Commit `ffc7a4137` adds a checked copy of the dense signed output from a staged array.

**Charge comparison.** Write $J$ for the per-pin allowance of Section 116, $Q$ for all probes including the empty test and $R$ for the shared part of the schedule in Section 119. The proposed bound before the final copy is $Y+\max(0,s-1)R\le Q+sJ$. Section 120 adds the charge of two transfers, one comparison, two increments and a branch per output word, then a final comparison and branch. This compares upper bounds at fixed rates. There are still $ks$ field queries. Enumeration, masks, shape indexing, staging, distribution within a round, physical allocation, peak scratch and general control remain open. The $9/5$ projection rate is conditional. A fast simultaneous profile algorithm and end-to-end bit time remain open.

**Bakkie handoff.** Lean, checkers and TeX are at `e7fbed4e089dd013634cb9f9675282bef348618f`. The family tree is `80249c09b6f217d12668acbec466c43e97352566`, umbrella blob `f0a55fd6cd2ca4512221e90717bc5002ca221ea9` and audit blob `83063b57082da1730551f0962ad663d7e4a4e7e3`. Static checks found all 290 family modules reachable and all 444 internal imports in order in the [reproduction recipe](#reproduction-and-evidence). The [audit](lean/DyadicRankAudit.lean) expects 291 modules including the umbrella. Its 1,806 `#print axioms` directives name 1,772 distinct declarations. The 34 additions cover 33 public theorems across eight new modules and `prepareHost_spec`. A static scan of the 293 Lean files including the umbrella, audit and preserved research proof found zero whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers. Bakkie still needs a fresh build, an axiom audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay.

**Paper.** Commit `50e95eaa2` extends TeX through Section 120, SHA-256 `7e121676a94f9d128fc5466e28f3caf822aa9d4f006200d1a5d399305d6bcd83`. The coordinator’s 120-page [PDF](preprints/dyadic-rank/paper.pdf) at `531c1072c36a` covers Section 116, SHA-256 `6230cd8d56be49fef1c3a8d0ae65fc70ff3db4b86aa8684b9487c3434e39d173`. Regeneration and comparison are pending.

## Tranche 55 · Shared digits and representative pins

**PARTIAL · UNVERIFIED.** The clean xanthe worktree fast-forwarded from `da5722a5f12c` to the coordinator’s PDF commit `fddfe376f42e` before editing. No Lean invocation, build, installation, kernel replay or PDF render ran on xanthe. The PR remains a draft.

**First repair.** The coordinator reported exit code 1 for `lake build MathProofs.DyadicRank` at `da5722a5f12c` in bakkie’s `~/projects/math/verify-20261226o/182.log`. The previous PinnedRoles, ProjectionFrames, OverlayTick and ShiftWriter failures were absent. All eight remaining diagnostics were in [SquareJobs.dispatch_spec](lean/MathProofs/DyadicRank/SquareJobs.lean). Commit `3b620ee57` was pushed before adding modules. It replaces the arithmetic tactic throughout that proof with explicit slot and size bounds. All eight sites await bakkie confirmation.

| Original locations | Source correction |
|---|---|
| 50:70 and 54:74 | Chain the two input end addresses through the scratch base and top to capacity. Transfer the second bound using the first store’s size equality. |
| 59:39, 59:63 and 60:8 | State the second boundary using slot $n+2$ explicitly. Give both loads and the result slot their bounds below scratch. |
| 62:29, 62:68 and 63:40 | Widen both stores to the common interval, then use the same result and scratch bounds to compose the job’s changes. |

**New source.** See the [proof map](lean/docs/dyadic-rank.md) and [Sections 121–124](preprints/dyadic-rank/paper.tex).

* `aa91d1491` and `07803c162` move two reductions and a reciprocal outside the coordinate map. A scalar view adds the common arithmetic back. The private units receive the old modulus, full prime, reduced radius and inverse through binary forks. With $k$ primes, prime width $b$ and wide width $K$, each extra coordinate saves $k(E-D_0)$ schedule units beyond Section 119, where $E=8(b+1)K+8b^2(b+1)$ and $D_0=K+3b+1$. This compares schedules at identical widths and pins and counts only the extra copies beyond a single private unit.
* `468769f07` and `ac47b2075` reject inputs with too many roles or a zero weight row. Among surviving inputs the least index in each proportionality class of middle rows suffices. Swapping images preserves the summands. The integer test uses one pivot and $n$ signed cross-products per ordered pair, with both product magnitudes tested for zero. Endpoints stay separate.
* `893933516` and `c49954740` gather the representative pins in a fixed order and run the joint solver on that list. A missing representative key has zero weight. Reading the staged copy returns every entry. The budget includes guard gates, cross-product columns and a flag read and two identifier transfers per coordinate. The selected cardinality never exceeds the support size and is strictly smaller on acceptance if two distinct middle rows match.
* `0e5c37c95` and `a194a3c8d` connect the input type, reuse the vanishing factor lemma, make the coprimality and index arguments explicit and add the [finite checks](#tranche-55-checks). The comparison assumes shared flags, pivots and a table of row tests. Selecting pivots and representatives, constructing and addressing the table and masks, staging, other wiring, storage and control still need costs. The number of field queries can still scale with the entire support.

**Bakkie handoff.** The Lean, checker and paper inputs are at `a194a3c8d7ec0144518b5afae8d80c44394a1a42`. The family tree is `971fc5bf95d3bb5087de4fe6273ba434fa9a8c27`, umbrella blob `f421e8848e33d1cc2913e844b6460948aae11d7d` and audit blob `88120585d5ac333e13cd330ae9defea5b413e921`. Static inspection found 298 family modules reachable, with 459 internal imports in order in the [recipe](#reproduction-and-evidence). The [audit](lean/DyadicRankAudit.lean) expects 299 modules including the umbrella. Its 1,847 `#print axioms` directives name 1,813 distinct declarations, including 41 additions. The 301 Lean files including the umbrella, audit and preserved research source have zero whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers. A fresh build, an audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay are outstanding.

**Paper.** Commit `3cc25f9b4` extends [TeX](preprints/dyadic-rank/paper.tex) through Section 124, SHA-256 `5f53cf42f55980c25d071a74505dd3237252f9688111c8899518406e80e75263`. The coordinator’s 124-page [PDF](preprints/dyadic-rank/paper.pdf) at `fddfe376f42e` covers Section 120, SHA-256 `9760d5b91b7440f53320377fa45fcc4b2574270266773a002510ed71e60a04ac`. Regeneration and comparison remain pending.

## Tranche 56 · Simultaneous injection profiles

**PARTIAL · UNVERIFIED.** The clean xanthe worktree fast-forwarded from `564d93eac709` to the coordinator’s PDF commit `a17f9a0c56a6` before editing. No Lean command, build, installation, replay or PDF render ran on xanthe. The PR remains a draft.

**First repair.** The coordinator reported exit code 1 for `lake build MathProofs.DyadicRank` at `564d93eac709` in bakkie’s `~/projects/math/verify-20261226r/182.log`. The eight SquareJobs diagnostics had disappeared. Commit `0289df348` was pushed before adding modules. All five reported sites below have source changes. All five need a rerun.

| Original location | Source change |
|---|---|
| [SquareLine](lean/MathProofs/DyadicRank/SquareLine.lean) 68:4 | Prove that linked lengths add by associativity and regroup the supplied capacity bound. |
| SquareLine 85:6 | Transport the final load along the address equality and compose it with the continuation’s readback. |
| SquareLine 138:6 | Apply `Sound.agree` to the pointwise `prepare_eq` before using the job specification. |
| [GridOutput](lean/MathProofs/DyadicRank/GridOutput.lean) 45:83 | Read the emitted word, take the in-range branch and apply the inverse index equivalence to the original pair. |
| GridOutput 105:4 | Instantiate the predicate, destination and written array explicitly in `rect_range`. |

**Written increment.** See the [proof map](lean/docs/dyadic-rank.md) and [Sections 125–128](preprints/dyadic-rank/paper.tex).

* `678c241ea` and `380c9e62f` generalize the tuple sum and collision subtraction to allow the same argument over commutative rings. The formula compiler keeps the left result while writing the right child into higher slots. Adding a sum to a formula needs only one more scratch level than its largest summand.
* `fbb66bdac` and `039255a63` compile only distinct endpoint pairs with at least $p$ allowed middle images. The scalar tape on dual inputs marks one coordinate. A single reverse pass returns the gradient for all coordinates. Scaling by the inputs gives the literal signed entries, even in characteristic two. With $V$ the sum of the allowed set sizes plus one per retained pair, the length is at most $1+C_p V$ and the scratch file uses at most $3p+3$ registers beyond the inputs. For $p>0$, $V\le2\sum_a d^-(a)d^+(a)$ using distinct neighbors. For every $p$, $V\le n^2(n+1)$.
* `dff12ec9d`, `d67992a0f` and `caae383dd` connect the formula to a stack on canonical modular words, the fixed shift bank, shared CRT and dense copy. The denominator is one. At width $b$ and tape length $l$, the two passes charge at most $3l(2(b+1)+4(b+1)b)$ columns. Each coordinate adds one signed reduction and one field product. There are $l$ frames with at most $2l$ saved residues. Input conversion is shared with the scaling step. This schedule also processes zero coordinates.
* `af80d8460` and `039255a63` supply [finite checks](#tranche-56-checks). The bounds concern the generated tape. Pricing eligibility tests, tape construction, encoding constants, shared reads, staging, physical storage, addresses and control remains open. A rank-dependent simultaneous profile rate does not follow from the degree bound.

**Bakkie handoff.** The Lean, checker and paper inputs are at `ecba9757bd937b0f924a6c399ef38a4cc1e59223`. The family tree is `2e19e29026ee3f26865e92347f6b7ed1ef73537a`, the umbrella blob `34fbfb5f3adfae7517008341bd8fd3fcb5c26ad3` and the audit blob `74bd13d8302e1ab3c17086f81ae973dea59b4400`. Commits `9297de9dc` and `039255a63` extend the [audit](lean/DyadicRankAudit.lean) and [recipe](#reproduction-and-evidence). Static checks found all 309 family modules reachable through the umbrella, with all 479 internal imports in order. The audit expects 310 modules including the umbrella and requests 1,895 axiom reports on 1,861 distinct names, including 48 new directives. The 312 Lean files including the umbrella, audit and preserved research source had zero whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers. These are source checks. The fresh build, axiom audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay remain outstanding.

**Paper.** Commit `ecba9757b` extends [TeX](preprints/dyadic-rank/paper.tex) through Section 128, SHA-256 `54acc57f1fb64ab0d8d1b8b9b46efbf164acb60cea7252c8b168beaf86ffd66b`. The coordinator’s 128-page [PDF](preprints/dyadic-rank/paper.pdf) at `a17f9a0c56a6` covers Section 124, SHA-256 `fe45ed2340ccd33212ba1e6f5d5c5c14ceb2d260e9a78df0bf316f21ec0c149c`. Regeneration and comparison are pending.

## Tranche 57 · Segmented reverse sweeps

**PARTIAL · UNVERIFIED.** The clean xanthe worktree fast-forwarded from `7c8c9018eada` to the coordinator’s PDF commit `a1e5a8b01b31`. No Lean invocation, build, installation, kernel replay or PDF render ran on xanthe. PR #182 remains a draft.

**First repair.** The coordinator reported exit code 1 at `7c8c9018eada` for `lake build MathProofs.DyadicRank` in bakkie’s `~/projects/math/verify-20261226s/182.log`. The prior SquareLine and GridOutput errors were absent. Commit `0e2100341` was pushed before any new module. The following changes cover all eight reported failures. Every repair awaits a fresh build.

| Original location | Failures | Source change |
|---|---:|---|
| [TapeWords](lean/MathProofs/DyadicRank/TapeWords.lean) 28:34 | 3 | Discharge the simplified reflexive goal in each gate case with `trivial` before trying arithmetic. |
| TapeWords 95:11 and 98:11 | 2 | Supply a proof of the simplified proposition `True` in both nonconstant pop cases. |
| TapeWords 117:30 | 1 | Apply the successor-product rule specifically to the stack length, preserving the inner factor `2*price b` used by the induction hypothesis. |
| [PairFormula](lean/MathProofs/DyadicRank/PairFormula.lean) 19:25 | 1 | Simplify membership in the universal set instead of passing the membership proof to `rw`. |
| [InverseRam](lean/MathProofs/DyadicRank/InverseRam.lean) 58:39 | 1 | Supply `trivial` for the simplified scalar cost equality after the store proof. |

**Written increment.** The [proof map](lean/docs/dyadic-rank.md) follows [Sections 129–132](preprints/dyadic-rank/paper.tex).

* `48c2af94d` and `8afa7bc5c` transpose an arbitrary reverse seed. A perturbation of a scratch cell cannot affect the output or any input. Thus all scratch adjoints return to zero. Perturbing one input by its own weight shows that earlier scaled contributions survive. Only the output slot needs a new seed. Both register arrays are initialized once per prime. Each input adjoint is scaled once at the end.
* `2483ac59c` and `e18eb78f5` push bounded frames into a fixed array with arbitrary initial contents. The carry of one decrement detects the empty stack and the low bits select the next frame. A frame reserves two tag bits, three register addresses and two old residue words. The two increments use the same old destination adjoint and the second reads the updated register file.
* `39184034b` and `0b77a8240` use $R=(p+2)n+3p+2$ registers per file, $D=(n+1)C_p$ frame slots, $a=\lceil\log_2 R\rceil$ address bits and $L=\lceil\log_2(D+1)\rceil$ cursor bits. The subtotal is $2Rb+D(2+3a+2b)+L$ logical bits. With $e$ retained pairs the segmented schedule omits $1+e$ instructions. At positive arity the body costs at most $2C_p W J+1$ where $W$ is the directed degree product sum and $J$ is Section 131’s full instruction charge. The shared signed reconstruction receives the same store size at every prime. Its private charge includes two final reads in addition to reduction and scaling.
* `a9f1d2377`, `e18eb78f5` and `6fd4d3885` supply [finite checks](#tranche-57-checks). The stack reservation can exceed the original tape on sparse inputs. The cost of discovering pairs and building and delivering the instruction stream is outside the bound. The subtotal excludes physical allocation and wiring, decoding logic, transient arithmetic state, CRT storage and staging. The fast rank-dependent rates and complete bit-time theorem remain open.

**Bakkie handoff.** The Lean, checker and paper inputs are at `6fd4d388567d9995501ce72ba840924c1b5289f9`. The family tree is `d4cb38cc6bca2120dc09980da7c3433bb2a52464`, the aggregate blob `cad120a9e17dc50f47e2e0129da35763684561a8` and the audit blob `24214070b53d9232b17d7775c4e06f83d0d12cc5`. Commits `79914ab26` and `0b77a8240` extend the [audit](lean/DyadicRankAudit.lean) and [reproduction recipe](#reproduction-and-evidence). Static checks found all 319 family modules reachable and all 495 internal imports in order. The audit expects 320 modules including the aggregate and requests 1,945 axiom reports on 1,911 distinct names, with 50 new directives. Across 322 Lean files including the aggregate, audit and preserved research source, the whole-word scan found zero `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers. Bakkie still needs a fresh build, a completed audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and exact kernel replay coverage.

**Paper.** Commit `166eeaeee` extends [TeX](preprints/dyadic-rank/paper.tex) through Section 132, SHA-256 `9e929083537cab8e31c0d18c0f8a23d81940136ceef4d6565d164ef83f094244`. The coordinator’s 132-page [PDF](preprints/dyadic-rank/paper.pdf) at `a1e5a8b01b31` covers Section 128, SHA-256 `c523c8b7732dde7f9f0cebe5b2465a9386316d8e07abe857080b35f70115e528`. Regeneration and comparison are pending.

## Tranche 58 · Instructions and frames in one array

**PARTIAL · UNVERIFIED.** The fetch and fast-forward check found the clean PR head at `d7120367a633deb39fec13f8e4321696585b1959`. Coordinator verification of that revision on bakkie was pending at handoff. No Lean, build or installation ran on xanthe.

**Inspection before new work.** The three files below still match repair commit `0e2100341` byte for byte. All six sites in bakkie's `verify-20261226s/182.log` for `7c8c9018eada` appear repaired, covering all eight diagnostics. None required another edit by inspection. The build remains outstanding.

| Old site | Check against the current definitions |
|---|---|
| [TapeWords](lean/MathProofs/DyadicRank/TapeWords.lean) 28:34, three cases | After the gate equations and the two word specifications, each value equality simplifies to `True`. The tactic tries `trivial` first. The remaining costs are zero, the addition rate or the product rate, all at most their sum. |
| TapeWords 95:11 and 98:11 | Clearing and applying both `inc_spec` equations reproduces `restore`, in the product case with the old operands in reverse order. Both simplified first conjuncts have proof `trivial`. |
| TapeWords 117:30 | The rewrite targets the successor of the tail length only. The inductive allowance and the pop allowance retain the identical factor `2*price b`. |
| [PairFormula](lean/MathProofs/DyadicRank/PairFormula.lean) 19:25 | `simp only` uses the proposition `mem_univ` to remove the first filter conjunct and leaves exactly the four required tests. |
| [InverseRam](lean/MathProofs/DyadicRank/InverseRam.lean) 58:39 | Both scalar branches charge the same product. After simplification the second conjunct is `True`. The first retains the unchanged scratch witness and the scalar store proof. |

**Written increment.** The [proof map](lean/docs/dyadic-rank.md) links the statements of [Sections 133–136](preprints/dyadic-rank/paper.tex). All claims below concern the written source and the stated logical schedule.

* `7b65dca43` restricts all pair literals to $0,1,-1$ and reserves a stop after the final instruction. One decrement of the $(b+1)$-bit prime supplies the negative unit for every pair at that prime, even if $q=2^b$. The stop uses the unused fourth frame tag.
* `9b15e25d6` and `4ca38cea4` write each formula directly into the frame array. Every forward read frees its own slot for an old-operand frame. Higher writes preserve the earlier instructions during emission. Lower writes preserve every later instruction and the stop during execution. The list machine serves as the reference for the complete array, cursor and registers.
* `df64a33f9` and `0ef2799b2` share the summation invariant and signed feed with the original list solver. Let $l'$ count the instructions, $e$ the retained pairs, $h_0$ the frame transfer charge and $L$ the cursor width. The added body allowance per prime is $l'(2h_0+L+2)+2eh_0$. Preparation of the negative unit adds $b+2$ once per prime. With $J_*=J+2h_0+L+2$ the body costs at most $C_p V J_*+1$. For $p>0$ replace $V$ by twice the directed walk count.
* `41baea76d` and `0d6c6401c` size and initialize the store once for the signed solve. The least capacity for this layout is $d=\max_t(l_t+1)$ with zero for an empty pair list. Thus $d\le\min(D,l'+e)$, strictly below the full tape length $1+l'+e$. The two files, shared store and cursor subtotal is $2Rb+dH+L$ bits. The cursor keeps the original width. The sizing and initialization costs include increments, maximum tests, word selection for the maximum, record writes and terminal tests.
* `938b409e8` feeds that exact array through all primes and recovers the signed entries, sums and dense output. The setup fee also has a directed walk bound at positive arity. `0e2362ecc` and `91f418806` make proof steps explicit after source review. The [finite comparison](#tranche-58-checks) checks the packed solver on measured and fixed arrays.

**Scope.** The prices assume the retained expression trees. The implementation still needs to find eligible pairs, form and access the trees, and account for traversal continuations, temporary storage, index conversions, tag and literal decoding circuits, wiring, physical allocation and general control. A bound in terms of two-step walks can be cubic. The unconditional rank-dependent bound and end-to-end bit time remain open.

**Bakkie handoff.** The Lean, checker and TeX inputs are at `91f4188062a115d3aad5cccb8726fe6854e63411`. The family tree is `68a0a0ef63627616fbc98ecf74890d4a457a7816`, the aggregate blob `091849590f4a48125ef95e87719c03fcebcc691d` and the audit blob `337ae217259a73f8df2a55525ad22d239b8ab427`. Static checks found all 329 family modules reachable and all 510 internal imports in [reproduction order](#reproduction-and-evidence). The [audit](lean/DyadicRankAudit.lean) expects 330 modules including the aggregate. It requests 1,995 axiom reports on 1,961 distinct names, with 50 added directives covering every new public theorem. A source scan of 332 Lean files including the aggregate, audit and preserved research source found no whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers. Pending on bakkie are a fresh build, an exhaustive audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and exact kernel replay coverage.

**Paper.** Commit `66c28c6b9` extends [TeX](preprints/dyadic-rank/paper.tex) through Section 136, SHA-256 `7fd3002bbc8e321d1011fe976471ce0d4d12f3f82184e23606751604b538d11d`. A static check found balanced braces, math delimiters and environments. The coordinator’s 132-page [PDF](preprints/dyadic-rank/paper.pdf) at `a1e5a8b01b31` still covers Section 128, SHA-256 `c523c8b7732dde7f9f0cebe5b2465a9386316d8e07abe857080b35f70115e528`. PDF regeneration and comparison remain pending.

## Tranche 59 · Discovering pairs from neighbor lists

**PARTIAL · UNVERIFIED.** The initial fetch and fast-forward found the clean PR head at `b6c7ac0ee3f0e0ca992698452f84d1e7e4d7cc19`. Before extending the solver I compared all six sites in bakkie's `verify-20261226s/182.log` at `7c8c9018eada` with their definitions and the repair in `0e2100341`. The three files still match the repair byte for byte. All eight diagnostics appear addressed by inspection.

* [TapeWords](lean/MathProofs/DyadicRank/TapeWords.lean) 28:34 covers three gates. The value equalities reduce to true, and the costs are zero, $2(b+1)$ and $4(b+1)b$, each bounded by the sum of the last two. At 95:11 and 98:11 the two updates agree with `restore`, including the order $y u_j,x u_j$ for a product. The simplified equalities use `trivial`. At old 117:30, the targeted successor rewrite leaves the factor $2\,\mathrm{price}(b)$ intact for the induction and the single pop.
* [PairFormula](lean/MathProofs/DyadicRank/PairFormula.lean) 19:25 uses `mem_univ` as a simplification fact to remove the universal membership test.
* [InverseRam](lean/MathProofs/DyadicRank/InverseRam.lean) 58:39 uses the scalar store witness and `trivial` for the matching charge after simplification. Both scalar definitions use the same reciprocal test and the same charge.

No further repair was indicated at these sites. A fresh build on bakkie is pending.

**Written increment.** The [proof map](lean/docs/dyadic-rank.md) tracks the ten new modules for [Sections 137–140](preprints/dyadic-rank/paper.tex). The following statements describe the written Lean sources and their logical schedules.

* `6eb62c028` builds one full directed panel using the existing row dictionaries. Each source enumerates distinct events $(a,y)$ with arcs $x\to a\to y$. Summing their lengths by middle vertex gives exactly $W=\sum_a d^-(a)d^+(a)$. Each surviving image is prepended to a bucket for $y$. The first insertion also records the key. The resulting list of touched keys and each image list have no repetitions.
* `aed925daf` keeps distinct endpoints with at least $p$ images. A prefix test suffices and retains the entire bucket. At zero arity, skip the host and give every distinct ordered pair an empty image list. `discover_spec` identifies the exact support without a looplessness assumption. For $p>0$, the output has at most $2W$ records. For raw list length $m'$ and $h=\lceil\log_2 n\rceil$ (zero at $n=0$), the discovery allowance is
  $$
  \begin{aligned}
  \overline D={}&(n+m')[3(h+1)+1]+n(h+2)+1+n(h+6)\\
    &+m'(h+4)+W[4(h+1)+8]+W[2(h+1)+p+6].
  \end{aligned}
  $$
  The actual schedule uses the panel's returned charge, the distinct arc count for the second-row reads and the touched count for the final tests. At $p=0$ it charges $1+2n+n^2(h+5)$.
* `780105825` constructs the trees directly from the discovered lists and increasing role indices. The nested sums may have a different order from the finite-set expressions. The proofs compare values over every commutative ring, instruction counts, maximum register offsets and the restriction on literals. The integer and modular profile arguments use the dual-number instance of this comparison.
* `7d88b696c` transfers the measured depth, initialization fee, scaled adjoints and body allowance to the resulting tree list. Let $F_0$ count all tree nodes and one list cell per pair. Then $F_0\le l'+e$, with $l'$ the instruction total and $e$ the pair count. `19a0f0a53` adds the discovery charge and $(2+k)F_0$ for one tree write, one survey read and one read per prime. Under the signed weight bound and loopless hypothesis, `walkProfile_spec`, `walkProfile_sum` and `writeWalks_spec` cover the signed entries, row sums and staged dense matrix. `walkLimit_degree` substitutes $2C_pW$ for $l'+e$ in the positive-arity estimate.
* `b7f0419d9` and `09813db3a` check discovery against direct membership tests, then supply the actual job lists to the measured store. The second revision matches the tail-first traversal of each inner sum and checks a specific sequence of leaf loads. [Finite results](#tranche-59-checks) are separate from Lean verification.

**Scope.** The new path removes supplied eligible pairs and supplied trees as inputs to the measured solver. It charges logical trie operations, list events and tree records. The extra tree charge counts records in the completed expressions, with no claim that the cost of computing each merged row or producing every node is one bit operation. Physical storage of events, tries and trees, allocation, addressing, traversal stacks, decoding, wiring and full control still need bounds. The directed walk count can be cubic. The unconditional rank-dependent rate and end-to-end bit time remain open.

**Bakkie handoff.** The Lean, checker and paper inputs are at `c47c613b2393ba20778e54d5b7324323ff94165b`. The family tree is `41871d48904b6eb7c468a7f07da2e74f8273775a`, the aggregate blob `29877cfa9509912019ee0b348bcb4095667d3518` and the audit blob `efc0ff353cbd110043f07523483a59a93b700684`. The static check reached all 339 family modules with all 524 internal imports in [reproduction order](#reproduction-and-evidence). The [audit](lean/DyadicRankAudit.lean) expects 340 modules including the aggregate. It requests 2,058 axiom reports on 2,024 distinct names. The 63 new directives cover every new public theorem. A source scan of the 342 Lean files including the aggregate, audit and preserved research source found no whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers. No Lean, build or installation ran on xanthe. Pending on bakkie are a fresh build at `-M49152` with one build per worktree, an exhaustive audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and exact kernel replay coverage.

**Paper.** Commit `23dd9ad2f` extends the [TeX](preprints/dyadic-rank/paper.tex) through Section 140, SHA-256 `833c79ef193eac3162fdc77a14a417a7025fd9d8d36c8052d4b24deaf44d29a0`. Static checks found balanced braces, math delimiters and environments. The coordinator’s 132-page [PDF](preprints/dyadic-rank/paper.pdf) still covers Section 128, SHA-256 `c523c8b7732dde7f9f0cebe5b2465a9386316d8e07abe857080b35f70115e528`. PDF regeneration and comparison are pending.

## Tranche 60 · One instruction template per arity

**PARTIAL · UNVERIFIED.** The clean worktree and fetched PR head both started at `8c682202fb915a57b6ae47df0b811f56597dea86`. Before extending the solver I checked all six sites of the eight bakkie diagnostics at `7c8c9018eada`. The three files have no diff against the repair `0e2100341`.

* [TapeWords](lean/MathProofs/DyadicRank/TapeWords.lean) 28 uses `trivial` on the simplified value goals for the three gates. The two nonzero prices in `Bits.plus_spec` and `Bits.times_spec` are the two summands of `price`. Lines 95 and 98 simplify to the same updates as `restore` with both increments after clearing the destination. At old line 117 the successor rewrite now expands only the length times the full pop allowance, matching `Nat.add_le_add h.2 hc`.
* [PairFormula](lean/MathProofs/DyadicRank/PairFormula.lean) 19 supplies `mem_univ` to `simp only` to discharge the membership conjunct of `mem_filter`.
* [InverseRam](lean/MathProofs/DyadicRank/InverseRam.lean) 58 supplies the unchanged scalar matrix to `store_spec`. Both branches at depth zero charge $(2B+1)(\mathrm{price}(B)+6t)$, so the simplified charge goal is true.

No further change at these sites was indicated by inspection. Bakkie verification is pending.

**Written increment.** The [proof map](lean/docs/dyadic-rank.md) lists ten new modules for [Sections 141–144](preprints/dyadic-rank/paper.tex).

* `a643bd517` moves the collision recurrence to products of role labels. Substituting an image commutes with a merge. The resulting template has only fixed instructions and loops with flat bodies. The state transition of any instruction consumer agrees with a visit to the full ordered expression.
* `9ca6866b0` counts $A$ fixed instructions, $B$ instructions across all loop bodies and $J$ loops. A bucket of length $d$ gives exactly $A+Bd$ instructions, before the stop. Testing the formula bound on synthetic lists of lengths zero and $C_p+1$ yields $A+1\le C_p$ and $B\le C_p$. Since $J\le\min(A,B)$, the template uses $T=A+B+J\le 3C_p-2$ logical records.
* `340ef1c48` shares the size comparison and execution of the loaded store with the tree path. `639f8b743` compares whole sweeps on an arbitrary initial array. `747aefe8e` connects them to signed recovery and factors out the degree estimate for the program budget. The signed conclusions in `templateProfile_spec`, `templateProfile_sum` and `writeTemplate_spec` use the loopless host and weight hypotheses of Section 128.
* `67448d6cb` pushes each bucket from its tail into a separate array. The scan compares the cursor with the exclusive end before every read. For a discovered bucket, $g=\lceil\log_2(n+1)\rceil$ bits suffice for both the cursor and each image. Put $\rho=4g+1$. Beyond the logical read itself, each iteration charges one comparison, one increment, address and data fields and a branch. Each scan also charges $g+1$ for the final test.
* `1c07008ec` includes the scans in the signed bound. `3ce713b8b` computes the instruction allowance from lengths alone. For $e$ jobs with $U$ stored images, write $V_*=e+U$ and $l'=Ae+BU$. At zero arity $U=0$. Each pass costs the following additional units for job reads, template traffic, image reads and checked array access.
  $$
  P=e+l'+JV_*+J\bigl[e(g+1)+U\rho\bigr]\le e+2l'+l'\rho.
  $$
  Retain $T+V_*$ records and add $T+2V_*+(1+k)P$ to discovery and the Section 136 schedule for $k$ requested primes. The first two terms count template writes and the read and write of each job and image during reversal. For $p>0$, `resident_le` gives at most $3C_p+2W$ retained records. `templateLimit_degree` uses $V_*\le 2W$ and $l'+e\le 2WC_p$ throughout the bound.
* `9698db5cf` and `fba59b961` supply a separate [finite check](#tranche-60-checks). It compares the stream directly with the tree emitter and checks the same dirty-store execution using the streamed instructions.

**Scope.** The solver no longer stores or constructs an expression per pair. This removes host-specific row merges and recursive visits to the expanded expression from its instruction source. The bounds mix logical records and specified column charges. They do not include physical allocation and resizing, discovery storage, the bit cost of compiling the arity template, reversing buckets and locating each array, traversal of outer lists, decoding and wiring. The walk count can be cubic. The unconditional rank-dependent rate and end-to-end bit time remain open.

**Bakkie handoff.** The Lean, checker and paper inputs are at `670a92c2bdb8d1ce4e337d6276fc01fd2810104a`. The family tree is `f3bc1b4c8247387d60cb749cab76ea04870d2b2f`, the aggregate blob `05839a386e377289eaab4ce7ac1a74f4ebb3f048` and the audit blob `28db664f9a9a850ebf3b447c26bca6c623a25bd5`. A static import traversal reached all 349 family modules. All 543 internal imports respect the [reproduction order](#reproduction-and-evidence). The [audit](lean/DyadicRankAudit.lean) expects 350 modules including the aggregate and requests 2,111 axiom reports on 2,077 distinct names. The 53 new directives cover the 52 new module theorems and `programLimit_degree`. A scan of 352 Lean files including the aggregate, audit and preserved research source found no whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers. No Lean invocation, build, install or PDF render ran on xanthe. The coordinator still needs a fresh build at `-M49152` with one build per worktree, an exhaustive audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and complete kernel replay.

**Paper.** `670a92c2b` extends the [TeX](preprints/dyadic-rank/paper.tex) through Section 144, SHA-256 `0f88448be0d02f3a771648970531d69bcd8b8b6113239c994aa003d5de6797f7`. Static checks found balanced braces, groups, math delimiters and environments. The coordinator's 132-page [PDF](preprints/dyadic-rank/paper.pdf) still covers Section 128, SHA-256 `c523c8b7732dde7f9f0cebe5b2465a9386316d8e07abe857080b35f70115e528`. Regeneration and comparison are pending.

## Tranche 61 · One directory and one image array

**PARTIAL · UNVERIFIED.** The worktree was clean at `858bc1fda29870cc15289a53622ef461e5b7c223`. Fetch and fast-forward found the same PR head. Before extending the solver I checked all six sites of the eight bakkie errors at `7c8c9018eada` against the corresponding definitions. The three files have no diff from the repair in `0e2100341`.

* [TapeWords](lean/MathProofs/DyadicRank/TapeWords.lean) 28 handles the simplified value in each of the three gates with `trivial`. The nonconstant prices in `Bits.plus_spec` and `Bits.times_spec` match the summands of `price`. At 95 and 98, clearing the destination and applying both increments gives the updates in `restore`, including the saved product operands in the order $y,x$. At old line 117 the successor rewrite targets the length alone, leaving the factor $2\,\mathrm{price}(b)$ intact in the induction hypothesis and the pop allowance.
* [PairFormula](lean/MathProofs/DyadicRank/PairFormula.lean) 19 uses `mem_univ` in `simp only`, leaving exactly the four tests for a middle image.
* [InverseRam](lean/MathProofs/DyadicRank/InverseRam.lean) 58 keeps the unchanged matrix as the scalar store witness. The scalar inverse and the stored result have the same reciprocal test and charge. The price conjunct uses `trivial` after simplification.

Inspection indicated no further edit at those sites. Compiler confirmation remains pending.

**Written increment.** The [proof map](lean/docs/dyadic-rank.md) lists eleven new Lean modules for [Sections 145–148](preprints/dyadic-rank/paper.tex).

* `f3abe67da` generalizes the contiguous interval predicate to arbitrary cells. `213cbe96d` reuses the controller's word concatenation and splitting to encode both endpoints and one absolute end in a single header. With $g=\lceil\log_2(n+1)\rceil$, the two arrays occupy $5ge+gU$ logical payload bits for $e$ headers and $U$ images. The final counts fit $2g$ and $3g$ bits respectively. For $p>0$, `counts_degree` gives $e\le\lfloor W/p\rfloor$ and $U\le W$. For $p=0$ the headers have end zero.
* `60d88c88c` appends the images directly in discovery order. At each new job start with $A+1$ cells and add $B$ per image in parallel with the absolute cursor increment. Take the maximum when appending the header. `a73056918` uses this word for initialization. The resulting array has the exact previous capacity $d$, including stops, with $d\le\min(A+Bn+1,Ae+BU+e)$. There is no instruction survey.
* `d9f44d29b` and `f99feb7c0` read the directory forwards and each image range backwards. The previous absolute end is the lower bound. The reader compares before decrementing, including at a repeated end. `pass_eq` identifies the full state from any initial store and gives the additional price. `512f8bdae` counts reads in the loop body and compares the two sources. `6788fa77a` makes the decoded end and fold proof explicit.
* `2d3d3578c` connects the packed source to signed recovery, row sums and dense output under the loopless and weight assumptions of Section 128. The [audit](lean/DyadicRankAudit.lean) and [reproduction order](#reproduction-and-evidence) include the comparison added in `512f8bdae`. The common opening pays for each source pass once per prime. With $T$ template writes, $F$ the packing fee, $k$ requests and $P_*$ the new source fee per sweep, `packedLimit_split` adds discovery and $T+F+kP_*$ to the Section 136 allowance after removing its survey $Q$. The directed walk substitutions apply to packing, initialization and all prime calls in `packedLimit_degree`.

**Scope.** The packed source eliminates the outer job list during prime calls, individually located arrays, bucket reversals and the separate size pass. Discovery still produces lists. The schedule charges logical transfers and specified columns. It leaves physical allocation and growth, discovery storage, compiling and decoding the arity template, input list and fuel control, register address conversion, wiring and total peak memory open. The walk count can be cubic. There is no unconditional rank-dependent or end-to-end bit-time result.

**Bakkie handoff.** The Lean, checker and TeX inputs are at `6fb6585dd3f3a545dc3b166ac775864765cfb0dd`. The family tree is `3e2b690e445489a80708bd9c5b8166f495b94a04`, aggregate blob `6bab7bbe9c9cfa8bfe538d93ea4a9f5b926ae6a0` and audit blob `0eb16bd92f6e292ad4393090a7e848ca8e392921`. Static traversal reached all 360 family modules. All 563 internal imports respect the reproduction order. The audit expects 361 modules with the aggregate. Its 2,157 directives request reports for 2,123 distinct names. The 46 additions cover the 44 public theorems in the new modules and the two helpers made public for reuse. Across 363 Lean files including the aggregate, audit and preserved research source the scan found no whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers. No Lean invocation, build, install or PDF render ran on xanthe. Pending on bakkie are a fresh build with `-M49152` and one build per worktree, the full axiom audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and complete kernel replay with the missing-module control.

**Paper.** `6fb6585dd` extends the [TeX](preprints/dyadic-rank/paper.tex) through Section 148, SHA-256 `e39587d71a322442f55f7f6812d38bf99ab7017666f48a0e3a98442f4ce660ad`. Static checks found balanced braces, groups, math delimiters and environments. The coordinator's 132-page [PDF](preprints/dyadic-rank/paper.pdf) still covers Section 128, SHA-256 `c523c8b7732dde7f9f0cebe5b2465a9386316d8e07abe857080b35f70115e528`. Regeneration and comparison are pending.

## Tranche 62 · Streaming discovery

**PARTIAL · UNVERIFIED.** The clean worktree and the fetched PR branch both started at `5a26ec10396f8fd5b19cc7b4f71bb6a5e5e84253`. The fast-forward found no intervening commit. Before extending the solver I compared the three files behind the eight bakkie errors at `7c8c9018eada` with the repair in `0e2100341`. They still match byte for byte.

* [TapeWords](lean/MathProofs/DyadicRank/TapeWords.lean) line 28 handles the three simplified gate values with `trivial`. The two prices are the summands of `price` by `Bits.plus_spec` and `Bits.times_spec`. Lines 95 and 98 handle the simplified update after clearing and applying both increments. The multiplication case uses the saved operands in the order $y,x$ required by `restore`. At old line 117, `Nat.succ_mul` targets only the length times the full pop allowance, preserving the induction and step prices.
* [PairFormula](lean/MathProofs/DyadicRank/PairFormula.lean) line 19 uses `mem_univ` under `simp only`, discharging the universal membership test from `mem_filter`.
* [InverseRam](lean/MathProofs/DyadicRank/InverseRam.lean) line 58 uses the same scalar matrix in the store and the inverse specification. The charges on both sides reduce to $(2B+1)(\mathrm{price}(B)+6t)$, leaving a true charge conjunct.

All six sites appear repaired by inspection. No further edit to those files was indicated. Compiler confirmation is pending.

**Written increment.** [Sections 149–152](preprints/dyadic-rank/paper.tex) and the [proof map](lean/docs/dyadic-rank.md) cover eleven new Lean modules.

* `e09a5a24c` and `d4864d9ac` record first visits and fold the two neighbor lists directly. The panel still supplies distinct keys in order of last occurrence. The two right folds visit exactly the former walk list in reverse. `16810a8a0` packs each head and each link into a word with $g=\lceil\log_2(n+1)\rceil$ high bits and $2g$ low bits. The high field is a count or vertex. The low field is a zero-based pointer. Every suffix is duplicate-free, so even the largest updated chain length and next free address fit.
* `d30e37f4d` and `79a666a37` drain only touched endpoints. The reverse reader returns the old job order. The head at each endpoint is cleared, including for rejected and diagonal buckets. On exit all $n$ heads can be reused. For one source, the number of nodes is bounded by both the number of distinct arcs and $W$. The three temporary arrays take at most $4gn+3g\min(m',W)$ logical payload bits for $m'$ raw entries. At $p=0$ the loader skips the host and all three arrays.
* `6e1d19d03` threads the builder through all sources. `50a9acf96` partitions inserted nodes into retained and skipped images. On loopless hosts every two-step walk creates a node. `d78b27859` uses carry arithmetic for the length increment, the widened threshold test and the chain decrement. The decreasing word controls termination. Each retained chain at positive arity pays one final failed decrement. `35887c431` shares the fetched neighbor row with its meter and makes the writer width explicit.
* `c6034dcc9` separates the one-time discovery charge from the common table solver. `load_spec` identifies the entire builder with the Section 146 result, including peak capacity and packing charge. `linkedProfile_eq` isolates the exact difference in discovery charge before any assumptions on the weights. The loopless host and signed weight hypotheses of Section 128 give all entries, row sums and dense output in `linkedProfile_spec`, `linkedProfile_sum` and `writeLinked_spec`. The walk bound applies to setup and the prime loop via `linkedLimit_degree`.

**Scope.** The new source omits the event list, per-source bucket trie and host-wide job list. The panel still contains neighbor lists. The prices mix logical allowances and specified columns. The storage subtotal excludes the panel, the packed destination, accounting fields, control, physical allocation and growth, and any copies during evaluation. The costs of reading lists backwards, template generation and decoding, other loops' fuel, register address conversion, external wiring and total peak memory remain open. The walk bound can be cubic. The unconditional rank-dependent rate and end-to-end bit time remain open.

**Bakkie handoff.** The code, checker and paper inputs at `2bf007b45bf41521acaeca41bf5989af2e0ebac1` have family tree `f6bd82c7f84e6337d6b038a01b17e97130810cb9`, aggregate blob `96cefde77d786a650dac9dda0a51fc76b8cb2a75` and audit blob `71df5d5cdaa06db49b89b44111b7b803c7d59846`. Static import traversal reached all 371 family modules. All 579 internal imports respect the [reproduction order](#reproduction-and-evidence). The [audit](lean/DyadicRankAudit.lean) expects 372 modules including the aggregate and requests 2,209 reports for 2,175 distinct names. The 52 additional directives cover 50 public theorems in the new modules and two shared table theorems. A source scan across 374 Lean files including the aggregate, audit and preserved research file found no whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers. No Lean invocation, build, install or PDF render ran on xanthe. Bakkie still needs one fresh build per worktree at `-M49152`, the axiom audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay with the missing-module control.

**Paper.** `acbdcfd8b` extends the [TeX](preprints/dyadic-rank/paper.tex) through Section 152, SHA-256 `5ee04459e16f47e5670366c6a6e5d804cbe737567b95b92e6459239e2367062a`. Static checks found balanced braces, environments, groups and math delimiters. `2bf007b45` updates the paper README and proof map. The coordinator’s 132-page [PDF](preprints/dyadic-rank/paper.pdf) still covers Section 128, SHA-256 `c523c8b7732dde7f9f0cebe5b2465a9386316d8e07abe857080b35f70115e528`. Regeneration and comparison are pending.

## Tranche 63 · Staged neighbor index

**PARTIAL · UNVERIFIED.** The predecessor left eleven `Neighbor` modules at `fbcb20fa364618d14f3c19f54ffec96ded07198b`. The [proof map](lean/docs/dyadic-rank.md) and Sections 153–156 of the [paper](preprints/dyadic-rank/paper.tex) now describe this path. No predecessor checker result is assumed.

* `902f0372d`, `c2e979330` and `7f8ba0af6` introduce bounded scans, a persistent stamp per target and one temporary row. A right-to-left scan takes the last occurrence of each distinct key. The supplied width $r$ must fit every raw row length. Computing a sufficient width from unknown input is outside this price.
* `c82d9494d` and `55043c07a` preserve installed intervals across appends and keep the stamps fresh for every remaining source. Reading both stored intervals forwards recovers the earlier linked order. The positive-arity sweep returns the same packed builder. Zero arity needs no neighbor rows.
* `0efe3f15c` and `fbcb20fa3` charge the index and both hops, bound the larger of the staging and sweep payloads and transport the signed conclusions under the hypotheses of Section 128. With $n$ vertices and $m'$ raw symbols, one extra bit of sufficient raw width costs $n+4m'$ units at positive arity.

## Tranche 64 · One forward pass and late compilation

**PARTIAL · UNVERIFIED.** The successor starts at `fbcb20fa3`. The [module map](lean/docs/dyadic-rank.md) links the statements of Sections 157–160 to their sources. The [bounded checks](#tranche-64-checks) cover the staged and forward paths.

**Inspection first.** The untracked [neighbor checker](preprints/dyadic-rank/check_neighbors.py) passed oversized thresholds up to 64 to a packed builder that expands the arity template before consuming the job stream. Even an empty stream could trigger factorial expansion. `be5a13662` preserves the checker, exercises these thresholds directly in discovery and guards the bounded packing tests against arities above four. This explains a risk in the code. The cause of the earlier machine load is undetermined. `fc2d164d2` makes the ascending cursor branch and stamp update rewrite explicit and shares the positive-arity checker sweep.

**Order and space.** `b217413d0` feeds raw symbols straight into the stamp table. The proof compares the first-occurrence scan with the staged scan on virtually reversed rows. Only the specification uses reversal. The order of jobs or images can change, but the allowed sets, eligible pairs, individual signed terms and counts $m_0,W,C,T,U,e$ agree. Here $m_0$ counts distinct arcs, $W$ two-hop walks, $C$ nodes, $T$ touched keys, $U$ retained images and $e$ jobs. No input row or raw width is requested at $p=0$. For $p>0$ the discovery saving against any sufficient width $r$ is

$$D_r-D_f=n(r+1)+m'\bigl(2\tau(r,g)+2r+1\bigr).$$

`862113b7d` bounds every prefix, including partial rows with repeats, by the final distinct-arc count. At positive arity the reservation including the complete packed destination is

$$8gn+gm_0+3g\min(m_0,W)+g(5\lfloor W/p\rfloor+W).$$

This measures logical fields. The bound does not provide physical allocation, growth, accounting registers, copying or the peak for the full program.

**When to compile.** `825c8f75c` separates the affine meter from the arity template while retaining the existing writer statements. `10e4eca35` packs at $b_*=\lceil\log_2(n+2)\rceil$ with intercept zero and slope one. The peak is zero for no jobs and otherwise one plus the longest image count. A first failed decrement implies that no pair is eligible. Any nonzero summand would inject all middle roles into the allowed set of distinct endpoints. Thus every pinned entry vanishes separately. This branch costs $D_f+(b_*+1)+1$ through the zero profile, with no template, frame initialization or prime sweep. A peak of one at zero arity still requires a solve.

`1436963b8` uses the successful decrement result $a\le\min(n,U)$ to recover the exact program capacity by $a$ full-width additions of the template slope. The two packed arrays and cursors survive the change of width. Writing $L$ for the original stack width and $F$ for the Section 146 packing price, the live setup excluding template writes and initialization is

$$D_f+F(b_*)+2(b_*+1)+a(b_*+1+L),\qquad F(L)-F(b_*)=(L-b_*)(U+2e).$$

The packing difference is a credit before the guard and sizing charges. A net speedup is not guaranteed.

**Output and scope.** `eca6fb7c8` admits any covering order with correct depth and packing credit in `runTable_from`. Under the loopless host and bounded signed weight hypotheses, `forwardProfile_spec` and `forwardProfile_sum` target every literal entry and role sum. `forwardLimit_degree` substitutes the degree bounds and `writeForward_spec` adds the dense copy charge, including zeros. Template production and decoding on the live branch, full control and memory costs, wiring, the rank-dependent joint bound and the end-to-end bit bound remain open.

**Bakkie handoff.** The inputs at `c5c51cfecbb7f88c6e8630b5b06c54eb3150120d` have family tree `3b220d9b84e06631f3e9338bb3e452e363434e00`, aggregate blob `e5d1fdf2042246b5a6a3cd1d2f1b82d71e4b8478` and audit blob `d5172eec8cdff7c6cde32b0560109188a61b675e`. Static traversal from 286 direct aggregate imports reached all 394 family files. All 613 internal imports respect the [reproduction order](#reproduction-and-evidence). The [audit](lean/DyadicRankAudit.lean) expects 395 modules including the aggregate and requests 2,310 reports for 2,276 distinct names. The 50 additional requests cover 44 public `Forward` theorems and six shared statements. All 51 public `Neighbor` theorems are also listed. A text scan of 397 Lean files including the aggregate, audit and preserved research file found no whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers.

No Lean invocation, build, install or render ran on xanthe. The coordinator still needs a fresh bakkie build at `-M49152`, one build per worktree, an axiom audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay with the missing-module negative control. Static checks leave elaboration, proof validity and actual axiom dependencies unverified.

**Paper.** `aefc2b0bf` extends the [TeX](preprints/dyadic-rank/paper.tex) through Section 160, SHA-256 `8fa7b16265818f237762d5e1e49ff022d47dddaef9ff925305a5f69e9f657765`. Braces, environments, groups and math delimiters balanced in the source and separately in each new section. `c5c51cfec` updates the [README](preprints/dyadic-rank/README.md) and proof map. The 132-page [PDF](preprints/dyadic-rank/paper.pdf) still ends at Section 128, SHA-256 `c523c8b7732dde7f9f0cebe5b2465a9386316d8e07abe857080b35f70115e528`. Regeneration and comparison are pending on bakkie.

## Tranche 65 · Growing the neighbor array

**PARTIAL · UNVERIFIED.** The fetched head was `2f27fa19d6e1` and the worktree was clean. This tranche addresses physical growth of the forward neighbor array in obligation 4. The [module map](lean/docs/dyadic-rank.md) links the new source to Sections 161–164. Only the [small standalone checker](#tranche-65-checks) ran. No previous checker, Lean invocation, build, install or render ran on xanthe.

**Growth policy.** `7a98e4d19` and `955dab13e` specify a block, a checked descending copy and a write into a reserved slot. Let $g=\lceil\log_2(n+1)\rceil$ and $h=2g$. A new key in a full block of $c$ slots requires a block initialized with $2c+1$ copies of that key. One $h$-bit adder with carry input one suffices. Indeed, $c+1$ is a power of two strictly below $2^h$ whenever a further key fits. The copy uses the same address at both ports. A last successful decrement writes slot zero. A failed decrement makes no access.

**Integration.** `ea11b01dd` and `c654d4dee` place the capacity test after the stamp test, preserve all spans and pass the padded array into both forward interval scans. No trim is required. Live length, job order, packed images, maxima and sweep counters agree with the compact version. `afe48f846` shares the live-length bill and the template guard with the earlier implementation. The new solver adds the growth fee once, including when no job survives. Zero arity still bypasses the input entirely. Under the hypotheses of Section 128 the source targets every signed entry, each row sum, the degree bound and dense readback with the previous packing credit. `64e0d4a60` makes the induction arguments of the copy explicit.

**Counts and bounds.** `ad6e9f61c` and `e1adde9b5` track old and new blocks simultaneously. For $d$ live keys put $j=\lceil\log_2(d+1)\rceil$ and $c=2^j-1$. The four statistics are $j$ requests, $c-j$ copied slots, $2c-j$ initialized slots and $c+\lfloor c/2\rfloor$ peak slots. The first two fit $h$ bits each and the others fit $h+1$ bits each. The extra fee $E$ counts a fullness test per accepted key, a capacity addition, request, retirement and failed borrow per new block, one decrement and two transfers per copied slot, and a transfer per initialized slot. Branches are included. The ordinary write and cursor advance are already in $D_f$.

$$E+(7g+1)j=(2g+1)d+(14g+5)c,\qquad E\le(30g+11)d.$$

At positive arity $d=m_0$ on completion. The payload bound counts the overlap during construction and all padding in the linked sweep. With $W$ distinct two-hop walks the bound is

$$\max\{5gn+3gm_0,\ 8gn+2gm_0+3g\min(m_0,W)+g(5\lfloor W/p\rfloor+W)\}.$$

**Scope.** Allocation, initialization and retirement remain primitives. The charge counts transfers into initialized slots and treats each request and retirement as one unit. The payload bound excludes allocator internals, control, registers and accounting storage. Linked scratch and packed destination arrays still have logical reservations. Their growth, the external input interface, template construction and decoding, full memory and wiring charges, fast rank-dependent bounds and end-to-end bit time remain open.

**Bakkie handoff.** `42ba78a3e` adds the checker, imports, reproduction order and audit requests. At `64e0d4a602d39efc53d18e42b7e832695160e930` the family tree is `50b0c736eaed306045df93f34f5e040ace7df5ca`, the aggregate blob is `23573533600af419df6bb63f1323f8da78f3acac` and the audit blob is `9f1af3df2364457384ed63915499737958a5e8f3`. Static traversal from 297 direct imports reached all 405 family modules. All 630 internal imports follow the [reproduction order](#reproduction-and-evidence). The [audit](lean/DyadicRankAudit.lean) expects 406 modules with the aggregate. Its 2,349 explicit requests cover 2,315 distinct names, including all 39 new public theorems. A scan of 408 Lean files including the aggregate, audit and preserved research source found no whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers.

The coordinator still needs one fresh bakkie build per worktree at `-M49152`, the axiom audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay with the missing-module negative control. Elaboration, proof validity and axiom dependencies remain unverified.

**Paper.** `722be3fb1` extends the [TeX](preprints/dyadic-rank/paper.tex) through Section 164, SHA-256 `1201e5f209ad9da28dae81015714a0f3e56969a582c6372f824065b8a7d546b1`. Braces, environments, groups and math delimiters balanced in the source and separately in each added section. `bf38abbaa` updates the [README](preprints/dyadic-rank/README.md) and proof map. The 132-page [PDF](preprints/dyadic-rank/paper.pdf) remains at Section 128, SHA-256 `c523c8b7732dde7f9f0cebe5b2465a9386316d8e07abe857080b35f70115e528`. A fresh render and comparison are pending on bakkie.

## Tranche 66 · Reusing the linked scratch arrays

**PARTIAL · UNVERIFIED.** The fetch and fast-forward check confirmed the clean predecessor at `9129545357e7`. Inspection found no specific predecessor fix to make before taking up the linked-array growth question in obligation 4. The [module map](lean/docs/dyadic-rank.md) covers Sections 165–168. Only the [new bounded checker](#tranche-66-checks) ran on graph inputs. No prior checker, Lean invocation, build, install or PDF render ran on xanthe.

**Sizing.** `a4e949de8` scans the padded neighbor index before the first insertion at positive arity. Let $g=\lceil\log_2(n+1)\rceil$, $h=2g$, $d=m_0$ distinct arcs and $W$ distinct two-step walks. For each source $x$ the survey reads the first-hop keys $a$ and takes the difference of the two $h$-bit ends stored at $a$. This gives the out-degree of $a$ without scanning that row. Set

$$B=\max\left(\{0\}\cup\left\{\sum_{a\in L_x}|L_a|:x\in V(G)\right\}\right)\le\min(d,W),\qquad t=\min(n,B).$$

The node array has $B$ slots and the endpoint array $t$. `4764cedab` counts the actual first-hop reads and uses that count in the fee. The counted pass returns the same peak and observes $d$ reads. The count is used only for accounting.

**Reuse.** `042868bd9` makes the two-hop fold identity independent of the visit function. Two bounded cursors replace the logical append positions. Each slot below a cursor agrees with the compact array. `e96a7b268` transfers the chain reads and the reverse endpoint scan to those prefixes. Every source starts with cleared heads, arbitrary scratch contents and two zero cursors. The same arrays return with unchanged capacities. At $n=0$ the arrays are empty and need no initial vertex. At $p=0$ the existing zero-arity branch skips the survey and both reservations.

**Space and cost.** `8e84a0463` gives the exact node maximum for the linked layout on loopless hosts. Each two-step walk needs a node before the endpoint and threshold tests. The endpoint bound can be loose. The full scratch payload including heads is $g(3n+3B+t)\le4gn+3g\min(d,W)$ bits. Section 163's sweep allowance therefore covers all reserved scratch slots, the padded neighbor index and the logical destination. The extra charge for sizing, initialization and reuse at positive arity is

$$J+A=8g+7+n(18g+4)+d(16g+3)+B(5g+1)+t(2g+1)\le8g+7+n(20g+5)+d(21g+4).$$

**Signed solver.** `d18446ca1` factors the common bill and final solver out of the growth path. The sweep preserves the ordered headers and images, peak, packing charge and counters. The signed run pays the new fee once, including when the first decrement finds no jobs. Under Section 128's hypotheses the source targets every signed entry, the role sums and dense readback with the Section 160 packing credit. At positive arity the two extra fees together add at most $8g+7+n(20g+5)+m'(51g+15)$ to that section's degree budget.

**Scope.** The source implements fixed reservations and reuse of both linked scratch arrays under the block primitives. It leaves allocator internals, physical growth of the packed headers and images, accounting registers, the external input interface, template construction and decoding, full control and wiring, the fast rank-dependent bound and end-to-end bit time open. The charges mix word operations and transfers. They do not measure runtime.

**Bakkie handoff.** `686b452fc` registered the first twelve modules and added the checker. `4764cedab7273c53605d1eb9dbdbb6c799507239` added the counted pass and completed the Lean inputs. The family tree is `5a91b826c31a8da4a1d699c3ba83ca2d9806c25a`, aggregate blob `f37acc68b783a117e1d7b12b5695c382ec0d3eb2` and audit blob `234c5ad5cf82a89d51e7ad09a2d224a49b6373cb`. Static traversal from 310 direct aggregate imports reached all 418 family files. All 649 internal imports respect the [reproduction order](#reproduction-and-evidence). The [audit](lean/DyadicRankAudit.lean) expects 419 modules with the aggregate. Its 2,397 explicit requests cover 2,363 distinct names, including 45 public theorems in the thirteen new modules and three shared theorems. A scan of 421 Lean files including the aggregate, audit and preserved research file found no whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers.

The coordinator still needs a fresh bakkie build at `-M49152`, one build per worktree, an axiom audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay with the missing-module negative control. Static inspection and finite comparisons leave elaboration, proof validity and actual axiom dependencies unverified.

**Paper.** `24871675a` extends the [TeX](preprints/dyadic-rank/paper.tex) through Section 168, SHA-256 `4708408c68b643208e28ac45108d3f481ec035b1929e4a101b3cad33a1367eb1`. Braces, environments, groups and math delimiters balanced in the full source and separately in each added section. `b733e6e49` updates the [README](preprints/dyadic-rank/README.md) and proof map. The 132-page [PDF](preprints/dyadic-rank/paper.pdf) remains at Section 128, SHA-256 `c523c8b7732dde7f9f0cebe5b2465a9386316d8e07abe857080b35f70115e528`. Regeneration and comparison are pending on bakkie.

## Tranche 67 · Growing the packed destination

**PARTIAL · UNVERIFIED.** The clean worktree and the fetched PR branch both started at `0fb75265cdf15a44ba54e864575f0d6dcfe02e2b`. The fast-forward check found no additional commits. Inspection of the outstanding work in obligation 4 identified two places where using allocated sizes would break a growing implementation. The prime reader would consume spare headers, and the bill would charge for unused slots. The [proof map](lean/docs/dyadic-rank.md) covers the two changes and the writer in Sections 169–172. Only the [new bounded checker](#tranche-67-checks) ran on graph inputs. No previous suite, Lean invocation, build, install or render ran on xanthe.

**From chains to padded blocks.** `36a48a6e1`, `9c6dcc237` and `da2e33bda` give both arrays a live cursor and a separate capacity. Let $g=\lceil\log_2(n+1)\rceil$. The header address and payload use $(2g,5g)$ bits, the image address and payload $(3g,g)$. The two blocks grow independently by Section 161's checked copy rule. The linked reader folds each qualifying chain directly into the image block. The next header commits the resulting absolute image end. The prefix invariants compare the ordered arrays, both cursors and the measured peak with the specification. The three discovery counters and the scratch reservations survive. At zero arity the vertex loops still write $n(n-1)$ headers, all with end zero, without requesting any input or image block.

**Reader and solver.** `0d7085392` factors the stopping word out of the packed pass and shares the compilation guard, frame sizing and recovery. The new reader stops at the live header count $e$. All image ranges end at or below the live image count $U$. `Destination.read_eq` compares complete sweeps for arbitrary templates, primes and incoming stores. `4aba3d612` bills both lengths from the cursors. `destinationProfile_eq` targets the scratch result with the two growth charges added once. The Section 128 assumptions still apply to the pin, sum and dense readback statements. The Section 160 packing credit remains. No surviving job implies zero additional growth charge.

**Cost.** `a9db6ab9d` and `20e142f9b` separate the ordinary write from the fullness test and the extra work on a full block. At live length $d$ put $j_d=\lceil\log_2(d+1)\rceil$ and $c_d=2^{j_d}-1$. For address width $D$ and payload width $P$, the growth charge $R$ satisfies

$$R+(2D+3P+1)j_d=(D+1)d+(5D+4P+5)c_d.$$

The measured fee uses requests, copies and fills. Since $c_d\le 2d$, the two blocks together add at most $(62g+11)e+(41g+11)U$. At positive arity substitute $\lfloor W/p\rfloor$ and $W$ respectively for a degree bound in terms of the distinct two-step walks.

**Space.** `198c4d236` handles both a boundary between jobs and a cut inside a chain. Put $k_d=c_d+\lfloor c_d/2\rfloor$. The retained and simultaneous payload bounds are

$$Y=g(5c_e+c_U)\le 2g(5e+U),\qquad X=g\max(5k_e+c_U,5c_e+k_U)\le 3g(5e+U).$$

The retained payload is exactly $Y$. The upper bound $X$ allows one relocation alongside the full allocation of the other block. At positive arity the sweep including the padded neighbor index and scratch therefore fits $8gn+2gm_0+3g\min(m_0,W)+3g(5\lfloor W/p\rfloor+W)$ payload bits. The separate construction bound of Section 163 is unchanged.

**Scope.** The new source addresses packed growth under the block primitives. Allocator internals, the external input interface, accounting registers, template generation and decoding, full control and wiring, the fast rank-dependent bound and end-to-end bit time remain open. These schedule counts do not measure runtime.

**Bakkie handoff.** `02aa47c9f` registered the fourteen modules, audit requests, checker and [reproduction order](#reproduction-and-evidence). At the last Lean change `20e142f9bcdaee1d2949e87c80bf4b08ded8f528` the family tree is `af8972d07615f7fe878895a445ff37e2319e6c04`, aggregate blob `b63fe192689ee19d53f3b1c8763ee7c8df0b621c` and audit blob `7a4e644cb1b57983c9f0b734bacb566040c4cde2`. Static traversal from 324 direct imports reached all 432 family files. All 676 internal imports follow the recorded order. The [audit](lean/DyadicRankAudit.lean) expects 433 modules including the aggregate. It contains 2,447 explicit requests for 2,413 distinct names. The 50 new requests cover 47 public theorems in the new files and three shared theorems. A scan of 435 Lean files including the aggregate, audit and preserved research file found no whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers.

The coordinator still needs one fresh build per worktree on bakkie at `-M49152`, an axiom audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay with the missing-module negative control. Elaboration, proof validity and axiom dependencies remain UNVERIFIED.

**Paper.** `85cc2f747` extends the [TeX](preprints/dyadic-rank/paper.tex) through Section 172, SHA-256 `6fa06fa476a25524b4798abaaf7295e615a6e178bb562d3c4d26552a05437169`. Braces, groups, environments and math delimiters balanced in the full source and each new section separately. `5c735fbdb` updates the [README](preprints/dyadic-rank/README.md) and proof map. The 132-page [PDF](preprints/dyadic-rank/paper.pdf) remains at Section 128, SHA-256 `c523c8b7732dde7f9f0cebe5b2465a9386316d8e07abe857080b35f70115e528`. Two fresh renders and comparison are pending on bakkie.

## Tranche 68 · Exact reservation for packed output

**PARTIAL · UNVERIFIED.** The clean worktree and fetched PR branch started at `b6c3b802d974493bc2a21c01e8777f0cac70f501`. The fast-forward check found no newer commit. Inspection of the previous growth and linked sweep found no confirmed new diagnostic. This increment addresses the packed allocation part of obligation 4. No Lean invocation, build, installation, PDF render or older checker suite ran on xanthe. The only graph exercise was the [new bounded check](#tranche-68-checks).

**Two measured lengths.** `775383a67` factors the traversal over a consumer with a rule for valid chains. The original growing writer remains an instance. `c1be3a4b2` supplies a consumer that reads the stored head length and ignores the pointer. With $g=\lceil\log_2(n+1)\rceil$, its $2g$-bit and $3g$-bit adders compute the exact number $e$ of eligible pairs and the total $U$ of their images. No retained chain is followed during sizing. This traversal still builds the source rows. Zero arity uses only the two vertex loops.

**Fixed banks.** `5950c235b` and `c6d288ab2` check the capacity of each typed array against the corresponding word before replay. The sizes themselves must fit those widths. Capacity failure returns `none` before any destination write. A successful loan of $H,A$ slots leaves both tails unchanged at all positions starting at $e,U$. The arrays occupy $g(5H+A)$ bits, including spare slots. The second sweep reuses the index, scratch arrays and cleared heads returned by the first. It follows qualifying chains once. It skips replay altogether at $e=0$. `0e5b9feda` shares `Packed.passTo_eq` between both kinds of writer. It compares the complete prime pass on live segments with the pass on compact arrays.

**Provisioning and signed recovery.** `162d8a902` supplies exactly the measured lengths with one initialization of each array. These sizes always pass. The destination then occupies precisely $g(5e+U)$ bits. This realizes Section 163's sweep allowance for the fixed destination, including the padded index and linked reservation. `da5d7e8b5` compares the signed charges and registers the modules, audit requests, checker and [reproduction order](#reproduction-and-evidence). The statements for pins, role sums and dense output retain the Section 128 hypotheses.

**Cost comparison.** Write $b=\lceil\log_2(n+2)\rceil$. Let $J$ be Section 175's repeat traversal fee, zero when $e=0$. Relative to the scratch charge $S$, the new schedule adds $F=17g+3+e(5g+b)+J$ and credits $C=bU$. The writer adds one to the head length once per job, eliminating the previous per-image peak additions. Lending existing arrays has no supply charge in this schedule. For fresh arrays include $P=g+5+e(7g+1)+U(4g+1)$. The signed charge $T$ satisfies $T+C=S+F+P$. In particular $T=S+18g+8$ with no eligible pair. The growing destination costs $S+R_*$, so fresh reservation costs no more than growth exactly when $F+P\le R_*+C$. Each schedule charges its own packing overhead once per solve. The successful-run price excludes any unmodeled work in the provider.

**Scope.** Exact sizing, checked acceptance or rejection and tail preservation address one allocator component. The borrowed version assumes existing banks. The fresh version retains block requests and retirement as primitives. General allocator internals, the external input interface, accounting storage, template construction and decoding, full control and wiring, fast rank-dependent bounds and end-to-end bit time remain open.

**Bakkie handoff.** At the last Lean edit `0e5b9fedaa70658a8e643781da4c63e56787cdf2` the family tree is `812db9cdc459c16f2a046927a99d0ed38a9c7e3f`, aggregate blob `98c8f316161051ea000e134b5c249206fa6fa8fd` and audit blob `aecb18305a39accefe33e08d14d8b9414646d1c2`. Static traversal from 338 direct imports reached all 446 family files. All 698 internal imports follow the recorded order. The [audit](lean/DyadicRankAudit.lean) expects 447 modules including the aggregate. It requests 2,492 reports on 2,458 distinct names. The 45 new requests cover 43 public theorems in the fourteen new modules and two shared theorems. A source scan of 449 Lean files including the aggregate, audit and preserved research proof found zero whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers.

Elaboration and proof validity are **UNVERIFIED**. The coordinator still needs one fresh build per worktree on bakkie with `-M49152`, an axiom audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay including the missing-module negative control. The static counts above describe sources and requests only.

**Paper.** `386ac1059` extends the [TeX](preprints/dyadic-rank/paper.tex) through Section 176, SHA-256 `a96098dd61274dfa2cb09fe722e0cafa454ebb56338b0b2f22ad916f1240ccc8`. Braces, groups, environments and math delimiters balanced in the document and in each new section separately. `4950e9b44` updates the [README](preprints/dyadic-rank/README.md) and [proof map](lean/docs/dyadic-rank.md). The 132-page [PDF](preprints/dyadic-rank/paper.pdf) still ends at Section 128, SHA-256 `c523c8b7732dde7f9f0cebe5b2465a9386316d8e07abe857080b35f70115e528`. Two fresh renders and comparison remain pending on bakkie.

## Tranche 69 · Scoped allocation in two packed banks

**PARTIAL · UNVERIFIED.** The clean worktree started at `e2eab6d89c71947890a9f8d6711d3e6f2ce89a4b`. Fetch and fast-forward found the same PR head. Inspection of the previous reservation sources found no confirmed new diagnostic. This increment addresses allocator internals for obligation 4. No Lean invocation, build, installation, render or earlier checker suite ran on xanthe.

**Allocation at nonzero tops.** `d41b1b1fe` and `a05f108ed` check the header and image requests on their respective word ports. Given capacities $H,A$ and current tops $i,j$, both full sums must fit. Testing just the low words could accept a wrapped end. Each port agrees with Section 76’s push on rejection and on the returned end. `1d7fadd2d` starts the existing linked replay at $i,j$ and writes the intervals $[i,i+e)$ and $[j,j+U)$, where $e,U$ are the measured counts. Old words on both sides survive. A single failed claim returns the entire original store. `3f9ca4df2` shares the guarded loader with Section 174, starts the prime pass at both saved positions, and restores the incoming tops on release. The schedule takes no slice or copy of either destination bank.

**Sequential and nested calls.** `c706fcf0a` and `63a6c4c51` give the contract for a group of queries on the same vertex type. Empty demand is $(0,0)$. A single call needs $(e,U)$. Sequential composition takes the componentwise maximum because the second call receives the first call’s released storage. Nesting adds the outer demand to the inner demand. The outer reader resumes on the memory returned by its child. If the child fails, the parent pops its own allocation on that same memory and propagates failure. Either outcome preserves the caller’s prefixes, array sizes and tops. Released slots may contain new values.

The [program contract](lean/MathProofs/DyadicRank/PoolProgram.lean) and [nested solver](lean/MathProofs/DyadicRank/PoolNested.lean) keep natural-number demands in the specification. Execution uses measured lengths and bounded tops. For valid banks a group with demand $(d_H,d_A)$ succeeds exactly when $d_H\le H-i$ and $d_A\le A-j$. Under the Section 128 hypotheses each successful query retains its own signed answer and bound. Full bank payload is $g(5H+A)$ bits, including old and spare words, where $g=\lceil\log_2(n+1)\rceil$. This excludes the storage of other inputs, suspended results, counters and control frames.

**Successful charges.** `316bacc84` carries measured lengths through the compilation guard, signed pins, role sums and dense transmission. `ca430c66d` gives the comparison and registers the sources. `229628849` separates the resumed-call proof and makes the port widths explicit. With Section 175’s extra charge $F$, image credit $C$ and scratch baseline $S$, one successful pooled query has charge $T$ satisfying $T+C=S+F+20g+2$. The difference above a loan at zero comprises two sums, two additional carry tests and three copies of a pair of tops. The capacity comparisons already occur in $F$. The pool is strictly cheaper than the fresh provider exactly when $20g+2<g+5+e(7g+1)+U(4g+1)$. Three jobs suffice. With zero jobs $T=S+37g+5$.

**Scope.** The two backing arrays are supplied. This handles release in reverse order for the packed destination. Provisioning the underlying memory, arbitrary frees, the other block providers, failure costs, storage and scheduling of nested calls, the external interface, template generation and decoding, full control and wiring, fast rank-dependent bounds and end-to-end bit time remain open.

**Bakkie handoff.** At the last Lean edit `a05f108ed1eb4c0454a5fd32d68eb9603e20e492` the family tree is `7aa09d98300fee16f8d983cd72b8357c9eb4e08a`, aggregate blob `1b5cf86ba36e1ae8a2965c3a795b358848137c2c` and audit blob `9fe10822e9826ef1acc8ea9d653a8568c27dae90`. Static traversal from 351 direct imports reached all 459 family files. All 719 internal imports follow the [recorded build order](#reproduction-and-evidence). The [audit](lean/DyadicRankAudit.lean) expects 460 modules including the aggregate. Its 2,549 requests cover 2,515 distinct names. The 57 added requests cover all 52 public theorems in the thirteen new modules and five shared theorems. A source scan of 462 Lean files including the aggregate, audit and preserved research proof found zero whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers.

Elaboration and proof validity remain **UNVERIFIED**. The coordinator still needs one fresh build per worktree on bakkie with `-M49152`, the axiom audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay including the missing-module negative control. The counts above concern the source text and requested reports only.

**Paper.** `904b8ee4a` extends [TeX](preprints/dyadic-rank/paper.tex) through Section 180, SHA-256 `9669ed1122b6606b1b80202fa3c5df7325bd36db0d3eb00abed0829b99cdc131`. Braces, groups, environments and math delimiters balance across the document and in each new section. `d29c5a19a` updates the [README](preprints/dyadic-rank/README.md) and [proof map](lean/docs/dyadic-rank.md). The unchanged 132-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 128, SHA-256 `c523c8b7732dde7f9f0cebe5b2465a9386316d8e07abe857080b35f70115e528`. Two fresh renders and comparison remain pending on bakkie.

## Tranche 70 · First fit and arbitrary release

**PARTIAL · UNVERIFIED.** Fetch and fast-forward confirmed the clean predecessor at `76c0bbb6bb7f3bd488969def539ecbaa396e06fa`. Inspection of the pool sources found no confirmed new diagnostic. This increment addresses the arbitrary release and allocator storage part of obligation 4. No Lean invocation, installation, build, render or earlier checker suite ran on xanthe.

**Placement and release.** `8ed1e08a1` adds a forward first-fit scan. `bd392f9b2` charges the address, payload and control of each bitmap transfer and records who owns each run. A live table entry stores two starts, ends and lengths plus a peak. Each occupied position belongs to exactly one live slot. Release reads the current entry, clears its runs, empties the slot and leaves all payload words intact. An empty or missing slot rejects release without a change. Indices name current occupants. A stale index can name a new query after reuse.

`c4c07d02a` and `5ff4d1cf5` connect the staged measurement and replay to the two searches. The chosen slot must exist and be empty. Each bank must have a contiguous clear run at least as long as its measured request. These conditions are necessary and sufficient for this layout. Failure returns the original heap. Success chooses the least start in each bank independently. A release followed immediately by the same request at the same index succeeds with starts no larger than the former ones. A complete call restores the bitmaps and table exactly. Released payload words can retain new data.

**Bounds and signed output.** `c3065232d` and `5b7f9f6c4` give the [storage and charges](lean/MathProofs/DyadicRank/BitmapRates.lean), [occupancy bound](lean/MathProofs/DyadicRank/BitmapOccupancy.lean), [trace invariant](lean/MathProofs/DyadicRank/BitmapTrace.lean) and [signed and dense output](lean/MathProofs/DyadicRank/BitmapOutput.lean). If a bank of capacity $C$ has $s$ occupied cells, a request for $k$ cells reads at most $\min(C,(s+1)k)$ bits on either outcome. When $(s+1)k\le C$, one of the first $s+1$ disjoint blocks of length $k$ must be clear. On success the number of bit reads equals the exclusive end, even for a zero request. The occupancy count is used in the proof alone.

At $g=\lceil\log_2(n+1)\rceil$ the five arrays occupy $g(5H+A)+H+A+mJ$ logical bits, where $H,A$ are the two capacities, $m$ is the number of table slots and $J=1+15g+\lceil\log_2(n+2)\rceil$. Section 184 charges both searches, marking and clearing, three lookups and two table updates. It keeps the previous comparisons as slack. The Section 128 hypotheses still apply. The signed reader can resume on the current arrays after any finite sequence of acquisitions and releases at **other** slots, including failed attempts. The trace theorem concerns preservation. It does not bill all intervening work to the resumed query.

**Scope.** This is a sequential allocator within supplied banks. The caller chooses the index and retains each suspended query’s inputs and two accounting totals. Provisioning the banks, charging initial metadata fills, finding slots, protecting against stale indices, pricing rejected work and suspended state, other allocation providers, template generation and decoding, full control and wiring, the fast rank-dependent bound and end-to-end bit time remain open.

**Bakkie handoff.** At the last Lean edit `5ff4d1cf5a6178be76f579260cef804e4dcce14c` the family tree is `b3212734c575ce3ac7c880626f5fa49e16e8fee2`, aggregate blob `2d5036ba13550183edfdb999a3ce7b9355a7596d` and audit blob `b5f7579df75f6f7b68a74d05b17fa4f38693aeca`. Static traversal from 367 direct imports reached all 475 family modules. All 739 internal imports follow the [recorded order](#reproduction-and-evidence). The [audit](lean/DyadicRankAudit.lean) expects 476 modules including the aggregate. Its 2,605 requests name 2,571 distinct declarations. The 56 new requests cover every public theorem in the sixteen added modules. The longest added module has 130 lines. A scan of 478 Lean files including the aggregate, audit and preserved research proof found zero whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers.

These are source checks only. Elaboration and proof validity remain **UNVERIFIED**. The coordinator still needs one fresh build per worktree on bakkie with `-M49152`, the axiom audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay including the missing-module negative control.

**Paper.** `937aeb97d` extends [TeX](preprints/dyadic-rank/paper.tex) through Section 184, SHA-256 `2bc98700a73cf920a83f300d1fbfb0d64065c1cc1c85836c71e9d79df73931b6`. Braces, groups, environments and math delimiters balance across the document and in each new section. `3c692749a` updates the [README](preprints/dyadic-rank/README.md) and [proof map](lean/docs/dyadic-rank.md). The unchanged 132-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 128, SHA-256 `c523c8b7732dde7f9f0cebe5b2465a9386316d8e07abe857080b35f70115e528`. Two fresh renders and comparison remain pending on bakkie.

## Tranche 71 · Provisioning and slot selection

**PARTIAL · UNVERIFIED.** The clean worktree started at `b811e7b38401c1ecea4f212c3d217b3892559442`. Fetch and fast-forward found the same PR head. Source inspection of the sixteen preceding bitmap modules found no confirmed new diagnostic. This tranche addresses the provisioning and selection parts of obligation 4. No Lean invocation, build, installation, render or earlier checker suite ran on xanthe.

**Capacity.** `d418bee92` and `bb358a6c1` count [forbidden starts](lean/MathProofs/DyadicRank/BitmapGaps.lean). A positive live length $s$ blocks at most $s+k-1$ starts of a positive request of length $k$. Sum over positive lengths to obtain $D_k$, taking $D_0=0$. When $D_k+k$ fits the bank, the first $D_k+1$ candidates include a free run. On either outcome $D_k+k$ bounds bit reads. Use the better of this and Section 182's bound on each port.

For $m$ slots and length limit $L$, [reserve](lean/MathProofs/DyadicRank/BitmapCapacity.lean) $K(m,L)=mL+(m-1)(L-1)$ cells using natural subtraction. Whenever one slot is free, at most $m-1$ intervals contribute to $D_k$. Thus each bank has enough space despite arbitrary release order. The [one-cell-short example](lean/MathProofs/DyadicRank/BitmapSharp.lean) allows arbitrary placements. Minimality over traces reachable from an empty first-fit bank is open.

**Provisioning and selection.** `fa3ebcab4` checks the two port limits before narrowing, fills the five arrays with checked cursors and includes the final tests. `4ba568dab` and `71ea9dcdd` find the first vacant slot and [allocate](lean/MathProofs/DyadicRank/BitmapAllocate.lean) before any intervening edit. For requests respecting both length limits, a full table is the only reason for rejection. This branch returns the initial heap and its scan charge without inspecting the graph. A suspended reader survives all allowed commands omitting the release of its own index. Reuse still identifies the current occupant.

**Signed results.** `51a0a4280` and `c17a6837b` connect the [signed service](lean/MathProofs/DyadicRank/BitmapService.lean), [batch](lean/MathProofs/DyadicRank/BitmapBatch.lean) and [dense output](lean/MathProofs/DyadicRank/BitmapDense.lean). For positive arities at least $q$ and at most $W$ two-step walks per graph, header and image limits $\lfloor W/q\rfloor,W$ suffice if the aggregate capacities fit. Splitting the old `Packed.lengths_fit` proof exposes the bounds $n^2,n^3$ and shows the one-slot plan always fits, even on zero vertices. The batch takes common arity, order, weight bound and initial bank. It threads the returned heap through successive calls, preserves the ordered signed entries and both credits, and charges the five initial fills once, skipping the payload fills at zero vertices. Section 128's hypotheses still apply.

**Scope.** The length limits are hypotheses on incoming queries. The selector has no precomputed length oracle. Plan arithmetic and validation, obtaining and retiring physical backing storage, multi-slot demands beyond the existing ports, out-of-plan failures, stale indices, suspended state and accounting storage, batch control and output retention, template generation and decoding, wiring, fast rank-dependent bounds and end-to-end bit time remain open.

**Bakkie handoff.** `f8f8bc95a` registers the modules. `b648fd1f2` and `8d817f6c3` make the fill and interval arguments explicit. At the last Lean edit `8d817f6c34955bb19160a9bb281c09d5550f0621` the family tree is `92f571359e82a2a491980e5d670eb37cc38ab9ea`, aggregate blob `60e66f16c2f644e3e5cc3e6946fc01f0b4454a0c` and audit blob `74c5c2cd7c39c445524240884f9970eafd6a345c`. Static traversal from 382 direct imports reached all 490 family modules. All 760 internal imports follow the [recorded order](#reproduction-and-evidence). The [audit](lean/DyadicRankAudit.lean) expects 491 modules including the aggregate. Its 2,654 requests name 2,620 distinct declarations and cover all 49 new public theorems. The fifteen new modules have at most 86 lines each. Scanning 493 Lean files including the aggregate, audit and preserved research proof found zero whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers.

These source checks leave elaboration and proof validity **UNVERIFIED**. The coordinator still needs one fresh build per worktree on bakkie with `-M49152`, the axiom audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay including the missing-module negative control.

**Paper.** `f20fb6987` extends [TeX](preprints/dyadic-rank/paper.tex) through Section 188, SHA-256 `77e965f9d2429a42ea393afc888c65e246959d4e3a735b846faf79e22d23dc16`. Braces, groups, environments and math delimiters balance across the document and within each added section. `2734a4ff6` updates the [README](preprints/dyadic-rank/README.md) and [proof map](lean/docs/dyadic-rank.md). The 132-page [PDF](preprints/dyadic-rank/paper.pdf) remains unchanged at Section 128, SHA-256 `c523c8b7732dde7f9f0cebe5b2465a9386316d8e07abe857080b35f70115e528`. Two fresh renders and comparison remain pending on bakkie.

## Tranche 72 · One word per page

**PARTIAL · UNVERIFIED.** The clean worktree began at `c83beeaf6f125e879bc4ee17a827b4d96797c1db`. Fetch and fast-forward found the same head. The brief supplied no fresh bakkie diagnostic. Inspection of the preceding plan, selector and signed service led to the following increment on obligation 4. No Lean invocation, build, installation, render or earlier checker suite ran on xanthe.

**Unrestricted page count.** `551310ecf` uses the one-slot plan on each [local page](lean/MathProofs/DyadicRank/PageLocal.lean). Any request fits a free page. Its only slot is vacant, so both forbidden-start sums vanish and the two scans read exactly the requested lengths. The outer index uses $d=\lceil\log_2(m+1)\rceil$ bits for $m$ pages, independently of the local $2g$ and $3g$ ports. This removes the aggregate port and input length hypotheses for this layout, at the price of reserving $n^2$ headers and $n^3$ images on every page.

**Lifetime.** `762344838` through `9238cd1aa` implement a [fixed free stack](lean/MathProofs/DyadicRank/PageStack.lean), [inventory](lean/MathProofs/DyadicRank/PageArray.lean), claim, arbitrary release and initialization. The live suffix enumerates the free indices without repetition. A release of a live page always has room to push its index. A second release before reuse is a no-op. `58f988f00` preserves the [reader](lean/MathProofs/DyadicRank/PageTrace.lean) across any commands omitting its release. A page number addresses the current occupant. The caller retains its two accounting totals and signed inputs.

**Backing words.** `768d9d139` through `46b222ac0` encode the [five arrays](lean/MathProofs/DyadicRank/PageImage.lean) with a presence bit, preserving dirty cells. For $H=n^2$, $A=n^3$, $g=\lceil\log_2(n+1)\rceil$ and record width $J$, put $B=g(5H+A)+H+A+J$. `f7c9c2cb3` through `5452df882` initialize and update an [array of page words](lean/MathProofs/DyadicRank/PageStore.lean). The [run](lean/MathProofs/DyadicRank/PageRun.lean) reserves $m(B+d)+d$ bits for this array, the free numbers and the cursor. `4744000b4` identifies the [cursor](lean/MathProofs/DyadicRank/PageOccupancy.lean) with the number of live records. A full store refuses before decoding a page or inspecting the graph. Both refusal paths preserve the entire encoded state.

**Signed output.** `8e93c7abe` and `74b703645` include [five page transfers](lean/MathProofs/DyadicRank/PageReply.lean) in a successful call. The two stack transfers, cursor test, two cursor changes and branch allowance bring this addition to $5B+12d+11$. Under Section 128's hypotheses, [sendPage_spec](lean/MathProofs/DyadicRank/PageOutput.lean) sends all $(2+p)n$ signed entries after any sequence preserving the held index. The local bitmap charge uses the two measured lengths. Setup and intervening commands are separate. The next claim reuses the released index.

**Scope.** The implementation assumes indexed arrays and charges whole-word transfers. Acquiring and retiring the underlying storage, materializing the lengths, pricing the encoder and decoder, temporary space, wiring, suspended state, accounting counters, the outer controller, template generation and decoding, fast rank-dependent bounds and end-to-end bit time remain open. The compact shared plan still needs its port checks and request limits. No result covers stale handles, invalid page numbers or corrupted words.

**Bakkie handoff.** The final Lean sources at `a7e19359dcf2ded7b3497133c68eb19e1c05faec` have family tree `3555515ff6d295e25d5c169ca227122a39a4f604`, aggregate blob `7c3f4df3a06daa2f24eb98f40b1cb7e1622a2b2f` and audit blob `19651b5ef1925ebda452103a480e31db36fe208f`. The seventeen new modules have at most 71 lines each. Static traversal from 399 direct imports reached all 507 family modules. All 785 internal imports follow the [recorded order](#reproduction-and-evidence). The [audit](lean/DyadicRankAudit.lean) expects 508 modules including the aggregate. Its 2,705 requests name 2,671 distinct declarations and include all 51 new public theorems. The 510 Lean sources including the aggregate, audit and preserved research source contain zero whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` markers.

These source checks leave elaboration and proof validity **UNVERIFIED**. The coordinator still needs one fresh build per worktree on bakkie with `-M49152`, an axiom audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay with the missing-module negative control.

**Paper.** `d4ab253b0` adds Sections 189–192 to [TeX](preprints/dyadic-rank/paper.tex), SHA-256 `de267060434b6405b2fdf14d044d255571c026b726007179c0bb4e6be1535d61`. The source checks balanced braces, groups, environments and math delimiters throughout and in each new section. The [proof map](lean/docs/dyadic-rank.md) and [paper README](preprints/dyadic-rank/README.md) describe the new scope. The 132-page [PDF](preprints/dyadic-rank/paper.pdf) remains at Section 128, SHA-256 `c523c8b7732dde7f9f0cebe5b2465a9386316d8e07abe857080b35f70115e528`. Regeneration and layout checks are pending on bakkie.

## Tranche 73 · A contiguous bit array

**PARTIAL · UNVERIFIED.** The worktree fast-forwarded from `50ecde02b0ed` to `59abc89b5e28268b4b3fd71b21a772bf906f9e80`. Only the coordinator’s PDF had changed. The coordinator reported exit code 1 for `verify-20261227a` on bakkie at `50ecde02b0ed` with `-M49152`. No Lean invocation, build, installation or render ran on xanthe.

### Repairs before new modules

`ba9167548` addresses all seven reported locations without changing the five theorem statements. Line numbers below refer to the failed revision. The build must be repeated to establish which errors have cleared.

| Source and line | Reported diagnostic | Source change |
|---|---|---|
| [SegmentAdjoints](lean/MathProofs/DyadicRank/SegmentAdjoints.lean) 70 and 82 | Unsolved goals in `part_clear` and `part_entry` | Apply dual-number extensionality. The primal fields agree by reduction. The two tangent goals reduce to the scratch direction and the input mark. |
| [PairProfiles](lean/MathProofs/DyadicRank/PairProfiles.lean) 23 | Invalid rewrite motive in `term_jet` | Simplify label membership and both products together so the condition and its decision procedure stay aligned. |
| [WalkSelect](lean/MathProofs/DyadicRank/WalkSelect.lean) 86 | Unsolved goal in `mem_ends` | Isolate the positive-arity candidate and payload equalities before expanding the filter. `e8d1b38f1` makes the payload reduction explicit. |
| [ProjectionRam](lean/MathProofs/DyadicRank/ProjectionRam.lean) 130, 156 and 103 | Unsolved stability and final goals, application type mismatch in `projectOn_spec` | Fix the inverse base in the stability proof and transport the inverse and charge through a single grid computation. |

### Storage and signed readback

`cab2e77f8` and `f5f8cea8a` give a [bit transfer](lean/MathProofs/DyadicRank/SlabBits.lean) and [checked reservation](lean/MathProofs/DyadicRank/SlabBoot.lean) at a supplied frontier $k$. For page width $B$, page count $m$ and $d=\lceil\log_2(m+1)\rceil$, the first excluded address is $z=k+m(B+d)+d$. The initial bank may be dirty. A short bank is untouched. Initialization copies the temporary page words, free numbers and cursor. Every write preserves the length and all bits beyond its field.

`44bbef0ca` and `b1e65d556` implement [claim and release](lean/MathProofs/DyadicRank/SlabActions.lean) on the bank. A claim loads the live count once. A full claim and an idle release preserve the entire array. [Reclamation](lean/MathProofs/DyadicRank/SlabReturn.lean) checks that the current frontier equals $z$ and that the count is zero. On success it returns $k$ without erasing the region. The caller keeps the descriptors and the actual frontier. A released page number addresses the current occupant after reuse.

`fa53488f0` protects the lower region through a [nested reservation](lean/MathProofs/DyadicRank/SlabNested.lean) with different dimensions. Under Section 128’s signed hypotheses, [sendSlab_spec](lean/MathProofs/DyadicRank/SlabOutput.lean) follows a held page through commands omitting its release, transmits $(2+p)n$ entries and makes its index available next. `199418b57` binds the witnesses to the corresponding graph order and page count.

`315cd8d63` gives the [setup writes](lean/MathProofs/DyadicRank/SlabSetupFee.lean) and separate bit-probe counts. A full claim reads $d$ bits. An idle release reads $B$. Each successful edit takes $2B+3d$ probes. [Mirror.session](lean/MathProofs/DyadicRank/SlabSession.lean) adds one page read between successful edits for $5B+6d$ probes. This excludes other commands and setup. Section 192’s logical fee remains in the signed bound. Comparing the two numbers gives no upper bound on address arithmetic or computation between probes.

**Open scope.** The caller supplies one array of single-bit words. Only whole regions at the frontier can be returned, although pages inside a region can return in any order. Constructing the initial bank, unrestricted provisioning, bounded addresses, charging temporary storage and conversion, wiring, template generation and decoding, suspended inputs, accounting, fast rank-dependent bounds and end-to-end bit time remain open.

### Coordinator handoff

The Lean sources at `199418b5703cf53ea66411b32893c76c6e98e8a5` have family tree `40e9f97d4a8047c5ec0f17901edceb0961a39f0f`, aggregate blob `55364b75a3ee97381f97541ed8d625b34931f640` and audit blob `669ae7142fbfd1308fbf8e4bf09241e3999b21b0`. The 15 new modules have at most 69 lines each. Static traversal from 414 direct imports reached all 522 family sources. All 804 internal import edges follow the [recorded order](#reproduction-and-evidence). The [audit](lean/DyadicRankAudit.lean) expects 523 modules including the aggregate. Its 2,746 requests name 2,712 distinct declarations, including all 41 new public theorems and the five repaired statements. Scanning the family, aggregate, audit and research source gave zero hits in 525 files for whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or the `@[csimp]` attribute.

These are source checks. The coordinator still needs one fresh build per worktree on bakkie using `-M49152`, the axiom audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay with the missing-module negative control. The increment remains **UNVERIFIED**.

**Paper.** `e4f001bd7` adds Sections 193–196 to [TeX](preprints/dyadic-rank/paper.tex), SHA-256 `091fea4ca2f7e0779d9ea97388bfc11fc2bcf6d84a071c1ed8b5356d93260483`. Braces, groups, environments and math delimiters balanced throughout and in each new section. The coordinator’s TinyTeX commit `59abc89b5e28` superseded the Section 128 PDF cited in the earlier handoff. The current [PDF](preprints/dyadic-rank/paper.pdf), SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`, ends with Section 192 on page 196. Regeneration and layout checks remain pending.

## Tranche 74 · Initial supply and online growth

**PARTIAL · UNVERIFIED.** After fetching the PR branch, the worktree and the draft PR both pointed to `7f0fa136feef99016f605ec96c6170df7bfcc320`. The worktree was clean and the fast-forward was a no-op. The four modules repaired in tranche 73 are unchanged. No Lean invocation, build, installation or paper render ran on xanthe.

### Fixed capacity and online requests

* `a3a272fc6` adds [SlabSupply](lean/MathProofs/DyadicRank/SlabSupply.lean). With $m$ pages of $B$ bits, $d=\lceil\log_2(m+1)\rceil$ and $z=m(B+d)+d$, construct exactly $z$ zero bits using the checked fill loop. Its $D=\lceil\log_2(z+1)\rceil$ bit cursor reaches the limit without overflow. The logical fill fee is $z(3D+3)+4D+2$. The initializer adds the Section 192 startup and records the $z$ placement writes separately. The new bank has a mirror at offset zero, with zero occupied pages. The statement includes zero capacity.
* `7b4c62405` and `c1f89bbf3` give a different layout for a concurrency limit unknown at startup. A [scan](lean/MathProofs/DyadicRank/ElasticScan.lean) tests one flag per slot. Reuse the first vacancy, or [grow](lean/MathProofs/DyadicRank/ElasticGrow.lean) by exactly one slot if all flags are set. A [release](lean/MathProofs/DyadicRank/ElasticDrop.lean) clears only the flag. A missing or idle handle causes no edit. Storage retains the peak live count times the stride by [run_size](lean/MathProofs/DyadicRank/ElasticTrace.lean). The live set is proof data.
* `7cd3faf76` initializes a fresh universal page for each graph request. [claim_spec](lean/MathProofs/DyadicRank/ElasticClaim.lean) accepts every arity without a separate fit premise for the page. With $q$ old slots and returned index $i$, the [metered](lean/MathProofs/DyadicRank/ElasticProbes.lean) array contribution through readback and release is $\min(i+1,q)+\mathbf{1}_{i=q}(B+1)+2(B+1)+2$. This counts pushes, the overwrite, the guarded read and a separate flag test and clear. [sendElastic_spec](lean/MathProofs/DyadicRank/ElasticOutput.lean) includes this amount and the universal page setup in the signed budget. It starts the separate prime register at zero.
* `dad170c60` and `688d42b3c` allow arbitrary interleaving of graph orders. [mixed_eq](lean/MathProofs/DyadicRank/ElasticMixed.lean) projects the history onto each order. The [space identity](lean/MathProofs/DyadicRank/ElasticSpace.lean) sums $(B(n)+1)Q_n$ over distinct directory keys, with $Q_n$ the peak occupancy of order $n$. Different orders may peak at different times. Under Section 128's signed hypotheses [mixedCall_spec](lean/MathProofs/DyadicRank/ElasticService.lean) returns all $(2+p)n$ entries after a trace that omits release of the claimed pair $(n,i)$. Other orders can use the same index. `8d6b31cfe` gives [mixedCall_history](lean/MathProofs/DyadicRank/ElasticHistory.lean), so the returned directory is again reachable from empty.

**Open scope.** Logical array construction assumes the semantics of array creation and push. No result supplies physical memory on a bounded machine, prices relocation, or reclaims unused capacity across orders. The space identity excludes the directory, counts, retained bills, suspended inputs, temporary pages and other transient storage. Stale indices refer to the current occupant. The signed estimate excludes intervening traffic, directory traversal, absolute address arithmetic, actual page and template conversion, and wiring. Unrestricted physical provisioning, the fast rank-dependent bound and end-to-end bit time remain open.

### Tranche 74 handoff

The Lean inputs at `8d6b31cfe248eb7fdc2b8fa840d7be246135dfea` have family tree `2c2c4568ffb56e76d92f6a46b96a319e43e7c7b0`, aggregate blob `b94a5fae06a0b8bf544407ef351dc7d90e9b0f86` and audit blob `d98d3ecb94124b0c00834398a6408861b3a3945d`. The 16 new modules have at most 70 lines each. The 430 direct imports reach all 538 family files, and all 827 internal edges respect the [reproduction order](#reproduction-and-evidence). The [audit](lean/DyadicRankAudit.lean) expects 539 modules including the aggregate. Its 2,794 print requests cover 2,760 distinct names, including each of the 48 new public theorems once. The family, aggregate, audit and research source gave zero hits across 541 files for whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or the `@[csimp]` attribute.

The [bounded evidence](#tranche-74-checks) and static source checks leave the increment **UNVERIFIED**. Bakkie still needs one fresh build per worktree using `-M49152`, the axiom audit restricted to `propext`, `Classical.choice` and `Quot.sound`, and kernel replay with the missing-module negative control. The earlier tranche 73 repairs also await confirmation.

**Paper.** `de5a9ca6f` added Sections 197–200. `8d6b31cfe` and `b633fe3a5` added the history and signed examples. [TeX](preprints/dyadic-rank/paper.tex) SHA-256 is `14fc80c9eb5a4534261a8b41178026f42ae045ca9e8643a87b498eff14649e65`. Braces, groups, environments and math delimiters balance throughout and in each added section. The coordinator's [PDF](preprints/dyadic-rank/paper.pdf) at `59abc89b5e28` ends at Section 192 on page 196. Its SHA-256 is `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration and layout checks for the new source remain pending.

## Tranche 75 · Bounded compaction and rank dependence

**PARTIAL · UNVERIFIED.** The clean worktree, PR branch and pull ref agreed at `19d94f377482093163c14f8bba08bbb74ff1fb1b`. The fast-forward was a no-op. The checkout lacked a configured origin, so Git used a command-scoped origin for the project's GitHub URL. The existing tranche 73 repairs and tranche 74 modules are unchanged. No Lean invocation, build, installation or PDF render ran on xanthe.

### Bounded storage for different graph orders

* `842df530b`, `f9fc4e4be` and `93cddf96c` give two fixed bit arrays. For $m$ handles, payload capacity $C$ and $D=\lceil\log_2(C+1)\rceil$, [boot](lean/MathProofs/DyadicRank/CompactBoot.lean) fills $mD+C$ bits. The first array stores lengths, with zero for a vacancy. Prefix sums locate words in the second array. [Bit moves](lean/MathProofs/DyadicRank/CompactShift.lean) take two probes per moved bit, including when intervals overlap. [Splice.read](lean/MathProofs/DyadicRank/CompactSplice.lean) preserves the guarded read of every other handle.
* `d4a38b778` and `81413b608` count length scans, writes and payload reads. A positive word fits exactly when some handle is free and the new total is at most $C$. A release closes the gap and returns the whole width for reuse across orders. [claim](lean/MathProofs/DyadicRank/CompactClaim.lean) checks space before local page setup. A rejection leaves both banks unchanged. Success pays for both the preflight and the insertion's own scans. Under Section 128's hypotheses, [sendCompact_spec](lean/MathProofs/DyadicRank/CompactOutput.lean) recovers all $(2+p)n$ signed entries through any trace omitting release of the held handle. The cost uses the two actual suffix lengths at insertion and retirement.
* `8d424aedf` gives [capacity_iff](lean/MathProofs/DyadicRank/CompactSize.lean). Replay a history on an unbounded width table with the least vacant handle. For all insertions to succeed from the zero fills it is necessary and sufficient that widths be positive, $m$ cover the largest returned index plus one, and $C$ cover the peak total occupied width. Both demands default to zero. The reference history is a specification. The finite pool makes its decisions online.
* `7aba633be` refines prefix sums with [two bounded cursors](lean/MathProofs/DyadicRank/CompactCursor.lean). At $d_z=\lceil\log_2(z+1)\rceil$ the [word preflight](lean/MathProofs/DyadicRank/CompactGuard.lean) for a $D$-bit width agrees with the original decision and probe count. It counts $m(d_{mD}+D)+D+d_m+D+(D+1)$ adder columns separately, retaining the carry of the proposed total. Any natural width at least $2^D$ fails the original test.

### Rank multiplier for blocked queries

* `a29ab24d0` compares the entire [field budgets](lean/MathProofs/DyadicRank/MomentScaleField.lean) at $r\ge1$ and $p\ge3$ with the same formulas at rank one. The common multiplier is $T=\lceil r^{p-\lfloor p/2\rfloor/5}\rceil$ at $w=14/5$. The comparison keeps the host, widths and actual survivor arities. It needs no rank-one factorization. The path rate and comparison fee scale by at most $r^2$. The integer multiplier survives rounding the traversal and summing the exact injection recurrence.
* For $t$ requested primes the [signed totals](lean/MathProofs/DyadicRank/MomentScaleSigned.lean) bound the repeated opening, input and query terms by $tT(O_*+I+Q_1)$. Here $O_*=(n+1)(F_0+L_0+4P)$ uses Section 95's coefficients, $I$ is per-prime input traffic and $Q_1$ the numerical field budget at rank one. Host preparation, screening, reconstruction and tape costs stay separate. For normalized copies the final division still has zero remainder and its own cost.
* `afc3f0565` gives [writeCompact_rank](lean/MathProofs/DyadicRank/MomentScaleProfile.lean) on the earlier representative-pin algorithm. On guard success the corresponding terms are $tT(O_*+s(I+Q_1))$ with $s$ retained pins. On rejection only the front cost and dense copy remain. This algorithm and the packed page algorithm of Section 204 are separate.

**Open scope.** The fixed arrays assume the bit access model. Supplying actual machine memory, accounting for temporary and suspended state, handling stale handles, converting pages and templates, and charging the remaining control, wiring and address arithmetic remain open. The word preflight excludes control of the vacancy scan. Signed storage charges exclude intervening traffic. Host preparation still depends on rank, and the blocked profile algorithm retains one field solve per pin per prime. The full fast bit-time claim from raw lists remains open.

### Tranche 75 handoff

The Lean inputs at `7aba633be5a673f0422f9781068153ac986bb635` have family tree `a8d3ea184b5488c6b9aa175bd509f63898c334a0`, aggregate blob `e2540b14c436558a47b950b562b324c134be397a` and audit blob `2e32ceb22b11101e4c1f13b583f6bf65f59378a1`. The 30 new modules have at most 66 lines each. Static traversal from 460 direct imports reached all 568 family sources. All 868 internal edges respect the [build order](#reproduction-and-evidence). The [audit](lean/DyadicRankAudit.lean) expects 569 modules including the aggregate. Its 2,870 requests cover 2,836 distinct names, including all 76 new theorems once. A source scan of the family, aggregate, audit and preserved research file found zero matches in 571 files for whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or the `@[csimp]` attribute.

The [bounded checks](#tranche-75-checks) and source inspections leave the increment **UNVERIFIED**. Bakkie still needs one fresh build per worktree using `-M49152`, an axiom audit restricted to `propext`, `Classical.choice` and `Quot.sound`, and kernel replay with the missing-module negative control. Confirmation of the seven earlier repairs is pending.

**Paper.** `7ac0727fd` and `7aba633be` add Sections 201–206 to [TeX](preprints/dyadic-rank/paper.tex), SHA-256 `17267222d97d59fbe6df8e9eeeedf1ab669f2cff586961d7aee2672c9cd72342`. Braces, groups, environments and math delimiters balanced throughout and in each new section. The coordinator's [PDF](preprints/dyadic-rank/paper.pdf) at `59abc89b5e28` ends with Section 192 on page 196. Its SHA-256 is `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration and layout checks are pending.

## Tranche 76 · Bounded allocation and factored signed charges

**PARTIAL · UNVERIFIED.** The clean worktree, PR branch and pull ref agreed at `3035d1ec282479ac792db0b7c8cea53cb99a440a`. Git used the repository's GitHub URL as a command-scoped origin because the lane has no configured remote. The fast-forward changed nothing. All earlier family modules are unchanged. No Lean, build, installation or PDF render ran on xanthe.

### One finite memory for variable-width pages

* `b886eb109`, `221a8b358` and `fd82a5b99` put adjacent directory and payload slices in an initially dirty memory of $2^A-1$ bits. At frontier $k$, put $d_x=\lceil\log_2(x+1)\rceil$, $D=d_C$ and $Z=mD+C$. The [reservation](lean/MathProofs/DyadicRank/FlatReserve.lean) computes the excluded end $k+Z$ by scanning the bits of $m$, doubling and conditionally adding $D$, then adding $k$ and $C$. It propagates overflow and uses $R=(2d_m+2)A$ adder columns, even on refusal. Refusal makes no probe. The [bounded wipe](lean/MathProofs/DyadicRank/FlatErase.lean) on success uses exactly $Z$ writes and $AZ$ more columns.
* `81a534157` and `504ecd80b` give direct absolute reads, scans, moves, insertions, releases and [traces](lean/MathProofs/DyadicRank/FlatTrace.lean). All outside bits and the entire logical image, including the stale tail, obey the correspondence. The history continues after failure. [launch_width](lean/MathProofs/DyadicRank/FlatLaunch.lean) characterizes existence of capacities for a successful run. All requested widths must be positive and $A\ge d_{k+Jd_Y+Y}$ for the largest returned index plus one $J$ and peak occupied width $Y$ in Section 203's reference history. Both maxima default to zero.
* `cedbcb85a`, `504ecd80b` and `1d538cf72` add [nested return](lean/MathProofs/DyadicRank/FlatReserveNest.lean), [absolute cursor sums](lean/MathProofs/DyadicRank/FlatReserveWalk.lean) and the [bounded gate](lean/MathProofs/DyadicRank/FlatReserveGate.lean). With $i$ the first vacant index or $m$, $u=\min(i+1,m)$ and $d=d_m$, the vacancy scan uses $(i+1)d+uD+i(A+d)$ columns. The gate adds $m(A+D)+D+d+D+(D+1)$ and makes $(u+m)D$ probes. A mismatched frontier costs $R+2A$ columns and no probes. On a match, the owner spends a further $m(A+D)+D$ columns and $mD$ probes and may return the region exactly when vacant. No return writes memory.
* `9fe063d78` and `637448964` include intervening edits in the [fresh signed call](lean/MathProofs/DyadicRank/FlatService.lean). For $m>0$, $C\ge B(n)$ and a fitting end, the first call gets handle zero. During $h$ commands omitting its release, each edit uses at most $P=3mD+2C$ probes. Add $Z+(h+3)P$ to the Section 204 estimate in place of its pool probes, retaining local setup, signed computation and output. The final pool has handle zero vacant. The statement keeps initialization columns separate. The bounded gate and return are independent refinements.

### Host and rank dependence of the signed schedules

* `a15fcf7dd` takes the factor $n+1$ out of the rank-one [field coefficients](lean/MathProofs/DyadicRank/MomentFastQuery.lean). It retains the actual survivor recurrence, strip selector widths and rounded traversal prices. For $p\ge3$ and $r\ge1$, put $T=\lceil r^{p-\lfloor p/2\rfloor/5}\rceil$.
* `d3d370723` and `cedbcb85a` bound the [host charge](lean/MathProofs/DyadicRank/MomentFastHost.lean) by $erE+(n+1)TH$, where $e$ counts raw entries with duplicates. $E$ pays for routing and rank-one overlap probes. $H$ includes selection, the count archive, the framed exclusion product and workspace preparation. The two rank-48 recursion factors at dimensions $r$ and $2r$ fit $7T$ and $49T$.
* `c671cdb00` and `9fe063d78` specialize to [framed screening](lean/MathProofs/DyadicRank/MomentFastScreen.lean) and bound its cost using the order and requested prime count. [runPaths_fast, runInject_fast and runCopies_fast](lean/MathProofs/DyadicRank/MomentFastSigned.lean) give the total $erE+(n+1)T(H+t(O+I+Q)+S)+F$ with the explicit coefficients in Sections 211–214. Here $t$ bounds requests, $O,I,Q$ are the opening, input and field coefficients, $S$ is the screen coefficient and $F$ pays for signed reconstruction and the prime tape. Copies retain the additional exact division charge. The [representative-pin profile](lean/MathProofs/DyadicRank/MomentFastProfile.lean) shares the opening and keeps one input and field charge per retained pin per prime.

**Open scope.** The allocator assumes a supplied finite bit memory and valid ownership of the frontier. Input conversion, bit-loop control, temporary space, page and template conversion, suspended metadata, protection against stale handles and complete addressing costs remain open. The blocked schedule is separate from the packed-page program. The numerical inequalities retain width-dependent coefficients and the original sharing and wiring assumptions. A full fast bit-time result still needs uniform coefficient bounds, physical implementations of the outstanding operations and an efficient joint profile calculation.

### Tranche 76 handoff

The Lean inputs at `6374489646af95f637b586fbbfd80f13b933064c` have family tree `d5bcef30e07a220365ba3e544b60e59fbd20f259`, aggregate blob `b3566b2eae660140a1584d125e1faf0ee622142f` and audit blob `3cdb3dd2b97f887491738116cfa1a19e07e30377`. The [proof map](lean/docs/dyadic-rank.md) lists all 47 new files, each at most 60 lines. Static traversal from 507 direct imports reaches all 615 family sources. All 939 internal edges respect the [build order](#reproduction-and-evidence). The [audit](lean/DyadicRankAudit.lean) expects 616 modules including the aggregate. Its 2,982 print requests cover 2,948 distinct names including all 112 new public theorems once. The family, aggregate, audit and preserved research source gave zero matches across 618 files for whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or the `@[csimp]` attribute.

**UNVERIFIED.** The [bounded checks](#tranche-76-checks) and static inspection are the only new evidence. Bakkie needs one fresh build per worktree with `-M49152`, the axiom audit restricted to `propext`, `Classical.choice` and `Quot.sound`, kernel replay and the missing-module negative control. The earlier tranche 73 repairs remain pending confirmation.

**Paper.** `795056d7e` and `94e28d2c7` add Sections 207–214 to [TeX](preprints/dyadic-rank/paper.tex), SHA-256 `4d26fdd4b225bb22d5d3433e1d2624e7bc7bcab35f421dd957d36f8d7c4f1e01`. Groups, braces, environments and math delimiters balance throughout and within each new section. The coordinator’s [PDF](preprints/dyadic-rank/paper.pdf) from `59abc89b5e28` remains at Section 192 on page 196, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration and layout checks are pending.

## Tranche 77 · Physical provisioning and degree-filtered profiles

**PARTIAL · UNVERIFIED.** The base is `9e85ce7204e0`. Sections 215–220 concern storage for the suspended signed page. Sections 221–227 concern the separate blocked moment algorithm. No cost comparison here substitutes one solver for the other.

| Sections | Main changes and source checkpoints |
|---|---|
| 215–216 | `d06cfb428`, `0672579d0`, `e494d8145`, `0979a7591` and `670f43dc1` grow a bank from the empty array. [Growth](lean/MathProofs/DyadicRank/FlatSupplyReach.lean) fills each new block with a bounded cursor, copies all old bits and tests the representable end. [Reuse](lean/MathProofs/DyadicRank/FlatSupplyLease.lean) erases only the old part of a newly leased interval. |
| 217–218 | `894003ace`, `e494d8145` and `a5431a51e` [recode the directory](lean/MathProofs/DyadicRank/FlatRelocate.lean) and stream just the live payload to a separate destination. The [signed call](lean/MathProofs/DyadicRank/FlatSupplyService.lean) survives a switch of bank and address width. |
| 219–220 | `7a6f0b9f1`, `c78359493` and `76a93c222` choose capacities from the two current scans. [History](lean/MathProofs/DyadicRank/FlatOnlineHistory.lean) matches the reference maxima after each prefix. [Online recovery](lean/MathProofs/DyadicRank/FlatOnlineService.lean) preserves the initial page through all intervening edits omitting release of handle zero. |
| 221–223 | `18461dbe9`, `2b4607724`, `f0c2c69ff` and `a763dfa04` filter representative pins by the [distinct degree survey](lean/MathProofs/DyadicRank/MomentPinSurvey.lean), restore the dense signed result and isolate the [saving in the budget](lean/MathProofs/DyadicRank/MomentPinSaving.lean). |
| 224–227 | `18461dbe9`, `5503b9318`, `c097318b0`, `81fdb6cc8`, `8daf41b22` and `f565071d8` bound the [signed totals](lean/MathProofs/DyadicRank/MomentWidthSigned.lean), normalized copies and [filtered output](lean/MathProofs/DyadicRank/MomentWidthOutput.lean) using digit lengths, pattern data and the address parameters. |

**Bank accounting.** Write $d_x=\lceil\log_2(x+1)\rceil$. At largest requested end $y$ the retained capacity is $K=2^j-1$ for $j=d_y$. Cumulative copies and fills are $K-j$ and $2K-j$. The growth charge satisfies $G+2j=(9A+11)K+Aj$ including initialization and successful comparisons. Charge one final comparison separately per successful reservation. The [planned run](lean/MathProofs/DyadicRank/FlatSupplyPlan.lean) attains width $d_{k+Z}$ with frontier $k$, reference maxima $J,Y$ and $Z=Jd_Y+Y$.

A move from $(m,c)$ with $L$ live bits to $(s,d)$ at destination width $B$ succeeds exactly when $s\ge m$, $d\ge L$ and $sd_d+d<2^B$. The online path needs no prescribed capacities. For positive insertions and arbitrary drops it uses at most $5Z$ bits of overlapping banks at base zero. With $A=d_Z$, each command is allowed $(20A+27)Z+(2d_J+2)A+A+1+3Jd_Y+2Y$. This includes provisioning and counts each editor or relocation probe as one unit. A new record can force a move on every insertion. Raw block requests and retirement are primitives. The peak excludes temporary registers and suspended metadata.

**Rank and profiles.** For $p\ge3$ and $r\ge1$ keep the separated factors $er$ and $(n+1)\lceil r^{p-\lfloor p/2\rfloor/5}\rceil$ from Section 214. The new allowances for the remaining coefficients use binary lengths even for the determinant search, the framed screen and recovery. The address widths $A,\alpha$ remain parameters. Polynomial growth at fixed pattern follows by inspecting the displayed formulas and unrolling a fixed recurrence. There is no formal asymptotic theorem here.

For $e$ raw arcs the filtered solver retains at most $2\min(n,\lfloor e/p\rfloor)+p\min(n,e)$ pins. A second bound uses distinct arcs, nonzero coordinates and representative middle rows. On acceptance, removing a pin saves its marginal price in the joint bound. The extra survey and site checks can cost more than this saving. Dense instances still allow linearly many surviving pins at fixed arity, each with a field solve per prime.

### Tranche 77 handoff

The Lean sources at `67750ae0cf17227320db34862b2d97c14253d38f` have family tree `9bcbc24190c4ea258e2cf764c1a89f72e62f924c`, aggregate blob `cbfe349ca90e22de111ade2c957d20710b6a6ca3` and audit blob `76d25f16d482cc843a098581ed7d3f2c190a4541`. `70c94a725` registered all the additions and qualified the route panel. `a7caa4f54` and `67750ae0c` simplified the final comparison and initial maxima and qualified the slot comparison charge. The [proof map](lean/docs/dyadic-rank.md) covers 81 new modules of at most 70 lines each.

Static traversal from 588 direct imports reaches all 696 family sources. All 1,055 internal imports respect the [build order](#reproduction-and-evidence). The [audit](lean/DyadicRankAudit.lean) expects 697 modules including the aggregate. Its 3,197 print commands name 3,163 distinct declarations and include each of the 215 new theorem statements exactly once. The family, aggregate, audit and preserved research source gave zero matches across 699 files for whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or the `@[csimp]` attribute.

**UNVERIFIED.** Only source inspection and the [bounded Python checks](#tranche-77-checks) ran on xanthe. Bakkie needs one fresh build per worktree with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`, the full axiom audit limited to `propext`, `Classical.choice` and `Quot.sound`, the missing-module negative control and kernel replay with exact module coverage. This includes confirmation of the [tranche 73 repairs](#repairs-before-new-modules). Tranche 36 remains the last coordinator-confirmed build.

**Paper.** `a7caa4f54` and `8c855781d` bring [TeX](preprints/dyadic-rank/paper.tex) to Section 227, SHA-256 `23f90b7b61bc66a52d13b8037878e78013f7e03967f518d58c8cb8f07f79cf07`. The groups, braces, environments and math delimiters balance within each new section. The coordinator’s 196-page [PDF](preprints/dyadic-rank/paper.pdf) at `59abc89b5e28` ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration and visual checks remain pending.

## Tranche 78 · In-place growth and signed profiles under symmetries

**PARTIAL · UNVERIFIED.** The PR fetch and fast-forward confirmed `6fc907d689fa805e8d3973d61e26f426bfa43485`. Sections 228–230 extend the storage path for suspended graph pages. Sections 231–234 extend the separate blocked moment algorithm. The [proof map](lean/docs/dyadic-rank.md) lists all 42 new modules.

| Sections | Source checkpoints | Result in the written source |
|---|---|---|
| 228 | `443fce6f3`, `5e35c706d` | [Move the payload and widen the directory](lean/MathProofs/DyadicRank/FlatInPlaceMove.lean) in descending order. For $L$ live bits and directory sizes $U,U'$, the passes take $2L+U+U'$ probes and preserve all guarded reads. |
| 229 | `ee55826c3`, `b6219b02c` | [History](lean/MathProofs/DyadicRank/FlatInPlaceHistory.lean) attains the reference maxima, extends by the exact shortfall and preserves the old tail. |
| 230 | `d814978c4`, `cbf9f9213`, `65f802c68` | [Fixed capacity](lean/MathProofs/DyadicRank/FlatInPlaceCapacity.lean), [carry and transfer costs](lean/MathProofs/DyadicRank/FlatInPlaceTraffic.lean) through the first refusal, and [signed output](lean/MathProofs/DyadicRank/FlatInPlaceService.lean) after intervening edits that leave handle zero live. |
| 231–232 | `15f99fc66`, `6314dfb84` | Check the supplied permutation on the routed panel and signed weights. Use [doubled jumps](lean/MathProofs/DyadicRank/MomentOrbitTable.lean) for orbit minima and the [reduced cap](lean/MathProofs/DyadicRank/MomentOrbitBound.lean) in the dense rank estimate. |
| 233–234 | `a3c4b6551`, `f4df6e349` | [One pin](lean/MathProofs/DyadicRank/MomentOrbitSingleBound.lean) under equal sites, with a [separate check](lean/MathProofs/DyadicRank/MomentOrbitVerifyOutput.lean) that accepts exactly a preserving single cycle on a nonempty host. |

**Storage.** For positive puts and arbitrary releases write $d_x=\lceil\log_2(x+1)\rceil$, $J,Y$ for the reference handle and live-bit maxima, $F=Jd_Y+Y$ and $P=3Jd_Y+2Y$. From $B$ arbitrary bits, $h$ edits use at most $h(4F+P)$ probes and exactly $\max(0,F-B)$ single-bit pushes. The signed schedule adds $2P$ probes for final read and release. On a fixed port the whole history fits exactly when $F\le B$. For $B=2^A-1$ the bound through refusal is $7Bh(A+2)+h(2d_h+2)A$ for transfers and reservation columns. A refusal preserves the state reached before that command. The source models sequential accesses to one bank. Storage underlying a push or a supplied array, temporary registers, computation of widths and addresses, page conversion and remaining control costs stay open.

**Profiles.** On degree acceptance, intersect the two previous caps with $(2+b)k$ for $b$ representative middle roles and $k$ fixed sites of the representative table. A failed permutation test falls back to identity for the general solver. The separate one-pin solver returns no array on refusal. Its successful charge is bounded by `gateLimit + (pinFixed + pinMarginal + dense)`. A preserving cycle makes each row constant, and equal row sums then identify every coordinate over the integers. The solver still assumes a supplied permutation and inverse, shared tables, the rank promise and the two address parameters. It does not find automorphisms. With many orbits the general solver can still require linearly many field solves per prime.

### Tranche 78 handoff

The Lean inputs at `dd9215125cb6c4ecaf1b06545ff3f8591a9a5c58` have family tree `760d29cd47239367a6c6381f5a6858e7dd0c49d4`, aggregate blob `0f6de7e702f7123a97baded28b9599d4e40af566` and audit blob `3f9e10efbfda5ddcecaf21c86200dc3fa5b77959`. `4b22f5e96` added the imports, audit commands and [reproduction order](#reproduction-and-evidence). `8566edbb3` made the overflow branches explicit. `dd9215125` brought `Sieve.small` into scope and aligned the second jump interval with the induction hypothesis. `77ed2cff9` updated the module map and paper instructions.

Static inspection reaches 738 family modules from 630 direct imports. All 1,104 internal imports precede their dependents in the reproduction order. The audit expects 739 modules including the aggregate, with 3,279 print commands naming 3,245 distinct declarations. Every one of the 82 new theorem statements has a print command. The family, aggregate, audit and preserved research proof gave no matches in 741 files for whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or the `@[csimp]` attribute.

**UNVERIFIED.** Xanthe ran only source inspection and [bounded checks](#tranche-78-checks). Bakkie still needs one fresh build per worktree with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`, including the [tranche 73 repairs](#repairs-before-new-modules), and a full audit limited to `propext`, `Classical.choice` and `Quot.sound`. The missing-module negative control and exact replay coverage remain pending. Tranche 36 at `4cd2936def4a` is the last coordinator-confirmed build.

**Paper.** The [TeX source](preprints/dyadic-rank/paper.tex) at `8566edbb3` reaches Section 234, SHA-256 `cf257ebab835f01e4f754490d92feca9729a241ca52c5a50c80fbf59cd59e125`. Groups, braces, math delimiters and environments balance in Sections 228–234. The unchanged 196-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration and visual review are pending with the coordinator.

## Tranche 79 · Backing the compact pool and pricing all signed roles

**PARTIAL · UNVERIFIED.** The initial fetch and fast-forward reached `b76fd2f7dae6b6beb3ac36f6a24266ead7952587`. Sections 235–238 implement the in-place editor on a blank sequential tape. Sections 239–242 analyze the separate template sweep of Sections 141–144. The [proof map](lean/docs/dyadic-rank.md) lists the 35 new modules.

| Sections | Source checkpoints | Result in the written source |
|---|---|---|
| 235–236 | `23a2b6bf4`, `843fa8131`, `fb5b6ead0`, `64a3150c7` | [Start blank](lean/MathProofs/DyadicRank/FlatSpoolGrow.lean), initialize each new cell once and [simulate the editor](lean/MathProofs/DyadicRank/FlatSpoolRun.lean) through overlapping moves and changes of field width. Recover the entire written prefix, including stale bits. |
| 237 | `2ef2ec477` | [Check capacity](lean/MathProofs/DyadicRank/FlatSpoolWidth.lean) before growing. Bound the work through the first refusal and preserve the preceding state. |
| 238 | `d86887634` | [Keep a signed graph page](lean/MathProofs/DyadicRank/FlatSpoolService.lean) at handle zero during intervening edits. Charge readback and release on the extending tape. |
| 239–240 | `c9fed02e4`, `4584f9d75` | [Split the template allowance](lean/MathProofs/DyadicRank/MomentTailAffine.lean) into a constant and a walk term. Bound the coefficients using binary lengths, including screening, joint reconstruction and dense delivery. |
| 241–242 | `a1bd19cf1`, `a1e71c451` | [Price all signed entries](lean/MathProofs/DyadicRank/MomentTailOutput.lean) with one sweep per prime and [characterize the orders](lean/MathProofs/DyadicRank/MomentTailUniversal.lean) where every loopless input passes the walk test. |

**Tape model.** Use $d_x,J,Y,F,P,h$ from tranche 78, with positive puts and arbitrary releases. The head starts and returns at the origin for each probe. Put $Q(b)=3b+2$. The written length is exactly $F$ and the bound for symbol tests, writes and moves is $L=Q(F)h(4F+P)+3hF+F$. Signed readback and release add at most $2P Q(F)$ when handle zero is protected. With $B=2^A-1$ usable cells and a turnaround cell the finite editor completes exactly when $d_F\le A$. Counting up to $C=(2d_h+2)A$ reservation columns per command gives $L+hC$ on success and $h(7B Q(B)+4B+C)$ through termination, including a failed put. The tape backs only the compact pool. Counter and address arithmetic, control storage, page conversion, the temporary page and solver storage remain separate.

**Joint charge.** For a loopless directed host of order $n$ with raw list length $e$, let $W$ sum products of distinct incoming and outgoing degrees. For $p\ge3$, $r\ge1$ and signed weights of magnitude at most $M\ge1$, put $T=\lceil r^{p-\lfloor p/2\rfloor/5}\rceil$ and $Z=(W-2er-nT)_+$. The allowance is
$$
 er(\mathcal A+2\mathcal J)+nT(\mathcal V+\mathcal J)+\mathcal C+Z\mathcal J
$$
with coefficients given in Section 240. The sweep does not use $r$. The last term vanishes whenever the smaller degree at each vertex is at most $r$, and more generally when $W\le2er+nT$. For $D=\max(0,n-1)$ the largest possible $Z$ is $n(D^2-2Dr-T)_+$, attained on the complete loopless digraph. This gives a sharp test for this allowance only. Removing the excess for unrestricted hosts and establishing the complete implementation cost remain open.

### Tranche 79 handoff

The Lean inputs at `abe806d90f57d491ba5ba429d0fa95fb98e4172d` have family tree `7817ef0a4f7cbd7c3aaafdcbab843b0836e43685`, aggregate blob `b4247425b8b861a1c3886e3a9e55f5b7088573fb` and audit blob `9f1638054ad00a13baa35403adb0097b31a5943e`. `0d59b2b84` added the imports, reports and [reproduction order](#reproduction-and-evidence). `fb2cdce59` updated the proof map and paper instructions. `abe806d90` made rewrites and parameters explicit on inspection.

Static traversal from 665 direct imports reaches all 773 family modules. All 1,159 internal imports precede their dependents in the reproduction order. The audit expects 774 modules including the aggregate and has 3,362 print commands naming 3,328 distinct declarations. Each of the 83 new theorem statements occurs once in the report list. Across 776 files covering the family, aggregate, audit and preserved research proof, the scan found no whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` attribute.

**UNVERIFIED.** Only source inspection and [bounded checks](#tranche-79-checks) ran on xanthe. The coordinator on bakkie still needs a fresh build including the [tranche 73 repairs](#repairs-before-new-modules), one build per worktree with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`. Check the full audit for only `propext`, `Classical.choice` and `Quot.sound`, the missing-module negative control and exact kernel replay coverage. Tranche 36 at `4cd2936def4a` remains the last coordinator-confirmed build.

**Paper.** `89c1e8a50` and `5639fbdc0` extended the [TeX source](preprints/dyadic-rank/paper.tex) through Section 242, SHA-256 `690613180c73b3c3f80020c5d95a186da2decc48671f074730a19a7ff9bba89c`. Groups, braces, math delimiters and environments balance in Sections 235–242. The unchanged 196-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Coordinator regeneration and visual review are pending.

## Tranche 80 · Finite capacity and equal neighborhoods

**PARTIAL · UNVERIFIED.** The brief named `7a03cf1ff4fc`. The initial fetch and fast-forward found the worktree and PR branch already at `242829c45414691bd6765af63c0484445e200979`, with 48 modules and 137 theorem statements beyond tranche 79. The resumed work added 19 modules and 54 statements, inspected the earlier sources and completed the paper and handoff for the full increment. See the [map of all 67 modules](lean/docs/dyadic-rank.md).

| Sections | Source checkpoints | Written result |
|---|---|---|
| 243–244 | `fa76a4bad`, `62fd82026`, `c0a2e6fb4`, `3fc61a595`, `166a6f4b4` | [Stop at the first refusal](lean/MathProofs/DyadicRank/FlatCappedPrefix.lean), recover the first word even then, and [return the signed page](lean/MathProofs/DyadicRank/FlatCappedService.lean) while preserving every other guarded read. |
| 245–246 | `57e1740ff`, `96cc78a55`, `8b6848e62` | Use an [arbitrary tape capacity](lean/MathProofs/DyadicRank/FlatBiasGuard.lean). Give the [exact price of widening the port](lean/MathProofs/DyadicRank/FlatBiasWidth.lean) and [signed checkout](lean/MathProofs/DyadicRank/FlatBiasService.lean) at the minimum width. |
| 247 | `286e8cd5a`, `c925e6e03`, `9d13491f7`, `4d6c8a212`, `652feb3b2` | [Filter both arc directions](lean/MathProofs/DyadicRank/MomentPruneOutput.lean) by degree and signed support. Preserve every summand, charge the scan and attain the worst walk count at fixed masks. |
| 248–250 | `b16459ef3`, `00c8c0ec7`, `716b685bf`, `4ea404cf9`, `e4fba8d5f`, `170d53a10`, `00d1066d2` | [Inject all roles](lean/MathProofs/DyadicRank/MomentTwinValue.lean) in each rectangle, reuse the reverse stack and [discover the labels](lean/MathProofs/DyadicRank/MomentTwinMinimum.lean) using two transposes and binary tries. |
| 251–254 | `d5e52487f`, `08e3d8e8d`, `3f37aceb7`, `e4e18e968`, `5e6c2e0f1`, `4f60b5d60`, `6e8ece6f7` | Compare both constant diagonals, [minimize over every diagonal on symmetric supports](lean/MathProofs/DyadicRank/MomentTwinOptimal.lean) and [separate incidence and vertex prices](lean/MathProofs/DyadicRank/MomentTwinBits.lean). The inspection fixes include the Boolean comparison and negative mask case. |

**Finite tape.** Let $d_x=\lceil\log_2(x+1)\rceil$ and let $B$ count usable cells, with a turnaround at $B$. The carry test receives bias $2^A-1-B$ for any $A\ge d_B$. The tape starts at zero. A first word of width $w>0$ survives a positive-width history with no release of handle zero exactly when $d_w+w\le B$. Completion requires the full footprint to fit. For admitted prefix $X$ of length $h$, peaks $J,C$ and live length $l$, put $F=Jd_C+C$, $Q=3F+2$, $P=3Jd_C+2C$ and $G(j)=(2d_j+2)A$. The bound through checkout after admission is
$$
 Qh(4F+P)+3hF+F+hG(h)+
 \mathbf 1_{\text{refusal}}(2Jd_C Q+G(J+1))+Q(Jd_C+3d_C+2C-w).
$$
The exact checkout contact count is $Jd_C+3d_C+2l-w$. For each extra port bit pay $2d_j+2$ columns per attempted put with proposed slot count $j$, including the failed proposal. The budget assumes the capacity and bias, excludes other controller arithmetic and storage, and backs only the compact pool. The temporary page, its conversion and the rest of the solver still have separate costs.

**Profiles.** With raw length $e$ and $W'$ distinct filtered walks, let $V(D)=(n+1)l_D r_D$ use the numbers of distinct rows and columns on diagonal $D$. The directed policy uses $v=\min(W',V(0),V(1))$. On symmetric supports the closed-label scan gives $v=\min(W',\min_D V(D))$. For $p\ge3$, $r\ge1$, $M\ge1$ and signed weights of magnitude at most $M$, put $T=\lceil r^{p-\lfloor p/2\rfloor/5}\rceil$ and $Z=(v-2er-nT)_+$. The budget from Section 252 is
$$
 er(A+2s)+nT(D+s)+C+Zs .
$$
The coefficients use the lengths of $n,M$ and the arity. Any permitted diagonal with label product at most $T$ suffices for $Z=0$. In the sparse case $2er<T$, the walk option covers the extra unit per rectangle. No equality of role weights within classes is required.

**Limit.** At order $2^k$, $k\ge3$, join distinct consecutive pairs completely and leave each pair independent. Sibling rectangles are all ones or zero in this order. For all-one weights, $p=3$ and one listing per arc, both volumes grow cubically despite sibling rank one. Section 254 gives the rank argument on paper. The test alone cannot yield the unrestricted bound. The two new profile routes assume logical trie operations, shared tables and masks. Generating and storing the jobs and formulas, realizing sharing, physical addressing, remaining control and full bit time are still open.

### Tranche 80 handoff

Lean inputs at `6e8ece6f7c21638b0a8604c5bb34d74767ade77f` have family tree `2ee0299c6c1704780da5e0186e1d7a510f0f05d6`, aggregate blob `afbc748763ba7a7a99d68089c79ab4ee948bbf52` and audit blob `154b1960d481a41ab18b472c48ae851d7878bc15`. Checkpoints `242829c45` and `ac1698038` registered the imports, reports and [reproduction order](#reproduction-and-evidence). The [proof map and paper instructions](preprints/dyadic-rank/README.md) were updated in `c50a368a7`.

Static traversal from 732 direct imports reaches all 840 family modules. All 1,253 internal imports precede their dependents in the reproduction order. The audit expects 841 modules including the aggregate. Its 3,553 print commands name 3,519 distinct declarations. All 191 theorem statements added since `7a03cf1ff4fc` have exactly one print command. The scan across 843 Lean files covering the family, aggregate, audit and preserved research proof found no whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` attribute.

**UNVERIFIED.** Xanthe ran source checks and [bounded comparisons](#tranche-80-checks) only. The coordinator on bakkie still needs one fresh build per worktree with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`, including the [tranche 73 repairs](#repairs-before-new-modules). Check every report and the declaration audit for only `propext`, `Classical.choice` and `Quot.sound`, then the missing-module negative control and exact kernel replay coverage. Tranche 36 at `4cd2936def4a` remains the last coordinator-confirmed build.

**Paper.** `4ef5abf5b`, `9b2b0cd84` and `7a310f5c7` extend the [TeX source](preprints/dyadic-rank/paper.tex) through Section 254, SHA-256 `ecc199d9190e3914f8e53c9526445089a836c8e686ee7d8fba52f2fc8be8bf49`. Groups, braces, math delimiters and environments balance in Sections 243–254. The unchanged 196-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration and visual review remain with the coordinator.

## Tranche 81 · Measuring the pool and splitting the roles

**PARTIAL · UNVERIFIED.** Resumed from the clean, fetched PR head `d16b618de8714bcdc6ceb5db134224297f92b40a` after resetting the worktree to that revision. No Lean invocation, build, install or PDF render ran on xanthe. The [proof map](lean/docs/dyadic-rank.md) lists the source modules by section.

**Physical provisioning, Sections 255–257.** The pool starts with a blank tape of $B$ usable cells and a separate blank counter of $a$ cells, both marked at the end. Let $d_x=\lceil\log_2(x+1)\rceil$ and $k=2^a-1$. Checkpoints `8eea82fac`, `895ccca14`, `6c9e6b34c`, `789b93833` and `1f4554a92` add the counter, both traversal orders and signed delivery.

- [`port_eq`](lean/MathProofs/DyadicRank/FlatGaugeScan.lean) gives the guard bias $2^{d_B}-1-B$ without a separate subtraction. On success the setup cost plus four times the number of set bits of $B$ is $9B+1$.
- [`scout_eq`](lean/MathProofs/DyadicRank/FlatGaugeEarly.lean) saves $3\max(0,B-k)$ moves and inspections by counting on the way out. When $B>k$, the head returns after $k$ cells at total setup cost $9k+2-a$. The failed increment preserves the all-zero digits.
- [`runPrefix_iff` and `runPrefix_checkout`](lean/MathProofs/DyadicRank/FlatGaugeWindow.lean) allow the editor to run at $U=\min(B,k)$ even on overflow. Positive widths finish iff the full footprint fits $U$. A protected first page of width $w>0$ needs only $d_w+w\le U$ if handle zero stays live. [`prefix_profile`](lean/MathProofs/DyadicRank/FlatGaugeDelivery.lean) includes readback, release and the signed result after admission, even after a later refusal. This path still assumes access to the counter digits and the page solver's other storage.

**One formula, Sections 258–261.** Checkpoints `895ccca14`, `6c9e6b34c`, `789b93833`, `d4bf8277c`, `4248cfecc` and `ee013ca4a` develop the cut and placement bounds. At each split, each directed sibling rectangle has rational rank at most $r$. [`count_le`](lean/MathProofs/DyadicRank/MomentTag.lean) uses selected columns of the transpose plan to bound the number of row signatures by $2^r$. The [selection tariff](lean/MathProofs/DyadicRank/MomentTagTree.lean) assumes transposed supports. The actual compiler needs neither this selection nor a rank test.

The [placement identity](lean/MathProofs/DyadicRank/MomentShoreFibers.lean) splits the active roles at a node. Each role reports its outgoing signature toward the other child and checks required incoming arcs against the other reports. Gluing is bijective, so the identity holds for all commutative rings and arbitrary individual input weights. When one child gets all the roles there is just one blank report. Both children of every other split get fewer roles. With $k=2+p$, depth $H$, $F=(2\cdot2^r+1)^k$ and $K=11+2^k(4F+2)$ this gives the [instruction bound](lean/MathProofs/DyadicRank/MomentShoreSize.lean) $L\le2^H(K(H+1))^k$ including repeated subtrees.

Checkpoints `6c9e6b34c` and `789b93833` also provide a [single-program writer](lean/MathProofs/DyadicRank/MomentSingleBits.lean). It uses a forward and reverse pass per prime, reconstructs the signed answers and copies the dense array. At fixed digit bounds its charge is $LG+nV+C$. The [parallel-path specialization](lean/MathProofs/DyadicRank/MomentShoreProgram.lean) uses the actual length for allocation and handles the empty host.

**Shared cuts, Sections 262–264.** Checkpoints `9f13f1cbf`, `b98ea8caf` and `a24de0b2c` add the directory and its cost. For each level $j$, scatter the first $j+1$ side bits to a vertex table in at most $4n(j+1)^2$ logical transfers. Keep a raw entry precisely when the codes agree up to their final bit and differ there. On loopless inputs [`total_kept_eq`](lean/MathProofs/DyadicRank/MomentLevelAddressCount.lean) counts every occurrence once across levels, with repeats. Two transposes, dictionaries and a membership panel serve the whole level. [`compile_eq`](lean/MathProofs/DyadicRank/MomentLevelBuild.lean) identifies the formula obtained from the restored signatures with the original one.

For raw length $e$, $h=d_n$, $q\ge2^r$ put $g=2((11+2^k(4(2q+1)^k+2))(h+1))^k$. Then $L\le(n+1)g$ and $d_L\le h+1+d_g$. [`write_bound`](lean/MathProofs/DyadicRank/MomentLevelOutput.lean) gives the signed table, its size $kn$ and the cost of the directory plus the program on a supplied order, with signed weights bounded by $M\ge1$ and an initial bank. Its charge splits into a term per raw occurrence, a term per vertex and a constant at fixed digit bounds. For $2^r\le(h+1)^c$ and fixed $p,c$, `write_small` substitutes $q=(h+1)^c$. The resulting coefficients are polynomially bounded in $h,d_M$. This covers the rank-one family in Section 254 without any neighborhood class or walk-volume hypothesis.

**Limits.** The general bound still grows exponentially in $r$. The price assumes shared logical storage. It leaves report enumeration, mask materialization, formula construction and sizing, physical allocation, wiring and parts of the controller open. The measured pool serves a separate page algorithm. There is no unrestricted fast profile theorem or complete bit-time bound here.

### Tranche 81 handoff

Lean inputs at `052e60c0fda53b144c6fb6c73555ff7303b0fc03` have family tree `7938e4462100dd80634a3744e2c967ab889e159d`, aggregate blob `34ab87cdc08c67a91c6b100192da06b041915b87` and audit blob `98b52e52386a3829fa60f2aaca62bec45886dfdd`. This checkpoint updates the aggregate, reports and [reproduction order](#reproduction-and-evidence). `549355e9f` expands the combined charge checks. `64f0a89cc` updates the proof map and paper instructions.

Static traversal from 780 direct imports reaches all 888 family modules. Each of the 1,322 internal imports precedes its dependent in the reproduction order. The audit expects 889 modules including the aggregate. Its 3,716 print commands name 3,682 distinct declarations. Each of the 163 additional theorem statements in 48 modules has a single print command. A whole-word scan of 891 Lean files covering the family, aggregate, audit and preserved research proof found no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` attribute.

**UNVERIFIED.** The coordinator on bakkie still needs one fresh build per worktree with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true` including the [tranche 73 repairs](#repairs-before-new-modules). Check every `#print axioms` report and the full declaration audit for only `propext`, `Classical.choice` and `Quot.sound`. Run the missing-module negative control and check exact kernel replay coverage. Tranche 36 at `4cd2936def4a` remains the last coordinator-confirmed build.

**Paper.** `997576539`, `a24de0b2c` and `76dbcc3e2` extend the [TeX source](preprints/dyadic-rank/paper.tex) through Section 264, SHA-256 `cd406617bcac77e06cda5147618ca9afdadf6fb95dacbffca5c85ba1175ab035`. Groups, braces, math delimiters and environments balance in Sections 255–264. The unchanged 196-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration and visual review remain with the coordinator.

## Tranche 82 · A shared tape and active row IDs

**PARTIAL · UNVERIFIED.** Fetched the PR branch, reset the authorized worktree to `ec7c67e8d7d0568869acbb74e97124e63d28db71` and confirmed clean status before writing. No Lean, builds, installs or paper renders ran on xanthe. The [proof map](lean/docs/dyadic-rank.md) links all 49 additional modules to Sections 265–274.

**Provisioning, Sections 265–266.** Checkpoints `d6062b84e`, `3771d3e31` and `560b8a913` use two heads on one blank tape with $B$ usable cells and an end marker. Put $d_x=\lceil\log_2(x+1)\rceil$. Delay carried writes until a digit increment can be completed. Advance the frontier one extra cell only on digit growth. [The survey](lean/MathProofs/DyadicRank/FlatSurveyCapacity.lean) returns the largest payload $U$ with $U+d_U\le B$. Even an independent choice of binary port width cannot enlarge this payload in the same layout. [Setup](lean/MathProofs/DyadicRank/FlatSurveyPrice.lean) including the final scan costs at most $9B+2$ symbol operations and moves.

For positive widths the [editor](lean/MathProofs/DyadicRank/FlatSurveyRun.lean) completes a history of footprint $F$ iff $F+d_F\le B$. If the first word of width $w>0$ remains live, put $P=w+d_w$. Readback succeeds iff $P+d_P\le B$, including after later refusal. [Signed page delivery](lean/MathProofs/DyadicRank/FlatSurveyService.lean) includes recovery and release after admission. This solver still assumes storage outside the pool and access to the guard digits.

**Profile length, Sections 267–269.** Checkpoints `2d00de0f1`, `3771d3e31`, `94c621580`, `560b8a913` and `6733bd880` count distinct outgoing rows separately on every directed sibling rectangle. With width bound $q$, $k=2+p$ and $h=d_n$, [the new estimate](lean/MathProofs/DyadicRank/MomentTraceProgram.lean) gives
$$
L\le(n+1)g,\qquad
g=2\big((1+6\cdot2^k)(h+1)\big)^k(2q+1)^{k(k+1)/2-1}.
$$
At arity $a$ only $a$ reports vary and a proper split reduces the arity on both sides. One role never splits properly. The exponent on $2q+1$ was $k^2$ in Section 263.

Rank alone gives $q=2^r$. [Restriction to distinguishing columns](lean/MathProofs/DyadicRank/MomentTraceVC.lean) preserves the row count and cannot create a shattered set. VC dimension at most $v$ on every directed rectangle gives $q=Q(r,v)=\sum_{i=0}^v\binom ri\le(r+1)^v$. The [cover versions](lean/MathProofs/DyadicRank/MomentTraceWriters.lean) allow $m_0 Q(r,v)$ for at most $m_0$ possibly overlapping families of dimension at most $v$. Nested supports allow $r+1$ rows. Rows with at most $v$ ones or at most $v$ zeros allow $2Q(r,v)$. These assumptions apply in both directions throughout the tree.

**Sizing and registers, Section 270.** Checkpoints `d0c89468a`, `d6062b84e`, `94c621580`, `560b8a913`, `8b9fe1e41` and `92da5f9dd` add [metered constructors](lean/MathProofs/DyadicRank/MomentEmitDraft.lean), including carry-in one and carry-out retention at a binary node. Allow $Ld_L$ sizing columns and at most $L$ syntax records. The [capped writer](lean/MathProofs/DyadicRank/MomentEmitRun.lean) reserves $L+1$ frames and uses last scratch index $\min(L,3H+2)$ in both register files. For $n\ge2$ the [highest index](lean/MathProofs/DyadicRank/MomentEmitTight.lean) is exactly $3H+2$ in this evaluation order, even if the polynomial vanishes. It is zero for $n\le1$. The [reordered formula](lean/MathProofs/DyadicRank/MomentEmitKey.lean) has the same peak.

**Generating reports and testing the leaves, Sections 271–274.** Checkpoints `d0c89468a`, `2d00de0f1`, `3e0c3712e`, `e6c833847`, `7ac6d3e3b`, `8b9fe1e41` and `27bb5c11f` replace support sets in the recursive calls by representative IDs with a reserved blank. [The palette](lean/MathProofs/DyadicRank/MomentKeyPalette.lean) lists distinct codes, then clears only touched marks. The [list generator](lean/MathProofs/DyadicRank/MomentKeyChoices.lean) enumerates each binary split and active tuple once. It takes at most $ab^a$ updates for $a$ roles on $b\ge1$ letters. Each child pushes one report vector, a partner set and a reference to the current table. [Testing the pending frames](lean/MathProofs/DyadicRank/MomentKeyCorrect.lean) at a candidate leaf gives the same ring value and length as the support formula.

[The combined charge](lean/MathProofs/DyadicRank/MomentKeyPrice.lean) includes one shared directory, palette construction, at most $L(h+1)$ loop, branch and test events, syntax and signed delivery. [The writer](lean/MathProofs/DyadicRank/MomentKeyOutput.lean) takes a supplied order, loopless lists, signed weights bounded by $M\ge1$ and an initial bank. It does not test rank or shattering. For fixed $p,v,c$ with the VC hypothesis and $r\le(h+1)^c$, the stated charges are linear in the raw length and $n+1$ up to factors polynomial in $h,d_M$.

**Limits.** The one-tape page solver does not allocate the profile writer. The writer uses logical access and assumes sharing of the tables, lists and updated vectors. Its event rates are assigned allowances. Physical placement and sharing, primitive listings and digit extraction, record conversion, addresses, wiring and controller costs still require proofs. The general rank estimate is exponential. Neither the unrestricted fast profile theorem nor the end-to-end bit-time theorem follows.

### Tranche 82 handoff

Lean inputs at `c459547726211e125d076ca6bb0ebe2c17ea5319` have family tree `e5eeef685f01faf36859dce831985552b98f69fa`, aggregate blob `3f0d09610e4e7f4ae6f466e493c029ed66ab5ef5` and audit blob `3625ba89f5449c91e27e722c1f4828f20da6f88d`. That checkpoint separates selective namespace opens in the new code and eight earlier files, registers the modules and updates the [reproduction order](#reproduction-and-evidence). `674ff68e1` updates the proof map and paper instructions.

Static traversal from 829 direct imports reaches all 937 family modules. All 1,394 internal import edges respect the listed order. The audit expects 938 modules including the aggregate. Its 3,879 print commands name 3,845 distinct declarations. Each of the 163 new theorem statements has one print command. The whole-word scan of 940 Lean files including the audit, aggregate and preserved research proof found no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` attribute.

**UNVERIFIED.** The coordinator on bakkie still needs a fresh build with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`, one build per worktree, including the [tranche 73 repairs](#repairs-before-new-modules). Check every axiom report and the full declaration traversal for only `propext`, `Classical.choice` and `Quot.sound`. Run the missing-module negative control and compare kernel replay coverage with the full module list. Tranche 36 at `4cd2936def4a` remains the last coordinator-confirmed build.

**Paper.** `d8aabb928`, `92da5f9dd` and `457c57a28` extend the [TeX source](preprints/dyadic-rank/paper.tex) through Section 274, SHA-256 `d161911efd3ebf468098c611fe3812b17330b251336f509a5c7247f0672b00be`. Groups, braces, math delimiters and environments balance in the ten new sections. The unchanged 196-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration and visual review remain with the coordinator.

## Tranche 83 · Finite tapes and local cut sizes

**PARTIAL · UNVERIFIED.** Fetched the PR branch, reset the authorized worktree to `955a5952e242a178ae8fd8de2c66e97e9f6c034f` and confirmed clean status before writing. No Lean, builds, installs or paper renders ran on xanthe. The [proof map](lean/docs/dyadic-rank.md) links all 40 new modules to the paper.

**Finite tapes, Sections 275–277.** Checkpoints `a721382b9`, `95ba6be92`, `5d3753606` and `57bb5588b` replace the supplied initial bank on this path with arbitrary bits from the input and output tape. The [word and array readers](lean/MathProofs/DyadicRank/MomentWireBlock.lean) consume consecutive fields and return the suffix. The [work tape](lean/MathProofs/DyadicRank/MomentWireExchange.lean) supplies the frame array before a sweep. The writer initializes the used frames before interpreting them. After each prime it writes and reloads all frames, the primal and adjoint files and the count. The [residue feed](lean/MathProofs/DyadicRank/MomentWireFeed.lean) uses the reloaded registers.

Let $A$ count frame bits, $F$ the entire work image, $P$ the initial packed bank, $Y$ the signed output and $J=\max(P,Y)$. For tapes $s,u$, [admission](lean/MathProofs/DyadicRank/MomentWireGate.lean) requires exactly $F\le |s|$ and $J\le |u|$. Refusal costs preparation plus $3\min(F,|s|)+3\min(J,|u|)+2$. On admission [signed delivery](lean/MathProofs/DyadicRank/MomentWireRun.lean) adds at most $3F+3J+2+3P+t(3A+6F)+6Y$ to the previous upper bound for $t$ primes. It preserves the suffix from bit $Y$ of the second tape, even if $Y<P$.

**Local condition, Sections 278–280.** Checkpoints `e48bd2ad8`, `fdd5f8cf4` and `a4f7a410f` replace the common alphabet size in the estimate with [a recurrence](lean/MathProofs/DyadicRank/MomentLocalMass.lean). Leaves have value one. At a node let $S(a)$ be the sum of child values at arity $a$. Use $S(a)$ for $a\le1$ and $\max(S(a),b^aS(a-1))$ otherwise, where $b$ counts the union of the two local row families with the blank. The [length estimate](lean/MathProofs/DyadicRank/MomentLocalProgram.lean) is at least as strong as the uniform estimate. The writer has no need to evaluate the recurrence.

For $p\ge3$, $r\ge1$, raw directed length $e$ and order depth $H$, set $Q=er+(n+1)\lceil r^{p-\lfloor p/2\rfloor/5}\rceil$. If $R_{\rm root}(2+p)\le2^H+Q$, [`run_fast`](lean/MathProofs/DyadicRank/MomentLocalOutput.lean) gives all signed coordinates on admission at charge bounded by $Q$ times an explicit rate in the digit lengths of $n,e,r,M$ and $p$. At fixed $p$ this rate is polynomially bounded in those lengths. The numerical condition is an extra hypothesis even when $r$ bounds the ranks. For pairwise incomparable nonblank cuts, [the exact excess](lean/MathProofs/DyadicRank/MomentLocalBand.lean) is the sum of $2^d(b^{2+p}-1)$ with $d$ the remaining height at each such cut. [Volume bounds](lean/MathProofs/DyadicRank/MomentLocalVolume.lean) give sufficient rank and VC tests.

**Filtering and obstructions, Sections 281–282.** For each supplied order on $2r$ vertices, `2ff4e1438` constructs a [matching across the root](lean/MathProofs/DyadicRank/MomentObstructionGap.lean) with rank $r$ and unpruned length at least $(2r+1)^{2+p}>rQ$. Checkpoint `e5ac53264` [filters before sizing](lean/MathProofs/DyadicRank/MomentLocalDelivery.lean), adds the survey and filtering price, preserves the original pinned entries and uses the original $e$ in $Q$. It requires the local condition on the surviving lists. When all distinct in- and out-degrees are below $p$, including the matching case, those lists are empty and the charge may use parameter one independently of the original rank.

Checkpoint `89aa2496a` gives a [dense obstruction](lean/MathProofs/DyadicRank/MomentDenseGap.lean). Remove the same matching from the complete loopless host. For $3\le p\le 2r-2$ with all weights nonzero, every arc survives. Now $e=2r(2r-2)$ and $r$ bounds sibling ranks by dimension. The root still has $2r+1$ letters. Even a refusal costs more than $rQ$ since sizing precedes both probes. These lower bounds concern this enumeration and the given order. Other compilations and choices of order remain possible.

**Limits.** The tape charge covers the specified passes. The transient arrays inside a sweep, syntax, masks, shared directory, stream staging, digit extraction, addressing, wiring and controller still lack a full physical implementation and cost proof. The general fast profile bound and end-to-end bit time remain open.

### Tranche 83 handoff

The Lean inputs at `2afc5437d4e39a980b9dc2e1c5fc62172d3c5d0f` have family tree `3620ffd0ed69800512cdd80b8d20e529809170ba`, aggregate blob `4d6344712f781bec8134dc3d8fa66486bed98b4b` and audit blob `43754602b601c146b4330828fd3e946f0b965b7c`. Checkpoint `cb43031bd` updates the proof map and paper instructions.

Static traversal from 869 direct imports reached all 977 family modules. All 1,450 internal edges respect the [reproduction order](#reproduction-and-evidence). The audit expects 978 modules including the aggregate. Its 4,000 print commands name 3,966 distinct declarations, with one query for each of the 121 new theorem statements. A whole-word scan of 980 Lean files including the preserved research proof, audit and aggregate found no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` attribute. These are source checks only.

**UNVERIFIED.** The coordinator on bakkie still needs one fresh build per worktree with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`, including the [tranche 73 repairs](#repairs-before-new-modules). Check every axiom report and the full declaration traversal for only `propext`, `Classical.choice` and `Quot.sound`. Run the missing-module negative control and compare kernel replay coverage with the full module list. Tranche 36 at `4cd2936def4a` remains the last coordinator-confirmed build.

**Paper.** Checkpoint `5831869a8` extends the [TeX source](preprints/dyadic-rank/paper.tex) through Section 283, SHA-256 `e504c0e079dc7a4eb69e471fe1db1acef354e74a7c49811bdae72b53dd98fcdd`. Groups, braces, math delimiters and environments balance in all nine new sections. The unchanged 196-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration and visual review remain with the coordinator.

## Tranche 84 · One prefix and three ways to compute the profile

**PARTIAL · UNVERIFIED.** Fetched the PR branch and reset the authorized worktree to `17dd30d51af36bb699322886f1a432544c553471`. Confirmed clean status before writing. No Lean, builds, installs or paper renders ran on xanthe. The [proof map](lean/docs/dyadic-rank.md) links all 35 new modules. The [32 bounded checks](#tranche-84-checks) exercise finite models.

**One finite tape, Section 284.** Checkpoints `b32df0535` and `2a8cab367` retain the final work tape of the same prime sweep that supplies the signed result. [`MomentReuse.run_iff`](lean/MathProofs/DyadicRank/MomentReuseGate.lean) gives admission exactly at $C=\max(F,P,Y)$ for work length $F$, seed length $P$ and answer length $Y$. The single probe saves $3\min(F,\max(P,Y))+1$ on an admission. Refusal adds $3|s|+1$ to preparation. [`run_spec`](lean/MathProofs/DyadicRank/MomentReuseRun.lean) gives all signed entries, the encoded prefix and the original suffix starting at $\max(F,Y)$. When $Y<F$, work bits may remain between them. The seed, work images between primes and answer occupy the prefix at different times.

**Length and masks, Sections 285–286.** Checkpoint `27fa1e394` [bounds measured keyed length](lean/MathProofs/DyadicRank/MomentFloorSize.lean) by $R\le L\le RD$ for the local value $R$ of Section 278, $k=2+p$, $h=d_n$ and $D=((1+6\cdot2^k)(h+1))^k$. The lower induction uses two distinct full continuations and two distinct proper splits at nonempty arity at least two. Empty active sets are excluded. The keyed request is at least $2(R+1)$ and even sizing for a refusal costs at least $R$.

Checkpoint `bf35febe3` partitions senders into three disjoint classes for any three masks of Section 247. The surviving sibling matrix is a [sum of three restrictions](lean/MathProofs/DyadicRank/MomentTransferRank.lean). Rank at most $r$ becomes at most $3r$ and an alphabet of size $b$ grows to at most $3b-2$. Each split reduces arity, giving [`root_le`](lean/MathProofs/DyadicRank/MomentTransferMass.lean) with factor $\lambda_k=3^{k(k+1)/2-1}$ independent of height. The construction attaining both cut bounds is written only.

**Selection before sizing, Sections 287–288.** At `22ee9151b` the filtered graph $G$ supplies $W$, the sum of products of distinct in- and out-degrees, and a keyed plan. A [postorder array](lean/MathProofs/DyadicRank/MomentChoiceTable.lean) gives $\min(W,R(G))$ without listing walks or slates. Equality to $W$ selects the walk route even at zero. The untruncated product fits in $1+k(h+1)+6h$ bits. Checkpoints `856bfc350` and `dfb151752` [deliver the original signed entries](lean/MathProofs/DyadicRank/MomentChoiceRun.lean) on admission and bound both the charge and three times the request plus one by $n+1+e+\min(W,R(G))$ times a common rate. Here $e$ is the original raw directed length. The keyed route alone measures syntax. The walk route uses a port of length $\max(P,Y)$ with logical scratch. Checkpoint `744841a25` gives [`bypass`](lean/MathProofs/DyadicRank/MomentChoiceDense.lean) on the same complements of crossing matchings that forced the previous filtered writer above $rQ$.

**Three routes, Section 289.** At `24b6b93ed` the mixed diagonal choice on the original lists $N$ gives rectangle volume $V=(n+1)ab$ for the two class counts. The selector chooses the rectangle when $V\le\min(W,R(G))$, and otherwise uses the preceding comparison. [`run_spec`](lean/MathProofs/DyadicRank/MomentFusionRun.lean) and [`space_le`](lean/MathProofs/DyadicRank/MomentFusionRank.lean) bound charge plus requested tape length by

$$
  (n+1+e+\min(V,W,R(G)))\,\mathrm{jointRate}(d_n,d_M,p).
$$

This includes setup, the probe and refusal. The rectangle route also uses the short port. On a fit, the signed words decode to all original pinned values.

For $p\ge3$, $r\ge1$, set $T=\lceil r^{p-\lfloor p/2\rfloor/5}\rceil$ and $Q=er+(n+1)T$. The coefficient before the rate is at most $(2+3\lambda_k)Q$ under any one of $W\le2er+nT$, $R(G)\le2^H+Q$, $R(N)\le2^H+Q$ or $V\le Q$. This includes $n\le2r+1$, and on symmetric support it includes any valid class product at most $T$ under any diagonal. The implementation does not read $r$. Polynomial growth of the rate in the digit lengths at fixed $p$ is by inspection.

**Limits, Sections 290–291.** At `20b75f58a`, [`MomentFusion.gap`](lean/MathProofs/DyadicRank/MomentFusionGap.lean) derives both a request and a charge above $rQ$ from explicit count hypotheses. The paper supplies the host argument separately. Place $r$ disjoint complete bipartite blocks across the root and match the spare vertices consecutively within each half. The matching disappears on filtering but separates classes on the original host. This specifically limits the stated selector. Computing classes on the survivors would merge the isolates. The unrestricted fast profile bound is open. The tape covers only designated transfers. The directory, syntax, masks, transient arrays and registers, staging, digit extraction, addressing, wiring and controller lack complete physical costs.

### Tranche 84 handoff

Checkpoint `3c93b55a5` adds the aggregate imports, axiom queries and [reproduction order](#reproduction-and-evidence). Checkpoint `52b33ab37` updates the paper instructions and proof map. A separate source pass identified the missing direct import for `ioMoves`, corrected at `daa98806df5ffd76c055f2bd69d6cc090ce9c1fb`. The Lean family tree there is `35d6ece4fa7d9a7fdb4b1d6dc013ead71fe461e9`, aggregate blob `a2373bc9d430812d4f0163c18659f23759ff566a` and audit blob `41af8e8afbf0c538e0b542a523c668e0a400a10b`.

Static traversal from 904 aggregate imports reached all 1,012 family modules. All 1,501 internal edges respect the listed build order. The audit expects 1,013 modules including the aggregate. Its 4,102 print commands name 4,068 distinct declarations. Each of the 102 new theorem statements has one query. A whole-word scan of 1,015 Lean files including the research proof, aggregate and audit found no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` attribute. These are static checks only.

**UNVERIFIED.** The last coordinator-confirmed build remains tranche 36 at `4cd2936def4a`. Bakkie run `verify-20261227a` failed at `50ecde02b0ed`. The coordinator still needs one fresh build per worktree on bakkie with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`, including the [tranche 73 repairs](#repairs-before-new-modules). Check the print reports and the full declaration audit for only `propext`, `Classical.choice` and `Quot.sound`. Run the missing-module negative control and confirm complete kernel replay against the expected module list.

**Paper.** Checkpoint `0370793f3` extends the [TeX](preprints/dyadic-rank/paper.tex) to Section 291, SHA-256 `f63bc5263d2637461d61c3edb2587a72f4e8e103d2e6451135dbe229c4bdbed8`. The eight new sections pass static checks for groups, braces, math delimiters and environments. The unchanged 196-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration and visual inspection remain with the coordinator.

## Tranche 85 · Saving the selector rows and recomputing classes

**PARTIAL · UNVERIFIED.** Fetched the PR branch, reset the authorized worktree to `7665ced267e4541a4cbfc8ee980d20895aff397c` and confirmed a clean start. No Lean, builds, installs or paper renders ran on xanthe. The [proof map](lean/docs/dyadic-rank.md) lists the 23 new modules. Section 300 summarizes the three new models among the [35 bounded checks](#tranche-85-checks).

**Saved rows, Sections 292–293.** Checkpoints `9a6aed6819` and `1cef14b44d` encode each clipped count row in $B=(k+1)d_W$ cells for $k=2+p$ and distinct two-step walk count $W$ on the filtered lists $G$. Each left visit leaves a row to save during the right visit. [`visit_spec`](lean/MathProofs/DyadicRank/MomentPostProof.lean) recovers the logical row and bounds the changed prefix. At height $H$, the stack needs exactly $S=HB$ cells. The probe costs $3\min(S,|s|)+1$. On a fit, [`scan_spec`](lean/MathProofs/DyadicRank/MomentPostSurvey.lean) supplies the root score $\min(W,R(G))$ and counts $8B(2^H-1)$ further moves.

At `b8d268bcea`, [`overlay`](lean/MathProofs/DyadicRank/MomentPostOverlay.lean) uses $3H\le2n$ and $W\le n^3\le(nM)^k$ to fit the stack inside the signed answer of length $Y$ for $p>0$, $M\ge1$. The solver receives the tape left by the scan. Its own request suffices for both stages. On admission the answer replaces the stack and the original suffix survives from $\max(F,Y)$ on the keyed route and from $Y$ on the others. A refusal at the second probe may follow writes to the stack.

**Four routes, Section 294.** Checkpoint `5b0c6623e4` adds the open rectangle on the surviving lists with volume $U=(n+1)ab$ for its outgoing and incoming class counts. The tie order is this rectangle, the original mixed rectangle of volume $V$, the walk route and the keyed recurrence. Only a keyed winner sizes the keyed syntax. [`run_iff`](lean/MathProofs/DyadicRank/MomentRediscoverGate.lean) tests exact capacity. [`run_spec` and `joint`](lean/MathProofs/DyadicRank/MomentRediscoverRun.lean) give signed readback on a fit and bound charge plus requested cells, including refusal, by

$$
 (n+1+e+\min(U,V,W,R(G)))\,\mathrm{jointRate}(d_n,d_M,p).
$$

Here $e$ is the original raw directed length. The original input is loopless and the weights satisfy the stated magnitude bound.

**Rank conditions, Sections 295–297.** At `7312a9ad5d` the original support is symmetric. The filtered lists can be directed. Each full surviving support in either direction must be visible on some rectangle of the cover. [Reversing the masks](lean/MathProofs/DyadicRank/MomentRediscoverRows.lean) bounds each dictionary by $3|\mathcal A|-2$ for the pool of original row traces and a blank. Put $Q=er+(n+1)\lceil r^{p-\lfloor p/2\rfloor/5}\rceil$ with $p\ge3$, $r\ge1$. When $10v+\lfloor p/2\rfloor\le5p$ and the sum of the individual trace bounds is at most $cr^v$, [`covered`](lean/MathProofs/DyadicRank/MomentRediscoverRank.lean) gives coefficient $(2+(3c+1)^2)Q$ before the rate. The single-cut version uses bounds on both ranks and both row VC dimensions. The prior sufficient conditions still apply.

At `651332bc2d`, equal or disjoint original rows across a cut give an [identity minor](lean/MathProofs/DyadicRank/MomentRediscoverMinor.lean) for the nonempty classes. With both ranks at most $r$ and the survivors crossing the cut, the joint alphabet has size at most $2r+1$, each filtered dictionary has size at most $6r+1$ and `blocks` gives coefficient $51Q$ before the rate.

**Limits, Sections 298–299.** At `b5d1c70ea6`, [`bypass`](lean/MathProofs/DyadicRank/MomentRediscoverBypass.lean) selects the short port under $U\le Q$ and $rQ<R(G)<\min(V,W)$. It gives coefficient $3Q$ before the rate where Section 290 forced a keyed request above $rQ$. With the small blocks of Section 299 still present, [`gap`](lean/MathProofs/DyadicRank/MomentRediscoverGap.lean) derives a request above $rQ$ from explicit count hypotheses. The charge also exceeds $rQ$ whenever the selector stack fits. Deriving the hypotheses for the displayed host families remains written only. This limitation concerns these four routes. The unrestricted fast profile bound remains open.

### Tranche 85 handoff

Checkpoint `e8c0627254` registers the modules, axiom queries and [reproduction order](#reproduction-and-evidence). Checkpoint `b7b152fc18` makes recursive arguments, trace pools and minor substitutions explicit. Checkpoint `53de267f28` makes the successor exponent explicit in the selector depth estimate. The family tree is `ae7202a131ae5a2bb94fb608943f5ffc5649a81e`, the aggregate blob is `312a875b1518d45fc41b83757e3b1a537a41b632` and the audit blob is `ab91aa14eb1c6cf9980cfa93b548bcfbea1a8d42`. Checkpoint `797366199f` updates the proof map and paper instructions.

Static traversal from 927 aggregate imports reached all 1,035 family modules. All 1,533 internal edges respect the reproduction order. The audit expects 1,036 modules including the aggregate. Its 4,179 print commands name 4,145 distinct declarations. Each of the 77 new theorem statements has one query. A whole-word scan of 1,038 Lean files including the research proof, aggregate and audit found no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` attribute. These checks inspect source only.

**UNVERIFIED.** Tranche 36 at `4cd2936def4a` remains the last coordinator-confirmed build. Bakkie run `verify-20261227a` failed at `50ecde02b0ed`. A fresh coordinator build on bakkie must include the [tranche 73 repairs](#repairs-before-new-modules). Use one build per worktree with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`. Check the print reports and the full declaration audit for only `propext`, `Classical.choice` and `Quot.sound`. Run the missing-module negative control and confirm complete kernel replay against the expected module list.

**Paper.** Checkpoints `3fd13afb87` and `41a1c50318` extend the [TeX](preprints/dyadic-rank/paper.tex) through Section 300, SHA-256 `1b43908e6b3c19401b64730480b6574cb0d4f58aeb05b7da71a18e52a41012b8`. The nine new sections pass static delimiter and environment checks. The unchanged 196-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration and visual inspection remain with the coordinator.

## Tranche 86 · Returning rows and restricting each endpoint rectangle

**PARTIAL · UNVERIFIED.** Fetched the PR branch, reset the authorized worktree to `ee1cca0a711a6f69bb23cd7b3ad0253a8e556343` and confirmed a clean start. No Lean, builds, installs or renders ran on xanthe. The [proof map](lean/docs/dyadic-rank.md) lists 37 new modules and the [bounded checks](#tranche-86-checks) include three new models.

**Selector, Sections 301–302.** Checkpoints `0827df6947` and `a19ed9e935` store the current row as well as the pending left rows. With $k=2+p$, $H$ the padded depth, $d_x=\lceil\log_2(x+1)\rceil$ and $W$ the filtered walk count, arities zero and one agree. Store only the $k$ positive fields in $B=kd_W$ cells. Each [return](lean/MathProofs/DyadicRank/MomentResidentProof.lean) leaves its row at the head. The parent reads both images before overwriting the left. The exact traversal request is $S=(H+1)B$. Including the root read, the [scan](lean/MathProofs/DyadicRank/MomentResidentSurvey.lean) costs $6B+14B(2^H-1)$ after the probe. The stack fits in the answer for $M\ge1$, $p>0$. A short first probe makes no writes. A later refusal may leave the prefix changed.

**Local formulas, Sections 303–305.** Checkpoints `a3c7fd77b5`, `32a1beb12f` and `d8861280f6` restrict injection to a separate set for each ordered pair of labels. A two-step walk [places all three vertices](lean/MathProofs/DyadicRank/MomentTicket.lean) at its own key. When $p>0$ one middle witnesses both endpoints and all middles are included. The [polynomial identity and adjoints](lean/MathProofs/DyadicRank/MomentDomainValue.lean) give signed pins through the existing reverse sweep and CRT.

At `a434d48bf9` the mixed plan on the **original** support supplies labels. For each middle let $x,y$ be its distinct incoming and outgoing degrees and $l,j$ the corresponding numbers of labels. Count $I=\sum(lj+xj+yl)$ before issuing any records. Grouped volume including headers is at most $2I$. Checkpoint `d296f3e5d3` [samples the seed](lean/MathProofs/DyadicRank/MomentDomainPort.lean) before using a slot of $3d_n$ cells. Each transfer costs $18d_n$ including duplicates. Only decoded records enter the [index](lean/MathProofs/DyadicRank/MomentDomainIndex.lean). The index and intermediate arithmetic still use logical storage.

**Dispatch and bounds, Sections 306–309.** At `d396bbb26a` the [driver](lean/MathProofs/DyadicRank/MomentFiveGate.lean) compares $I$ against the four prior counts before expanding the winning program. Ties favor $I$, then $U,V,W,R(G)$ in order. Only a keyed winner sizes the keyed program. For raw loopless lists of length $e$, weights of magnitude at most $M$, $M\ge1$ and $p>0$, [joint](lean/MathProofs/DyadicRank/MomentFiveRun.lean) bounds the charge plus requested cells on every tape by

$$
 (n+1+e+\min(I,U,V,W,R(G)))\,\mathrm{MomentFive.jointRate}(d_n,d_M,p).
$$

The request lies between the short port and the four-way request. On a fit the signed answer overwrites the selector and record slot. The original suffix survives from $Y$ on the short routes and from $\max(F,Y)$ on the keyed route.

At `8f065a9881`, at most $d$ incident labels each way gives $I\le3ed$. Write $Q=er+(n+1)\lceil r^{p-\lfloor p/2\rfloor/5}\rceil$ for $r\ge1$, $p\ge3$. Then $d\le cr$ gives coefficient $(1+3c)Q$ before the rate. Under symmetry a rank bound $r$ and VC dimension at most one on every neighborhood against all columns give $7Q$. Equal or disjoint full rows give $2n+1+3e$ for any $p>0$. The [bypass](lean/MathProofs/DyadicRank/MomentFiveBlocks.lean) uses the short port under the Section 299 inequalities where the previous request exceeded $rQ$.

At `7d273bca5a` a separate [dyadic estimate](lean/MathProofs/DyadicRank/MomentFiveDyadic.lean) uses the original sibling ranks under symmetry. On each directed sibling cut require a cover by at most $m$ families of VC dimension at most one and at most $c$ distinct full neighborhoods extending each nonempty trace. The [path argument](lean/MathProofs/DyadicRank/MomentTicketPath.lean) bounds $d$ by $Hmc(r+1)$, giving coefficient $(1+6Hmc)Q$. The blank is exempt.

**Limitation, Sections 310–311.** Checkpoint `ddae3570a5` gives a [conditional lower bound](lean/MathProofs/DyadicRank/MomentFiveGap.lean) for this meter. Replace the small blocks of Section 299 by staircases of groups of four vertices in each part. At $p=3$ the written counts give $rQ<\min(I,R(G))$ and $R(G)<\min(U,V,W)$. After the selector fits, either the record allowance or keyed sizing exceeds $rQ$. For $r\ge256$ the request also exceeds $rQ$. Lean assumes the count inequalities. The unrestricted target remains open, as do physical construction and access costs for the dictionaries, index, transient arrays, plan, arithmetic, formula generation, addresses, wiring and control.

### Tranche 86 handoff

Checkpoint `414b57e1b5` registers the modules, queries and [reproduction order](#reproduction-and-evidence). The family tree is `d5618a384e26d16bf6e58206ba5a2cf9b22fb5f0`, the aggregate blob is `367bb9d32cfdbcae22a5371a4892573aa8f30521` and the audit blob is `8a0784d28984a64086b56f1730aadbb3316dbf7a`.

Static traversal from 964 aggregate imports reached all 1,072 family modules. The reproduction order respects all 1,585 internal edges. The audit expects 1,073 modules including the aggregate. The 4,298 print queries name 4,264 distinct declarations. Each of the 119 new theorem statements has exactly one query. A whole-word scan of 1,075 Lean files including the aggregate, audit and research proof found no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` attribute.

**UNVERIFIED.** The last coordinator-confirmed build remains tranche 36 at `4cd2936def4a`. Bakkie run `verify-20261227a` failed at `50ecde02b0ed`. The coordinator needs a fresh build on bakkie including the [tranche 73 repairs](#repairs-before-new-modules). Run one build per worktree with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`. Check the print reports and full declaration audit for only `propext`, `Classical.choice` and `Quot.sound`. Run the missing-module negative control and compare kernel replay against the full expected list.

**Paper.** Checkpoints `c20dc57b15` and `0d3d8e8439` extend the [TeX](preprints/dyadic-rank/paper.tex) through Section 312, SHA-256 `ccf51424c33fa0fa6f5ae443d2d4444ac2a7106d2bc2a04a74390754bb53ba13`. Static delimiter and environment checks passed on the twelve new sections. The unchanged 196-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration and visual inspection remain with the coordinator.

## Tranche 87 · Independent choices at a blank root

**PARTIAL · UNVERIFIED.** Fetched the PR branch, reset the authorized worktree to `2188aa997c2234913d6a727b885609e69cce9169` and confirmed a clean start. No Lean, builds, installs or renders ran on xanthe. The [proof map](lean/docs/dyadic-rank.md) covers 36 new modules. The [bounded checks](#tranche-87-checks) include two new models.

**Separation and merge, Sections 313–314.** At `912b712499` a [closed colouring](lean/MathProofs/DyadicRank/MomentIsland.lean) agrees on the ends of every raw arc. Each side keeps its own rows and replaces all other rows by empty lists. The lengths sum to $e$, including repetitions. For $p>0$ any surviving term has a two-step path joining both endpoints. Every other middle is on the same side. Thus [each signed pin](lean/MathProofs/DyadicRank/MomentIslandPin.lean) comes from the call on the side of its pinned vertex. No symmetry or sign condition is needed for this identity.

Checkpoint `1777f26ff0` [switches words](lean/MathProofs/DyadicRank/MomentSpliceStream.lean) on adjacent answer images. Write $k=2+p$, $m=kn$, $b=1+\lceil\log_2((nM)^k+1)\rceil$ and $Y=mb$. Two heads copy one bit at a time, writing only to the first panel. The [readback](lean/MathProofs/DyadicRank/MomentSpliceRead.lean) costs $2Y+m(8b+1)+3Y=13Y+m$ including positioning, controls, copies and sampling. The signed array is decoded from the tape. No third answer panel is reserved there. The model still charges for generating controls, indexing and transient arrays at logical rates.

**Provisioning, Sections 315–316.** At `9c85d5ebd0` the [second call](lean/MathProofs/DyadicRank/MomentDuoPair.lean) runs on the actual suffix of the first successful tape from $Y$, including any changed workspace. Going to this suffix and back adds $2Y$ even on a second refusal. For seed length $S$, keyed work lengths $F_i$ (zero on short routes), $B_i=\max(F_i,Y)$ and individual requests $C_i=\max(B_i,S)$ the exact combined request is

$$
 C=\max(C_0,Y+C_1)=C_0+C_1-\min(C_0-Y,C_1).
$$

The [suffix calculation](lean/MathProofs/DyadicRank/MomentDuoPrefix.lean) at `3f214904cf` gives $B=\max(B_0,Y+B_1)$ and $C=\max(B,Y+S)$. On success the suffix from $B$ is the original one. For two short routes $C=Y+\max(Y,S)$, which can exceed the original unsplit request. A refusal can leave earlier writes in place.

At `661c620a7f` the [gate](lean/MathProofs/DyadicRank/MomentDuoGate.lean) builds the right-half trie from the supplied order and checks both crossing directions. Assume loopless lists and weights of magnitude at most $M$, $M\ge1$, $p>0$. Let $L$ denote the Section 306 minimum of $I,U,V,W,R$, evaluated independently on each argument. A crossing uses the original writer with coefficient $Z=Z_5=n+1+e+L(N)$. A blank root uses the pair with $Z=2(n+1)+e+L(N_0)+L(N_1)$. The statement [run_spec](lean/MathProofs/DyadicRank/MomentDuoRun.lean) gives exact admission, signed output on a fit and, on every tape, including refusals,

$$
 \mathrm{charge}+\mathrm{request}\le Z\,\mathrm{MomentDuo.rate}(d_n,d_M,p),
 \qquad d_x=\lceil\log_2(x+1)\rceil .
$$

**Comparison, Section 317.** Checkpoints `494e8917ba` and `060f86ae58` commute pruning and mixed diagonal marking with closed restriction. Each of the five counts on either side is at most its original value. Thus [compare](lean/MathProofs/DyadicRank/MomentDuoCompare.lean) gives $Z+e\le2Z_5$. At `3f214904cf` only one side pays for each middle, so [additive](lean/MathProofs/DyadicRank/MomentDuoBudget.lean) also gives $Z\le2(n+1)+e+\min(I,W)$. Both estimates include the crossing case. The two minima need not sum to at most the original one. At $p=1$ two copies of $K_{16,16}$ give $585+585>1040$.

**Rank estimates, Sections 318–319.** At `6467348a2a` the selected columns [detect zero](lean/MathProofs/DyadicRank/MomentShelterTag.lean), so even with no empty row a rank-$d$ directed cut has at most $q=2^d-1$ nonempty traces. Merging directions with one shared blank gives base $2q+1$. Filtering gives base $6q+1$. The [mass estimate](lean/MathProofs/DyadicRank/MomentShelterMass.lean) raises that base to $D(k)=k(k+1)/2-1$ per padded leaf.

At `2dcdbb5bb5` [Separate](lean/MathProofs/DyadicRank/MomentDuoBlocks.lean) assumes a blank root, symmetric support, equal or disjoint full rows on the left and both directed sibling ranks bounded by $d$ in the original right subtree. No rank or trace extension bound on the left is needed. With $A=(6q+1)^{D(k)}$ and depth $H$ the coefficient satisfies $Z\le3n+2+3e+2^H A$. The [half-tree estimate](lean/MathProofs/DyadicRank/MomentDuoHalf.lean) replaces $2^H A$ by $2^{H-1}(1+A)$ for $H\ge1$. Unchanged filtering on the right allows $A=(2q+1)^{D(k)}$. For $r\ge1$ and $p\ge3$ set $T=\lceil r^{p-\lfloor p/2\rfloor/5}\rceil$ and $Q=er+(n+1)T$. The [conditional rank bounds](lean/MathProofs/DyadicRank/MomentDuoRank.lean) give coefficient $(3+2A)Q$ for fixed $p,d$, or $5Q$ if $A\le T$. More generally $2^H A\le cQ$ suffices for $(3+c)Q$.

**Staircase and limitation, Sections 320–321.** Take the preceding structure with $p=3$, $d=1$, $n=2^H\ge2$ and $e\ge n(6r^3+1)$. At each nonisolated right vertex, degree at least three and nonzero weights at the first endpoint and some middle [keep all arcs on that side](lean/MathProofs/DyadicRank/MomentDuoKeep.lean). Then $Z\le er$ for $r\ge32$. Checkpoint `5878ad7de6` gives the same conclusion for arbitrary bounded signed weights when $r\ge512$. In the Section 310 order, for $r\ge256$, [bypass](lean/MathProofs/DyadicRank/MomentDuoGap.lean) compares $rZ$ against the old request under the Section 311 inequalities. This compares coefficients before multiplying by the new rate.

Swapping the middle quarters moves the large cut to the root. For powers of two $r\ge2^{23}$ the written bounds give $16nr^5\le R'\le3^{14}nr^5<nr^6\le\min(I,U,V,W)$. The crossing forces the original route. Under the explicit inequalities [reordered](lean/MathProofs/DyadicRank/MomentDuoOrder.lean) puts the request above $rQ$ and the charge above $rQ$ once the selector fits. The graph-to-hypothesis calculations for both orders remain written. This limitation applies to the automatic root test. An unrestricted fast profile bound and full physical costs of plans, dictionaries, scratch storage, formula construction, addressing, arithmetic, wiring and control remain open.

### Tranche 87 handoff

Checkpoints `ca6d9bd776` and `3f214904cf` register the modules, axiom queries and [reproduction order](#reproduction-and-evidence). The last Lean source checkpoint is `3f214904cfc4d0b2650b3f9de122065453d9b687`. The family tree is `4c3b4264b524a7d36bb8ab4db772349f9879ffcf`, the aggregate blob is `1ce8e7635a24114f5a05414a9fee5c5e6b4fffba` and the audit blob is `d308f8b5483a6cb10c7104162ad8c0b5b30d1d62`.

Static traversal from 1,000 aggregate imports reached all 1,108 family modules. The reproduction order respects all 1,651 internal edges. The audit expects 1,109 modules including the aggregate. The 4,421 print queries name 4,387 distinct declarations. Each of the 123 new theorem statements has exactly one query. A whole-word scan of 1,111 Lean files including the aggregate, audit and research proof found no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` attribute. These are source checks only.

**UNVERIFIED.** The last coordinator-confirmed build is tranche 36 at `4cd2936def4a`. Bakkie run `verify-20261227a` failed at `50ecde02b0ed`. The coordinator needs a fresh build on bakkie including the [tranche 73 repairs](#repairs-before-new-modules). Run one build per worktree with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`. Check the print reports and full declaration audit for only `propext`, `Classical.choice` and `Quot.sound`. Run the missing-module negative control and compare kernel replay against the full expected module list.

**Paper.** Checkpoints `09bc9e72fb` and `8ff2bdb78e` extend the [TeX](preprints/dyadic-rank/paper.tex) through Section 322, SHA-256 `0ae541f755da20c3245dea7086e00bcf59407287a84ac7b45d09d004bbe03c26`. Static delimiter and environment checks passed on all ten new sections. The unchanged 196-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration and visual inspection remain with the coordinator.

## Tranche 88 · Finding complete bipartite components in any order

**PARTIAL · UNVERIFIED.** Fetched the PR branch and reset the authorized worktree to `88480760a2a85d06dd47e712c5d63088b7e2b1ac` before writing. The starting worktree was clean. No Lean, builds, installations or renders ran on xanthe. See the [proof map](lean/docs/dyadic-rank.md) and [three new models](#tranche-88-checks).

**Recognition, Sections 323–324.** At `642e7cec88` the [first scan](lean/MathProofs/DyadicRank/MomentPeel.lean) compares the canonical open row names of the neighbours of $x$ against the first one. An empty list passes. Set $f(x)=0$ when $x$ and every neighbour pass. On symmetric support [closure](lean/MathProofs/DyadicRank/MomentPeelClosed.lean) follows because a passing neighbour sees only copies of the original row. Call a colouring eligible if it is closed and the zero-side rows are equal or disjoint. [Maximality](lean/MathProofs/DyadicRank/MomentPeelMaximum.lean) gives the largest eligible zero side, including isolates. This works even with unequal repetitions in the two directions.

Write $P,R$ for the padded zero and one sides of $f$. Checkpoint `80f2e290f6` [compares every residual cut](lean/MathProofs/DyadicRank/MomentPeelRank.lean) with the same rectangle under any eligible colouring. Each directed rank can only decrease. At `27febe00b5` [removing any eligible zero side first](lean/MathProofs/DyadicRank/MomentPeelRepeat.lean) gives the same final $R$ including order and repetitions. In $R$ every nonempty row has two neighbours with different supports, or has a neighbour with that property. The [fixed point test](lean/MathProofs/DyadicRank/MomentPeelFixed.lean) works for directed lists too.

**Physical passes, Sections 325–326.** At `50add75b55`, set $h=\lceil\log_2(n+1)\rceil$ and $B=nh$. Each [exchange](lean/MathProofs/DyadicRank/MomentPeelPanel.lean) stamps a full column, samples the changed tape and decodes the sample. The [three passes](lean/MathProofs/DyadicRank/MomentPeelScan.lean) put the names, flags and colours at the same address zero. With $M\ge1$ the future answer of $Y$ bits covers $B$. On a tape of length $v<B$, the initial probe refuses for $3v+1$ before discovery. Otherwise the probe and exchanges take $9B+12n+1$ operations and preserve the original suffix from $B$.

At `77c27b5b74` the [gate](lean/MathProofs/DyadicRank/MomentPeelLive.lean) checks closure and that both sides have nonempty rows. On failure it makes one original call with request $C_5(N)$ and coefficient $Z_5(N)$. Otherwise it calls $P$ and then $R$, each choosing among the five counts. The coefficient is $Z=Z_5(P)+Z_5(R)$ and the exact request is $C=\max(C_5(P),Y+C_5(R))$. At `770041c7b0` [run_spec](lean/MathProofs/DyadicRank/MomentPeelRun.lean) takes loopless lists, $M\ge1$, bounded signed weights and $p>0$. It gives exact admission, signed pins and original suffix preservation on success, and on every tape

$$
 \mathrm{charge}+C\le Z\,\mathrm{MomentPeel.rate}(h,d_M,p).
$$

The physical exchanges leave the staged arrays, indexing and dictionary work at logical rates. Later refusals can leave writes in the prefix. The admission rule does not compare the combined request with an alternative unsplit or reversed call.

**Comparison and rank estimates, Sections 327–329.** At `5edd0be06e` [both general comparisons](lean/MathProofs/DyadicRank/MomentPeelCompare.lean) from Section 317 still hold. On symmetric support let $A,T$ be the zero and one sides of any eligible colouring. Write $L(T)$ for the five-way minimum. The [residual comparison](lean/MathProofs/DyadicRank/MomentPeelMin.lean) gives $Z_5(R)+e(T)\le Z_5(T)+e(R)$ and

$$
 Z\le 3n+2+e+2e(P)+L(T)\le 3(Z_5(A)+Z_5(T)).
$$

The two minima need not sum to the smallest possible value. With $p=3$ and unit weights, $K_{5,5}$ followed by $K_4$ gives $110+28$ instead of $0+135$ on the all-one colouring.

A [cover](lean/MathProofs/DyadicRank/MomentPeelCover.lean) for $T$ can add child costs at any blank split. A subtree of remaining height $j$ with at most $q$ nonempty traces per directed sibling cut costs $2^j(zq+1)^{k(k+1)/2-1}$ for $k=2+p$, $z=6$, or $z=2$ when filtering leaves $T$ unchanged. Rank $d$ permits $q=2^d-1$. Checkpoints `f6767e0ec5` and `27febe00b5` give $Z\le3n+2+3e+a$ for total cover cost $a$. With $p\ge3$, $r\ge1$ and $a\le cQ$, the [joint bound](lean/MathProofs/DyadicRank/MomentPeelQuota.lean) for the filtered case is $(3+c)Q$ times the rate. Neither the colouring nor the cover is supplied to the algorithm.

**Two orders and a limitation, Sections 330–331.** At `66493021b0` the [quarter estimate](lean/MathProofs/DyadicRank/MomentPeelQuarters.lean) prices two inactive quarters and two rank-one quarters below three blank residual cuts. For $p=3$, $n=2^H$ with $H\ge2$, $e\ge n(6r^3+1)$, [stair](lean/MathProofs/DyadicRank/MomentPeelStair.lean) gives $Z\le er$ at $r\ge512$, or $r\ge32$ if the witness residual survives filtering unchanged. This handles the swap of Section 321 under the stated hypotheses. In the written example the previous request exceeds $rZ$ before multiplying by the new rate.

Splitting one part of every large block in two and joining the halves makes every block vertex lie on a triangle. All staircases also have the local obstruction. Now $e=n(7r^3+1)$ and the original writer runs. Under explicit inequalities [gap](lean/MathProofs/DyadicRank/MomentPeelGap.lean) puts the request above $rQ$ and the charge above $rQ$ after both probes fit. Both graph-to-hypothesis calculations are written arguments. An unrestricted fast profile bound and complete physical costs remain open.

### Tranche 88 handoff

The last Lean source checkpoint `d514d34e499d8153cd98c53699f1b5910d025e14` registers the new modules and axiom queries in [reproduction order](#reproduction-and-evidence). The family tree is `7e6fd0b5c979668410d14027b18c36c507d9f8e8`, the aggregate blob is `988d9902db33a285f9c942a3aa59a2f99a172039` and the audit blob is `b094382fb5b293bb33df9824b7204b7fee805aa4`. Source inspection caught a missing import of `MomentShelterUnits` in `MomentPeelBound`, added in `27febe00b5`.

Static traversal from 1,025 aggregate imports reached 1,133 family modules. The order respects all 1,695 internal imports. The audit expects 1,134 modules including the aggregate. Its 4,501 print queries name 4,467 distinct declarations, with one query per new theorem across 25 modules and 80 theorem statements. A whole-word scan of 1,136 Lean files including the aggregate, audit and research proof found no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` attribute.

**UNVERIFIED.** Tranche 36 at `4cd2936def4a` remains the last coordinator-confirmed build. Bakkie run `verify-20261227a` failed at `50ecde02b0ed`. The [tranche 73 repairs](#repairs-before-new-modules) and later increments still require a fresh coordinator build on bakkie with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`, one build per worktree. Check print reports and all declarations against `propext`, `Classical.choice` and `Quot.sound` only, then run the missing-module control and compare kernel replay with the expected modules.

**Paper.** Checkpoints `894a7709ee` and `7cb8e6d78e` extend the [TeX](preprints/dyadic-rank/paper.tex) through Section 332, SHA-256 `fedb5fcb8a57a856ed2c97c6f781abdd9798a20980b477b9f83d3209412064f2`. Static group, environment and delimiter checks passed for all ten sections. At `9aff439dea` the proof map and command table cover the additions. The unchanged 196-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Coordinator regeneration and visual inspection are pending.

## Tranche 89 · Comparing component costs before choosing a writer

**PARTIAL · UNVERIFIED.** Fetched the PR branch and reset the authorized worktree to `80288ae0ad92aac5adedaefbecfe59cc62bf897a` before writing. The starting worktree was clean. No Lean, builds, installs or rendering ran on xanthe. See the [proof map](lean/docs/dyadic-rank.md) and [finite checks](#tranche-89-checks).

**Component names and linked banks, Sections 333–334.** Write $e$ for raw list length, $E$ for distinct directed arcs and $h=\lceil\log_2(n+1)\rceil$. At `d61e303a24` unequal tags trigger a [splice](lean/MathProofs/DyadicRank/MomentLink.lean) of two disjoint lists. The shorter list changes names, with the target winning ties. Checkpoint `3e08609f26` pays each change from the increase in binary length of the list size at that vertex. The [arc sweep](lean/MathProofs/DyadicRank/MomentLinkRun.lean) at `fc592384e9` gives $n+m\le nh$ for $m$ name changes, including all repeated arcs in the scan. Final names $\nu$ agree across every arc and every closed colouring $g$ has $g(\nu(x))=g(x)$. These properties characterize weak components on directed input.

At `18a6b16121` the [four banks](lean/MathProofs/DyadicRank/MomentLinkStore.lean) hold tags, heads, links and sizes at width $h$. Only the last losing link needs redirection. The sweep agrees with the lists and uses at most $2he$ columns for size comparisons and additions. [Transmission](lean/MathProofs/DyadicRank/MomentLinkSend.lean) stamps and samples the full $4nh$-bit snapshot, decodes all four banks and returns the reloaded tags for $24nh$ operations. The indexed updates themselves still use logical storage.

**Counters and scoring, Sections 335–337.** For the original mixed plan collect records and distinct outdegrees by name into $I_i,E_i$. The [grouped additions](lean/MathProofs/DyadicRank/MomentScatterRun.lean) at `9986b49c62` maintain the equality of each word plus pending contributions with its final total. At `5ff53fca2c` both [columns](lean/MathProofs/DyadicRank/MomentDensityPanel.lean) use the same $nb$ cells for $b=2+3h$. Together they take $2nb$ adder columns and $12nb$ transfer operations. For $0\le j\le h$, [multiplication and carry comparison](lean/MathProofs/DyadicRank/MomentDensityWord.lean) set $f_j(x)=[3\cdot 2^j E_{\nu(x)}<I_{\nu(x)}]$ using $2b(h+2)+b$ columns per vertex. Both part inputs retain all row positions and the original order.

Let $B=n+1+e$ and $L$ be the least of the original records, filtered open volume, original mixed volume, filtered walks and filtered keyed mass. The [survey](lean/MathProofs/DyadicRank/MomentScoutRead.lean) at `fe3b658abb` reads the resident stack and obtains $L$ without expanding the winning solver. At `fa2e335294` the [loop](lean/MathProofs/DyadicRank/MomentTrialLoop.lean) starts with $L(N)$, transfers each $n$-bit colouring and tests closure and liveness. For two live closed sides $P_j,R_j$ the bid is $n+1+L(P_j)+L(R_j)$. Otherwise it remeasures $L(N)$. Removing $B$ keeps raw repetitions out of the comparison words. Strict improvement selects the earliest minimum. Adding $B$ back gives $Z\le Z_5(N)$, with the original request on equality. This compares coefficients only.

**Tape and charge, Section 338.** At `d762b99d43`, take loopless support, $p>0$ and signed inputs bounded by $M\ge1$. A probe for the $Y$ answer bits refuses at length $v<Y$ for $3v+1$ operations. On a fit it costs $3Y+1$. The snapshot, each grouped column, each switch column and every survey stack fit individually in $Y$. Each stage passes on its changed tape. The selected route uses $C=C_5(N)$ or $C=\max(C_5(P),Y+C_5(R))$. The [writer](lean/MathProofs/DyadicRank/MomentDensityRun.lean) succeeds exactly when $C$ fits, gives the signed pins and preserves the suffix from $C$. Later refusals can change the prefix.

For $k=2+p$ the [fixed costs](lean/MathProofs/DyadicRank/MomentDensityPrice.lean) of setup and surveys use a separate rate $\rho_0$ on $B$. With $\rho=\rho_0+\rho_5+\rho_{\rm merge}$ the two estimates give

$$
 \mathrm{charge}+C\le B\rho_0+Z\rho_5+15Y+kn\le Z\rho .
$$

The solver rate appears once. Staged values, dictionaries, indexing, temporary storage, arithmetic, formula construction, wiring and control still require a full physical implementation and cost proof.

**Comparison and ranks, Sections 339–340.** Call $g$ eligible at $d$ if it is closed and each name $i$ on its zero side satisfies $I_i\le3dE_i$. Write $T$ for its padded one side. At the same threshold the computed first side contains every eligible first side. The [residual equivalences](lean/MathProofs/DyadicRank/MomentDensityOptimal.lean) at `5c6d87cccf` minimize the residual sibling rank bound and residual score separately. At `c37e43894e` the [first writer](lean/MathProofs/DyadicRank/MomentDensityCount.lean) pays at most $3dE(P_j)$ records at $d=2^j$. At `2839101c9f` [rounding](lean/MathProofs/DyadicRank/MomentDensityBound.lean) gives, for every integer $d\ge1$ and eligible witness,

$$
 Z\le 2(n+1)+e+6dE+L(T).
$$

On symmetric support, at most $d$ full open rows among the neighbours of each first-side vertex suffice. At `141a0cd29f` take $r\ge1$, $p\ge3$, $T_r=\lceil r^{p-\lfloor p/2\rfloor/5}\rceil$, $Q_r=er+(n+1)T_r$. A threshold $d\le cr$ and residual cover of cost at most $c'Q_r$ with multiplier six give $(2+6c+c')Q_r\rho$. In [two_ranks](lean/MathProofs/DyadicRank/MomentDensityLocal.lean) assume neighbourhood rank at most $r$ and VC dimension at most one on the first side, and sibling rank at most $\ell$ on $T$ with $(6(2^\ell-1)+1)^{k(k+1)/2-1}\le T_r$. Then $d=r+1\le2r$, the cover costs at most $2Q_r$ and the joint bound is $16Q_r\rho$. Neither the ranks nor the colouring need be supplied to the writer.

**Examples and scope, Sections 341–342.** Checkpoint `be39b738fb` allows complete multipartite components with at most $d+1$ parts in any order. For the three-part example of Section 331 the [quarter bounds](lean/MathProofs/DyadicRank/MomentDensityThree.lean) give $Z\le er$ at $r\ge471$ or $r\ge27$ with unchanged filtering on the witness residual. With the prior obstruction and count hypotheses, $rZ$ is below the previous request before rate factors.

At `64edc3e520` a [universal vertex](lean/MathProofs/DyadicRank/MomentDensityHub.lean) forces constant closed colourings. The selected coefficient and request then equal those of the original writer. In the written example, making one vertex of a small part universal increases the largest sibling rank to $R=r+1$. For powers of two $r\ge2^{33}$ the keyed mass lies between $16nr^5$ and $5^{14}nr^5$ while $RQ_R\le15nr^5$. The [gap statement](lean/MathProofs/DyadicRank/MomentDensityGap.lean) takes explicit connectedness and count assumptions. It puts the request above $RQ_R$ and the charge above it after the outer probe fits. Both graph constructions and the passage to the numerical hypotheses are written. The limitation applies to this writer.

### Tranche 89 handoff

The last Lean source checkpoint `5c6d87cccfbc809c8b3253a11481b7db7651af11` registers 36 modules and 144 theorem statements in [reproduction order](#reproduction-and-evidence). The family tree is `b1c8cb6701a31596848707fdbd60b27b4466766d`, the aggregate blob is `6229a472b9ae73217b93827fedc59cef9505eb60` and the audit blob is `6bd36ff660d45df2f84d4d1ce7970aed990c0055`. The earlier checkpoint `05684e0544` includes source inspection repairs and the rank model.

Static traversal from 1,061 aggregate imports reached 1,169 family modules. The order respects all 1,758 internal imports. The audit expects 1,170 modules including the aggregate. Its 4,645 print queries name 4,611 distinct declarations with exactly one query per new theorem. Delimiters balanced in all new modules. A whole-word scan of 1,172 Lean files including the aggregate, audit and research proof found no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` attribute.

**UNVERIFIED.** The last coordinator-confirmed build is tranche 36 at `4cd2936def4a`. Bakkie run `verify-20261227a` failed at `50ecde02b0ed`. The [tranche 73 repairs](#repairs-before-new-modules) and all later work need a fresh coordinator build on bakkie using `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true` with one build per worktree. Check both the print reports and all declarations for only `propext`, `Classical.choice` and `Quot.sound`. The missing-module negative control and kernel replay against the expected module set remain pending.

**Paper.** Checkpoints `26c956d2a6`, `fb35f1e6cc` and `b30c85b8e0` extend the [TeX](preprints/dyadic-rank/paper.tex) through Section 344, SHA-256 `df42d46b3c16879662e9c6789c2a6dcf6e0d7127e38826663dce45f0293f6b4d`. Static group, environment and delimiter checks passed for the twelve sections. Checkpoint `61074f820e` maps the proofs and commands. The unchanged 196-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration and visual inspection await the coordinator.

## Tranche 90 · Indexed component storage and one shared vertex

**PARTIAL · UNVERIFIED.** Fetched the PR branch, reset the authorized worktree to `e49fc15626807fa9f33846adb0d969eab33c7d18` and confirmed a clean start before writing. No Lean, build, install or rendering ran on xanthe. See the [proof map](lean/docs/dyadic-rank.md) and the [finite checks](#tranche-90-checks).

**Indexed access, Sections 345–346.** At `e2a8af9c92` the [field operations](lean/MathProofs/DyadicRank/MomentPackedField.lean) use the existing bit array on arbitrary old contents. At `7e8d1c52f0` four columns hold tags, heads, links and sizes. At `928af0d9eb` the [arc scan](lean/MathProofs/DyadicRank/MomentPackedScan.lean) agrees with the earlier list model. For $n$ vertices, $e$ raw entries, $h=\mathrm{bits}(n)$, $J$ joins and $m$ moves it takes $A=2Jh$ columns and $4nh+2eh+5A+2mh$ probes. The potential gives $n+m\le nh$. At `826b0e2383` the [two sums](lean/MathProofs/DyadicRank/MomentPackedTable.lean) reuse the other columns while preserving tags. Each vertex reads its current name and bin before storing the sum. Widths $h,2h,2+3h$ require $n(6h+2)$ live cells.

**Provisioning, Sections 347–348.** At `b94b98d4e1` use loopless lists, $k=2+p$, $p\ge3$, $M\ge1$ and signed weights of magnitude at most $M$. The [space calculation](lean/MathProofs/DyadicRank/MomentPackedSpace.lean) gives
$$
n(k\,\mathrm{bits}(n(n-1)^2)+1)+n(6h+2)\le Y=kn(\mathrm{bits}((nM)^k)+1).
$$
The survey stack and switches can change the first interval. The [loop](lean/MathProofs/DyadicRank/MomentPackedLoop.lean) reads the second interval from each returned tape. At `f2ee06a09d` the [address bound](lean/MathProofs/DyadicRank/MomentPackedPrice.lean) includes the end of the interval independently of the unused suffix. The [writer](lean/MathProofs/DyadicRank/MomentPackedRun.lean) charges one address, direction and data bit per probe plus arithmetic columns. It keeps the old choice and request and bounds charge plus request by $Z(\rho+\eta)$ in the notation of Sections 338 and 348.

**Conditional rank bounds, Sections 349–351.** At `c9769e3de5` the [common column argument](lean/MathProofs/DyadicRank/MomentDensityAverageCommon.lean) removes a coordinate even if the common column was absent from the selected basis. For nonempty neighbourhoods of rank at most $R$ and VC dimension at most one this gives at most $R$ distinct rows. At `36d4387dfa` allow [degree-weighted bounds](lean/MathProofs/DyadicRank/MomentDensityAverage.lean) separately in each component and charge exceptional vertices only for the excess over the cutoff. Rounding $d$ at $\mathrm{bits}(d-1)$ pays for arbitrary raw repetitions. With $1\le d\le cr$ and a residual cover at multiplier six costing at most $b'Q_r$, the coefficient is at most $(6c+b')Q_r$. Under the two rank conditions and VC assumption of Section 340, [sharp_ranks](lean/MathProofs/DyadicRank/MomentDensityAverageRank.lean) gives $6Q_r$, or $4Q_r$ at dyadic $r$. The Section 350 family with private paths is a written example.

**Sharing a vertex, Sections 352–353.** Checkpoints `3ed493ed90` and `8ef0de6171` partition [raw occurrences](lean/MathProofs/DyadicRank/MomentJoint.lean) by the colour away from a chosen vertex $u$. On arcs missing $u$ the colours must agree. For $p\ge2$ an injective assignment is valid on exactly one side whenever it is valid on the whole input. The [pin identity](lean/MathProofs/DyadicRank/MomentJointPin.lean) allows signed contributions on both sides at $u$. At `a3268a09c7` two adders per field retain the carry and correct the bias. The [pair](lean/MathProofs/DyadicRank/MomentJointPair.lean) reuses the first workspace after $Y$, samples the combined image and adds at most $22Y$ to the two budgets. The request is exactly $\max(C_5(P),Y+C_5(T))$.

**Automatic comparison, Sections 354–356.** At `588e59a256` [search](lean/MathProofs/DyadicRank/MomentJointFind.lean) for the first distinct outdegree $n-1$. On a hit run the packed test at two after removing its incidences. At `aeb4533fac` [survey](lean/MathProofs/DyadicRank/MomentJointSurvey.lean) the original and both restrictions of the original, keeping the original on a tie. At `ca06d93f30` the [route](lean/MathProofs/DyadicRank/MomentJointRun.lean) includes early and late refusals. At `bef3580740` [execute](lean/MathProofs/DyadicRank/MomentJointAuto.lean) uses the full packed search on a miss. Its coefficient never exceeds the component coefficient. Search is charged even if the tape is short. The rate $\rho_*$ includes both the survey and lookup allowances.

At `0019bff2f7` the [first-side estimate](lean/MathProofs/DyadicRank/MomentJointCount.lean) isolates the exceptional degree $D$ at cost $3D^2$. Given the unique universal row, symmetric loopless support, closure off that row, multipartite pieces of threshold two, strict residual excess and residual sibling ranks at most two, [connected](lean/MathProofs/DyadicRank/MomentJointCost.lean) gives charge plus request at most $15er\rho_*$ for $p=3$, $r\ge2^{20}$, $n\le32r^4$ and $7nr^3\le e$. The Section 342 graph counts establishing these hypotheses are written. The stronger comparison with the old request assumes the old count inequalities.

**Limitation, Section 357.** At `98a0973a6b` [two universal rows](lean/MathProofs/DyadicRank/MomentJointLimit.lean) force the original request. Given the explicit large-count hypotheses, $r\ge16$ and $e\le8nr^3$, [gap](lean/MathProofs/DyadicRank/MomentJointGap.lean) puts the demand above $(r+2)Q_{r+2}$ and the charge above it once $Y$ fits. The graph construction is written. This limits the particular selector. The unrestricted fast profile bound remains open.

### Tranche 90 handoff

Checkpoint `b5691379e2` includes source inspection changes and checks on intervening overwrites and actual discovery. The Lean checkpoint `f712372338579b2fadcaa0532f6be1f695408218` registers 52 new modules and 169 theorem statements in [reproduction order](#reproduction-and-evidence). The family tree is `a1804f43458c3a3adbe38891e4bacced1e958aaa`, the aggregate blob `304432a0fb0ad1aa1b0455bd500bcf63becf8ab1` and the audit blob `c9e55c265a9c80401fdb8c00b52d01c848cf907b`.

Static traversal from 1,113 aggregate imports reached all 1,221 family modules. The order respects 1,843 internal imports. The audit expects 1,222 modules including the aggregate. Its 4,814 print queries name 4,780 distinct declarations, with one query per new theorem. The new modules have balanced delimiters and 273 distinct explicit declarations. A whole-word scan of 1,224 Lean files including the aggregate, audit and research proof found no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` attribute.

**UNVERIFIED.** Tranche 36 at `4cd2936def4a` remains the last coordinator-confirmed build with standard axioms. Bakkie run `verify-20261227a` failed at `50ecde02b0ed`. The [tranche 73 repairs](#repairs-before-new-modules) and subsequent work need a fresh coordinator build on bakkie with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`, one build per worktree. Check the print reports and all declarations for only `propext`, `Classical.choice` and `Quot.sound`. The missing-module negative control and kernel replay against the expected module set remain pending.

**Paper.** Checkpoints `b30eca615a`, `21b2f0537b` and `d2e61a9a67` extend [TeX](preprints/dyadic-rank/paper.tex) through Section 359, SHA-256 `e60d7db4db0d847a7d107b49f85185de95f5f78c612551e3fc4b59f9b206cdfa`. Static group, environment and math delimiter checks passed for the 15 added sections. Checkpoint `dab4129199` maps the proofs and checks. The unchanged 196-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Coordinator regeneration and visual inspection remain pending.

## Tranche 91 · Shared sets, address adders and distinct degrees

**PARTIAL · UNVERIFIED.** On nibbles the PR branch was fetched and the clean successor worktree reset to `deaa56c5456331bd3712193f66edbc69c9b7dc6d` before writing. The [proof map](lean/docs/dyadic-rank.md) lists the modules and statements by section. The [finite checks](#tranche-91-checks) are independent of Lean.

**Field addresses, Sections 360–361.** Checkpoints `96e85cb60d`, `a4b5555464`, `688209c901` and `8f3b770f98` add [bounded cursors](lean/MathProofs/DyadicRank/MomentPackedAddrCursor.lean) to the previous indexed search. Let $h=\mathrm{bits}(n)$, $k=2+p$, $e$ be the raw length, $D=n+1+e$ and $A=h+\mathrm{bits}(3kh+1+6h+2)$. A field of width $w$ at vertex $i$ starts at the supplied base plus $iw$. The multiply, addition and all increments use $(2h+1+w)A\le4wA$ columns. Even the excluded end fits. The [full loop](lean/MathProofs/DyadicRank/MomentPackedAddrRun.lean) has the same reply as in Section 348 with an additional charge at most $4AD\pi$ for that section’s probe rate $\pi$. [One pass](lean/MathProofs/DyadicRank/MomentPackedAddrOnce.lean) tests just the threshold two and transmits the switches.

**Seven signed calls, Sections 362–364.** For arbitrary $S$ let $L,R$ partition its complement without any arc between them in either direction. At `59fff27738` the [path restrictions](lean/MathProofs/DyadicRank/MomentSepPaths.lean) keep exactly the two-step paths between endpoints selected by the masks. For $SS,LR,RL$ retain arcs meeting $S$. For $SL,L(S\cup L)$ keep the subgraph on $S\cup L$, and likewise on the right. Every pin is the sum of the seven contributions, even when all middles can lie in $S$. Signed weights and repeated raw entries are allowed. At `688209c901` and `8f3b770f98` the [seven writers](lean/MathProofs/DyadicRank/MomentSepSeven.lean) use $p>0$, loopless lists, $M\ge1$ and weights bounded by $M$ in magnitude. Each intermediate sum is another mask, so the original signed range suffices. The tree adds at most $132Y$ to the sum of the leaf budgets and requests at most the largest leaf request plus $3Y$ for answer length $Y$. Child requests $C_l,C_r$ give exact admission at $\max(C_l,Y+C_r)$, including the possibility of refusal after a left write.

At `74a35d4d08` the [exact comparison](lean/MathProofs/DyadicRank/MomentSepPremium.lean) counts each occurrence with zero, one or two endpoints in $S$ respectively two, five or seven times. For $a$ occurrences meeting $S$ and $c$ internal to $S$, the seven scores must save strictly more than $6(n+1)+e+3a+2c$ relative to the original score. Thus the coefficient equals $\min(U_5,U_7)$ even with the input floor. This compares coefficients before rates.

**Choosing a writer, Sections 365–366.** At `b7effde899`, `d8e921bfe1` and `36895df149` erase the incidences of $S$ and test at two. The [eight surveys](lean/MathProofs/DyadicRank/MomentSepBid.lean) use the returned tape at each step. With $B=3h+\mathrm{bits}(e)+5$, even $7(D+n^3)<2^B$. The [carry-in counts](lean/MathProofs/DyadicRank/MomentSepCounter.lean), two additions per call, six sums and final comparison use at most $(8e+23)B$ columns in addition to the surveys. Keep the original on a tie. At `bf784bdbbb` the [dispatcher](lean/MathProofs/DyadicRank/MomentSepDispatch.lean) uses the full addressed search on a miss, Section 355 for one universal row and the new comparison for two or more. In this last case Section 357 forces the previous choice to be the unsplit call. The new coefficient never exceeds the preceding one. The combined rate $\widehat\rho$ of Section 366 retains logical setup costs.

**Sufficient hypotheses, Sections 367–371.** On symmetric loopless support let $S$ consist of universal vertices. The augmented incidence graph has at most two row labels. If the erased first side has at most $b$ distinct ordinary rows, its restored input has at most $b+2$ augmented labels including padding. A separate [local count](lean/MathProofs/DyadicRank/MomentSepCostRestore.lean) adds just one neighbour label away from $S$ and pays the squared-degree penalties at $S$. At `bc3baff0cf` [two rank-one rectangles](lean/MathProofs/DyadicRank/MomentSepRank.lean) restore the other side on any pair of disjoint shores. For erased sibling rank $\ell$, depth $H$ and $F(q,p)=(6q+1)^{k(k+1)/2-1}$ the global estimate is
$$
U_7\le7D+12(n+1)+2(b+2)^2(n+1)+2\cdot2^H F(2^{\ell+2}-1,p).
$$
With $p\ge3$, $r\ge1$, and both $(b+2)^2$ and $F(2^{\ell+2}-1,p)$ at most $T_r$, [ranked](lean/MathProofs/DyadicRank/MomentSepQuota.lean) gives $25Q_r$ at the inner rate for the discovered split, where $Q_r=er+(n+1)T_r$.

At `03a5576534` use $p=3$, $n\ge1$, $r\ge2^{27}$, $e\ge7nr^3$, closure, at most $r$ complete tripartite groups on the ordinary first side, strict $I_i>6E_i$ on every true component and erased residual rank at most one. The [staircase estimate](lean/MathProofs/DyadicRank/MomentSepStair.lean) recovers the colouring and gives $U_7\le8e$ using $8\cdot43^{14}\le2^{81}$. With two universal rows the dispatcher inherits this bound. Assuming also $e\le8nr^3$ and the large-count inequalities of Section 357, [bypass](lean/MathProofs/DyadicRank/MomentSepGap.lean) selects seven and places $r^2U_7$ strictly below twice the previous request. The specialization of these hypotheses to the ordered graph family remains a written argument. The unrestricted rank-dependent fast profile bound is open.

**Distinct outdegrees, Sections 374–375.** At `bee58afa88` the [mark bank](lean/MathProofs/DyadicRank/MomentSepMarks.lean) uses $n$ temporary bits separate from the answer tape. Read each row backwards to count first marks on $h$-column adders and forwards to clear them. Two comparisons per row test equality with $n-1$. At `b1bce9293f` the [marked dispatcher](lean/MathProofs/DyadicRank/MomentSepFeed.lean) consumes the ordered hits and adds exactly $(n+3e)(h+2)+(e+2n)h$ to the previous charge even on refusal. The previous coefficient and the conditional $8e$ both work at rate $\widehat\rho+4h+6$. The scan presumes target addresses and bidirectional list access. Allocation, staging of lists, summands and masks, dictionary construction, layout parameters, remaining control and solver costs are open.

### Tranche 91 handoff

Checkpoints `dd559db340`, `74a35d4d08` and `b1bce9293f78a0ce6882f0340c165f8c3473da30` register 56 new modules and 184 theorem statements in [reproduction order](#reproduction-and-evidence). The family tree is `4ec3d44e2a26cf9ff28959d6e860aeec88d63905`, the aggregate blob `bc6f46482126ce5f83e671d57df796dc19106805` and the audit blob `982c09cc595cb714226d7984ca954a1627425b09`.

Static traversal from 1,169 direct imports reached all 1,277 family modules in an order respecting 1,925 internal imports. The audit expects 1,278 modules including the aggregate. Its 4,998 print queries cover 4,964 distinct names, with exactly one query per new theorem. The new files have balanced delimiters and 298 distinct explicit declarations. A whole-word scan of 1,280 Lean files including the aggregate, audit and original research proof found no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]` attribute.

**UNVERIFIED.** No Lean process was launched. The required nibbles cap of 24 GiB exceeds half the machine’s 32,386,536 KiB physical RAM. Available memory was also below the 28 GiB start threshold. Tranche 36 at `4cd2936def4a` remains the last coordinator-confirmed build with standard axioms. Following the failed bakkie run `verify-20261227a` at `50ecde02b0ed`, the [tranche 73 repairs](#repairs-before-new-modules) and all later additions need a fresh serial coordinator build on bakkie with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`. Check every declaration and print report for only `propext`, `Classical.choice` and `Quot.sound`. The missing-module negative control and kernel replay remain pending.

**Paper.** Checkpoints `12d7baecf1` and `1c64495ee8` extend [TeX](preprints/dyadic-rank/paper.tex) through Section 375, SHA-256 `3643d4fee408786e4a7807d7b32ef9d6e52484d825130c30c19a4aab71f3be35`. The 16 new sections passed static checks of groups, environments and math delimiters. Checkpoint `37262072ce` maps the source and scripts. The unchanged 196-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration and visual inspection await the coordinator.

## Tranche 92 · Forward row stamps and shared signed programs

**PARTIAL · UNVERIFIED.** Continued from `f207554b2bfe` on nibbles after fetching and resetting to the matching branch and PR head. The new source addresses the input scan and the profile computation separately. It gives an unconditional polynomial identity, a rank estimate for a stored arithmetic schedule and a **conditional** bound for executing a generated program. The unrestricted fast profile bound and complete physical costs remain open. No priority claim is made.

**One forward pass, Sections 376–378.** Checkpoints `11177d5eeb`, `1ae736cd08`, `eaf4d9f7ff` and `2c9152a88b` replace the two passes of Section 374 by a [delimited input reader](lean/MathProofs/DyadicRank/MomentStreamInput.lean) and [stamps](lean/MathProofs/DyadicRank/MomentStreamStamp.lean). Put $c(u)=\lceil\log_2(u+1)\rceil$, $h=c(n)$ and $A=c((n+e)h)$. A [valid image](lean/MathProofs/DyadicRank/MomentStreamImage.lean) encodes each raw target and a terminator $n$ per source. The [scan](lean/MathProofs/DyadicRank/MomentStreamScan.lean) receives $n,e$, the image and an arbitrary separate bank of at least $nh$ bits. It initializes the stamps to $n$, visits each raw target once and increments the count on a stamp mismatch. Neither row lengths nor reverse access are needed. It builds $n$ hit bits, a first index and a multiple-hit flag. With $j$ hits the exact added charge on success or refusal is
$$
nF+(n+j)(h+2)+(n+e)I+eU+2nh,\quad
F=h(A+2)+(3h+1)A,\quad I=h(A+2)+hA+A+h,\quad U=2F+3h .
$$
The [price bound](lean/MathProofs/DyadicRank/MomentStreamPrice.lean) keeps the previous coefficients including the conditional $8e$ at the enlarged rate. Valid input and raw length are hypotheses. Input encoding, allocation, fuel, header control, subsequent membership costs and the solver's logical graph access still need implementation charges.

**Stored arithmetic and one reverse sweep, Sections 379–381.** At `fd7ff153c6` the [collision recursion](lean/MathProofs/DyadicRank/StoredJetSieve.lean) passes independent rows to a [stored contraction](lean/MathProofs/DyadicRank/StoredJetLeaf.lean) with one internal row per surviving path. For loopless inputs and primes coprime to the host Gram product it agrees with literal injection sums on every dual input. Marking a site by its own weight gives precisely its [signed entry](lean/MathProofs/DyadicRank/StoredJetPins.lean). This covers zero weights and cancellation. At `b398de9401`, for $r\ge1$, $p\ge3$ and directed sibling ranks at most $r$, the [charge](lean/MathProofs/DyadicRank/StoredJetScale.lean) is bounded by $T_r(p!C_1+J_p)$, with $T_r=\lceil r^{p-\lfloor p/2\rfloor/5}\rceil$, the rank-one terminal allowance $C_1$ of Section 380 and the previous collision overhead $J_p$. At `e0f3941955` a [family of programs](lean/MathProofs/DyadicRank/StoredJetRecovery.lean) agreeing with this contraction on dual inputs yields the full signed profile from one reverse word sweep per selected prime. The allowance is an arithmetic estimate. A **uniform compiler** for these stored paths and moment products with matching length, sharing, literals and construction cost remains missing.

**Actual code length, Sections 382–384.** Checkpoint `d680a26827` [compiles equal subexpressions once](lean/MathProofs/DyadicRank/StoredDagCompile.lean). The register invariant retains each input and every available key. The exact length is the number of distinct literals and ordered binary expressions plus two for the final copy. Apply this compiler to Section 125. Write $P$ for the eligible ordered pairs, $\mathcal S$ for the distinct allowed middle sets, $m_*=\sum_{S\in\mathcal S}(1+|S|)$ and $f=$ `Tape.Formula.factor p 2`. The [upper bound](lean/MathProofs/DyadicRank/StoredDagIntersections.lean) of `fb9e7ffc75` and [lower bound](lean/MathProofs/DyadicRank/StoredDagLower.lean) of `6c6b9bd3cd` give
$$
 |P|\le\ell\le 3+3|P|+fm_* .
$$
On the [bidirected complete bipartite graph](lean/MathProofs/DyadicRank/StoredDagBipartite.lean) with parts of sizes $p,m$, all sibling ranks are at most two in every order and $e=2pm$. All $m(m-1)$ distinct ordered pairs in the second part force different endpoint keys. For $Q_r=er+(n+1)T_r$, $m\ge p+1$ and $a(4p+2T_2)<m-1$, [gap](lean/MathProofs/DyadicRank/StoredDagGap.lean) gives $aQ_2<\ell$. This obstruction concerns only this compiler. Factoring endpoint sums can change the syntax before compilation.

**Staged execution, Sections 385–388.** At `058267b0d1` and `6c6b9bd3cd` the [record machine](lean/MathProofs/DyadicRank/StoredRamStack.lean) provisions $\ell+1$ records, writes the code and stop, overwrites consumed instructions by frames, drains them and scales the adjoints. The signed recovery includes conversion, common and per-site costs, prime-bank traffic and the CRT bus. At `40c61fc76e` the [direct version](lean/MathProofs/DyadicRank/StoredRamDirect.lean) uses the unit divisor, so the pair program needs no host denominator construction. Put $u_x=\#\{y:(x,y)\in P\}$ and $v_x=\#\{S\in\mathcal S:x\in S\}$. The [aggregate condition](lean/MathProofs/DyadicRank/StoredRamAllowance.lean) $\sum_x(u_x+v_x)<Q_r$ follows, for example, from $\sum_x\max(0,u_x+v_x-r|N(x)|_{\rm raw})\le nT_r$. Under the aggregate condition the [staged charge](lean/MathProofs/DyadicRank/StoredRamQuota.lean) is at most
$$
 Q_r\bigl(F_0+(3+f)F_g+(2+p)F_s\bigr)
$$
using the [coefficients](lean/MathProofs/DyadicRank/StoredRamAffine.lean) of Section 387 at $L=Q_r(3+f)$. They retain the address and word widths and the supplied screening cost. Correctness uses no incidence test. Discovery of the pairs and sets, comparison and numbering of keys, compiler traffic, physical file layout, address conversion, allocation and remaining control are outside the measured cost. The compiler can revisit a repeated subtree during generation.

### Tranche 92 handoff

`6da1c9ea77` tightens the stream and register arguments. `40c61fc76e` completes the new Lean sources. `f6a7430ff9330b9a881373d832e8d849e13dd26f` adds the aggregate imports, print queries and [serial order](#reproduction-and-evidence). The family tree is `9277a31d9e0250b82a9d6e60c3d46954fb622878`, the aggregate blob `857df6f281b43a2d73048df719659f3d28a298fa` and the audit blob `ecd23062b9a384a9923a8de3210d9d8b9675c7de`.

Static inspection counted 46 new modules, 224 distinct explicit declarations and 111 theorem statements. The 1,215 direct imports reach all 1,323 family modules. The serial order respects all 1,989 internal imports. The audit expects 1,324 modules including the aggregate. The 5,109 print queries cover 5,075 distinct names and query every new theorem exactly once. Delimiters balanced in the new sources. A whole-word scan of 1,326 Lean files including the aggregate, audit and original research proof found no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]`.

**UNVERIFIED.** No Lean process was launched. The required nibbles cap `-M24576` exceeds half of 32,386,536 KiB physical RAM. Available memory also fell below the 28 GiB start threshold. The static counts and [bounded checks](#tranche-92-checks) cannot certify elaboration, kernel acceptance or dependencies. Tranche 36 at `4cd2936def4a` remains the last coordinator-confirmed build with standard axioms. After bakkie run `verify-20261227a` failed at `50ecde02b0ed`, the [tranche 73 repairs](#repairs-before-new-modules) and all later work still need a fresh serial coordinator build on bakkie with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`. Check every declaration and print report for only `propext`, `Classical.choice` and `Quot.sound`. The missing-module negative control and kernel replay remain pending.

**Paper.** `f640ab9c5b` extends [TeX](preprints/dyadic-rank/paper.tex) through Section 389, SHA-256 `50da4b09559650c4cad68455335628b410eff15a6bc5f76f44a044e7a586589a`. The 14 appended sections passed static checks for groups, environments and math delimiters. `21c5a0bd06` updates the [proof map](lean/docs/dyadic-rank.md) and [README](preprints/dyadic-rank/README.md). The 196-page [PDF](preprints/dyadic-rank/paper.pdf) remains at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration and visual inspection await the coordinator.

## Tranche 93 · Odd-prime programs at the dyadic rank bound

**PARTIAL · UNVERIFIED.** Started on nibbles after fetching and resetting the clean successor worktree to `6f6378b8799b3717051fc0da57ac6cdeb4c3bb5a`. The new source removes the incidence and volume conditions from the **length and staged execution** estimates at $w=14/5$. It uses a noncomputable program choice. No uniform generation time or complete physical bit-time bound follows.

**Specification, Sections 390–392.** Let $N$ be loopless lists on $n$ vertices in a supplied order of depth $d$, $e$ the raw number of entries and $r\ge1$ a bound on the rational ranks of both directed sibling cuts at every split. For $p\ge3$ write
$$
 a=\lfloor p/2\rfloor,\quad T_r=\lceil r^{p-a/5}\rceil,\quad Q_r=er+(n+1)T_r.
$$
At every odd prime $q\le2^b$ a [selected simple program](lean/MathProofs/DyadicRank/StoredFastProgram.lean) agrees with the injection polynomial on **every** dual input. The program depends on the host, arity, prime and allowance. The marks and the weights are free inputs. A [literal specification](lean/MathProofs/DyadicRank/StoredFastLiteral.lean) implies that the scaled adjoints recover the signed entries even at zeros and cancellations.

Checkpoints `b86e208b7a` and `1a3728d078` give a [relative price](lean/MathProofs/DyadicRank/StoredCutCost.lean) over a pool of literal and ordered binary keys. A priced value must have a formula using only $-1,0,1$ as literals. The extra keys for any finite family are [purchased together](lean/MathProofs/DyadicRank/StoredCutPool.lean), then used for free inside that pool. A binary field constant costs at most $4b+1$ keys. At `ad40a56a3a` and `85d18db41c` the [two halves of a weighted walk](lean/MathProofs/DyadicRank/StoredCutWalk.lean) on an oriented cut of rank $i$ append at most $2i$ terms to the inherited $k$. Only $i$ additional terms [descend](lean/MathProofs/DyadicRank/StoredCutInherit.lean) to the source child. With $h=2^p-1$ and $g=4b+1+h+3$, the two endpoint degree sums give a coordinate price $c_x=(1+\deg^+(x)+\deg^-(x))g$ with $\sum_x c_x\le(n+2e)g$.

**Elementary and conditional bounds, Sections 393–395.** Checkpoints `63dd98c71c` and `bf827b543e` use the screened host coefficients. After purchasing coordinates, [choose](lean/MathProofs/DyadicRank/StoredCutDirect.lean) between tuple expansion and direct dot products with $V(S,R)=\min(R^p,(S+1)R)$ on an interval of size $S$. The [local sum](lean/MathProofs/DyadicRank/StoredCutVolume.lean) $\lambda$ uses widths $k+2i+1$ in each direction. Put $J=(2d+12)(d+2)^p$, $D_0=4dp(d+2)g$, $f_0=1$ and $f_{j+1}=(j+1)f_j+j+4$. For $p\ge1$, [uniform](lean/MathProofs/DyadicRank/StoredCutProfile.lean) uses $Q'=er+(n+1)V(n,r)$ and coefficient $(D_0+J(4p+10)+1)f_p+2$. For $p\ge3$ the same coefficient works with $Q_r$ when $\lambda\le Q_r J$. This holds if $(n+1)r\le T_r$ or under the [coarse rank test](lean/MathProofs/DyadicRank/StoredCutCoarse.lean) of `eb107748d8`. The latter bounds both ranks by $a_0\ge1$, $a_0^p\le T_r$, only where $(S+1)(d+2)r>(d+2)^pT_r$. Section 384's bipartite family admits $4pm+(n+1)2^p$ in place of $Q'$ for every order. The padded matching test shows that the sufficient volume test can fail.

**Removing that condition, Sections 396–400.** At `70ed18161e` the [rank-48 identity](lean/MathProofs/DyadicRank/StoredFastSquareTensor.lean) lifts to the function ring after division by sixteen in the field. The [recursive square](lean/MathProofs/DyadicRank/StoredFastSquare.lean) purchases all entries in one pool with allowance $48^m\,10000(b+1)$ at side $4^m$. The [grid](lean/MathProofs/DyadicRank/StoredFastGrid.lean) shares one zero across padding and empty sums. With $R=(d+2)r$ and $D=R^a$ use the elementary bound for $S<D$, where $(S+1)R\le T_R$. Otherwise form two [moment tables](lean/MathProofs/DyadicRank/StoredFastMoment.lean) of dimensions at most $D$ by $R^{p-a}$ with grid side $D$. The split uses the original $p$ even when a collision leaves fewer than $a$ walks. The [oriented price](lean/MathProofs/DyadicRank/StoredFastRect.lean) at `62fa4a9648` is bounded by $mpR+(S+1)T_R\rho$ for total local coordinate price $m$, where
$$
 \rho=4p+10+2\left\lceil 4\cdot4^{14/5}(10000(b+1)+2)\right\rceil.
$$
At remaining depth $u$ the [tree induction](lean/MathProofs/DyadicRank/StoredFastVisit.lean) uses $k+(u+1)r+1\le R$. Since $T_R\le(d+2)^p T_r$ and $(n+2e)r\le2Q_r$, [code_bound](lean/MathProofs/DyadicRank/StoredFastBudget.lean) gives the length and scratch allowance
$$
 L=Q_r C,\qquad C=(D_0+J\rho+1)f_p+2.
$$
The program uses Section 382's final two instructions. It can avoid the mandatory pair keys of Section 384 by factoring before compilation.

**Signed execution, Sections 401–405.** Checkpoint `613463d8af` integrates the odd screened family. At `50e8901848` the [field scan](lean/MathProofs/DyadicRank/StoredFastField.lean) uses `Pivot.reduction_le` on the masked integer cut. A modular rank drop is harmless. The [final screen](lean/MathProofs/DyadicRank/StoredFastScreen.lean) excludes only two. With weights bounded by $M\ge1$, take $B=(nM)^{2+p}$, $t=\lceil\log_2(2B+1)\rceil$, $b=\lceil\log_2(\operatorname{searchLimit}(t+1))\rceil$ and $k=bt+1$. The first $t$ odd primes suffice for all $s=(2+p)n$ entries together.

At `af379c4286` the [packed machine](lean/MathProofs/DyadicRank/StoredBatchExecute.lean) transfers the staged records to a dirty bit bank, fetches each instruction and overwrites it with a frame, then reads those frames in reverse. Smaller programs use a prefix of the common space. With $c(x)=\lceil\log_2(x+1)\rceil$ take $m=L+1$, $\alpha=\lceil\log_2(s+L)\rceil$, $v=2+3\alpha+2b$, $A=c(mv)$ and $F=c(m)+v+1$. Supply $mv$ bits and a separate $bt$-bit prime bank. Let $V(A,m,v)=v(A+2)+2Ac(m)+A+vA$, $U=c(m)+V$ and $X=V+F+3U$. The [extra allowance](lean/MathProofs/DyadicRank/StoredBatchPrice.lean) per prime is $mX+U$. It retains the original logical fees.

At these widths use Section 387's $F_0,F_g,F_s$ with divisor two. Set $P_0=F_0+t(X+U)$, $P_g=F_g+tX$, $P_s=F_s$. The [affine identity](lean/MathProofs/DyadicRank/StoredFastAffine.lean) gives exact slack $t(k+3b+1)\min(s,1)+(2+p)(Q_r-n)P_s$ between the joint allowance including screening and $P_0+Q_r(CP_g+(2+p)P_s)$. At `262c19f541` [direct](lean/MathProofs/DyadicRank/StoredFastDirect.lean) bounds the marking and division search by $(t+2)$ times `Bits.oddSearchRate t`. Denote the resulting fixed charge by $P'_0$. At output offset $j$ take $h'=c(B)$, $v'=h'+1$, and $Z=V(c(j+sv'),s,v')+c(s)+v'+1$. With the destination supplied, [write_spec](lean/MathProofs/DyadicRank/StoredFastOutput.lean) returns $z+2^{h'}$ at each site of value $z$, preserves all other bits and uses at most
$$
               P'_0+Q_r\bigl(CP_g+(2+p)(P_s+Z)\bigr).
$$
The bound includes a transfer from each staged signed word. The open work includes fast field factor discovery, uniform generation and sharing of formula keys, numbering and physical staging, full register implementation, site indexing, biased word formation, input and order access, allocation, constants, wiring and remaining control. An implementation must avoid walking a large expanded formula to discover the short program.

### Tranche 93 handoff

`ee00429ac3` registered the imports, [serial order](#reproduction-and-evidence) and print queries. `b8d46021c1299dd62498c1e422b2d8952bc80fe3` includes the final induction edits. Its family tree is `ec4d078e8729971417e06f8fb9b93f4791f0ceea`, aggregate blob `01e7054cdc2c47fc2a60b58a195782fb70ea26cb` and audit blob `f02ec459a5821dec0d7c50108f551e31f40971c7`.

Static checks found 66 new family modules with 317 distinct explicit declarations and 190 theorem statements. The largest has 85 lines. The aggregate's 1,281 direct imports reach all 1,389 family modules. The serial list covers the family once and respects all 2,092 internal imports. The audit expects 1,390 modules including the aggregate. Its 5,299 queries cover 5,265 distinct names, querying each new theorem once. Delimiters balanced in all new sources. A whole-word scan of 1,392 Lean files including the aggregate, audit and research original found no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]`.

**UNVERIFIED.** No Lean process was started. The required `-M24576` cap on nibbles exceeds half the 32,386,536 KiB physical RAM and available memory was below the 28 GiB start threshold. Tranche 36 at `4cd2936def4a` remains the last coordinator-confirmed build with standard axioms. After bakkie run `verify-20261227a` failed at `50ecde02b0ed` the [tranche 73 repairs](#repairs-before-new-modules) and later work still need a fresh serial coordinator build on bakkie with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`. Check all declarations and print reports for only `propext`, `Classical.choice` and `Quot.sound`. The missing-module negative control and kernel replay are pending.

**Paper.** `eaf8b49513` extends [TeX](preprints/dyadic-rank/paper.tex) through Section 407, SHA-256 `2cf44a37c92f2a341ad848a6d3dbf4c6ed97de97db205bf53b43df67096f9d06`. The 18 new sections passed static group, environment and math delimiter checks. `363408a1be` updates the [proof map](lean/docs/dyadic-rank.md) and [README](preprints/dyadic-rank/README.md). The 196-page [PDF](preprints/dyadic-rank/paper.pdf) remains at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration and visual inspection await the coordinator.

## Tranche 94 · Uniform finite synthesis and addressed execution

**PARTIAL · UNVERIFIED.** On 2026-12-28 the successor worktree on nibbles was fetched and reset to `b144f1a26a6aeb3620835eb94f547ee38baac9d7` before edits. The new source gives an explicit finite generator, a branch that can reuse one program for all primes, and a signed bank interface. The length estimate of Section 400 transfers to the generated code. The time to find it can still be exponential. Keep PR #182 in draft.

**Cut factors, Sections 408–410.** At `567e73d66c` a [column scan](lean/MathProofs/DyadicRank/StoredPivotScan.lean) keeps a square row transform $P$. To obtain column $j$ of $PA$, sum just the columns of $P$ whose input rows contain $j$. On the first nonzero entry $v_i$ of this column save $u=P_{i,*}/v_i$ and replace $P$ by $P-vu$. The remaining matrix loses rank and the transcript identifies original rows spanning the batch. Merge the two retained sets at each parent. At `01dc587f38` one final transcript on the retained matrix $D$ gives [coordinates](lean/MathProofs/DyadicRank/StoredPivotInterpolate.lean) for every input row $w$ by successive corrections $c\gets c+(w_j-(cD)_j)u$. Both orientations in [StoredFast.visit](lean/MathProofs/DyadicRank/StoredFastVisit.lean) now use these factors, including at rank-dropping primes.

At `1216058c0e` a batch of $k$ rows and support mass $m$ costs at most $3km+4k^3$ on shared tables. Bound the batch sizes by $2r$ and the cost of the final replay by $8r^2$ per original row. With $d,e,r,Q_r,t$ as in tranche 93, [rounds_bound](lean/MathProofs/DyadicRank/StoredPivotRounds.lean) gives
$$
 6(d+2)re+((16(d+2)+8)r^2+2r)nd\quad\text{per prime},\qquad
 Q_rt[6(d+2)+(16(d+2)+10)d]\quad\text{in total}.
$$
These are unit field operations including division, zero tests, probes and cells. Building and ordering supports, physical sharing and addressing remain open. This schedule belongs to the existence argument. The generator below does not consume the pivot transcript.

**Uniform generation, Sections 411–414.** At `2c0f639894` the [sample](lean/MathProofs/DyadicRank/StoredSynthReverse.lean) of a program at $x$ is its value and unscaled input adjoints. Pairing the latter with $v$ recovers the tangent at $x+\epsilon v$. The finite [acceptance test](lean/MathProofs/DyadicRank/StoredSynthTable.lean) of `0a7e6cdb6d` checks the pairs on $q^s$ ordinary points for $s=(2+p)n$. It detects derivatives even at zero input. The [ordered reference](lean/MathProofs/DyadicRank/StoredSynthTarget.lean) of `464dbee6a1` comes from the discovered walk buckets. The emitter writes into a supplied suffix. Its length equals the pair circuit size and dominates its scratch count.

At `97fd69cacc` [generate_spec](lean/MathProofs/DyadicRank/StoredSynthGenerate.lean) needs only the lists, arity and modulus for generation. At size $i$ allow $i+1$ scratch cells and $i+2$ instructions with any destinations, overwrites and simple gates. With $u_i=s+i+1$ and $a_p=\text{Tape.Formula.factor}(p,2)+7$, put
$$
 K=1+n^2(n+1)a_p,\qquad T(s,k)=\sum_{i=0}^k[u_i(3+2u_i^2)]^{i+2}.
$$
The compiled pair formula witnesses success by $K$. Depth-first search returns the first hit at the least size $i_*$ **in this class** within $T(s,i_*)$ complete tests. The noncomputable selection of Section 400 occurs only as a competitor in the proof of the length bound at the odd primes. It supplies no data to the search.

At `1d510ea0af` [dispatch](lean/MathProofs/DyadicRank/StoredSynthDispatch.lean) first compares the reference length against $L=Q_r C$. On a fit it shares the code across primes and tests zero candidates. For $p\ge3$, if $W$ counts distinct two-step walks, the length is at most $1+2Wa_p$ and $1+2a_p\le C$. Thus $W\le Q_r$ suffices. The [logical setup](lean/MathProofs/DyadicRank/StoredSynthPrice.lean) covers discovery, three tree visits, two list operations per instruction and the fit decision. Its bound is $\max(Q_r,W)G$ with $G=15d+41+p+5(1+2a_p)+1$. At `3c7f2c2de8` the [cutoff](lean/MathProofs/DyadicRank/StoredSynthCap.lean) on a miss is $K'=\min(K,L-2)$ using natural subtraction. Since $i_*+2\le L$, stability preserves the tape and its counter. The [test count](lean/MathProofs/DyadicRank/StoredSynthCount.lean) is at most $tT(s,K')$. The [full-table schedule](lean/MathProofs/DyadicRank/StoredSynthVisits.lean) reserves at most $t(T(s,K')+1)(2^b)^s$ row evaluations across the actual prime list, including reference rows. Both counts vanish on a fit. These bounds omit storage, the cost per row and search control. Even the walk survey can be too large for the target time.

**Execution, Sections 415–418.** At `c01187f34a`, `830bd79e97` and `6d67f3367d` one [packed register file](lean/MathProofs/DyadicRank/StoredFileExecute.lean) is initialized twice. Read operands before overwriting them, then save the old adjoint before clearing and making two successive increments. All aliases are permitted. For $N=s+L$ file words let $V_f=V(c(Nb),N,b)$. The [additional file charges](lean/MathProofs/DyadicRank/StoredFilePrice.lean) fit $t(15+11L+3s)V_f$ including one read per site. At `d04406508b` [direct staging](lean/MathProofs/DyadicRank/StoredStageFeed.lean) writes the code and stop to the record bank. For actual length $l$ and record width $v$ this saves $(l+1)(I+v+1)+c(l+1)+1$ opening units with earlier initialization rate $I$. The upper bound retains this slack.

For $h=c(B)$ the shifted slot holds $x=z+B$. A [shared complement](lean/MathProofs/DyadicRank/StoredBiasWord.lean) and carry-in one give $x+(2^h-1-B)+1=z+2^h$. With $k=bt+1$ the decoder saves $s(k-h-1)$ columns before $h$ complement steps. Use endpoint rows zero and one followed by the middle roles. Divide positions by $n$ and subtract two with a carry test for $J=c(s)(c(n)+1)+c(2+p)$ columns per site. Empty profiles require no division. At `ac9544f154` a [later query](lean/MathProofs/DyadicRank/StoredBiasRead.lean) computes a row label, multiplies, adds the vertex and pays one output port.

At `7f816e924f` [run_spec](lean/MathProofs/DyadicRank/StoredSynthRun.lean) combines these operations under the assumptions of Section 405 with the extra register bank. It preserves bits outside the output window. Every role and vertex query gives the corresponding signed injection sum. Including logical setup, the charged total plus the decoder credit satisfies
$$
 \mathrm{charge}+s(k-h-1)\le D'_0+Q_rD'_1+\max(Q_r,W)G,
$$
where $D'_0=P'_0+15tV_f+h$ and $D'_1=CP_g+(2+p)P_s+(11C+3(2+p))tV_f+(2+p)(Z+J)$. The query and the candidate tests are separate. This is still a partial cost result.

### Tranche 94 handoff

`6a1c765cf4` separately replaces 905 deprecated conditional lemma references in 318 family modules with their Lean 4.35 names. No warning setting was relaxed. `f11e6a064bd42961ef83cae07bad47bc0166bbad` registers the new imports, [serial build order](#reproduction-and-evidence) and queries. The final source commit `3c7f2c2de8bb23ec1c614f244cf178fabc8e7c94` includes the shorter fallback and updates all three lists. Its family tree is `24824e2f829d45e7fee87b8d18ed91103cf82400`, aggregate blob `250d77ce0fa765c3e3d9864bd14b85f53f67da37` and audit blob `f9c92f3c05a07118ea0195d2788dc8981f98c198`.

Static checks found 63 new family modules, 264 distinct explicit declarations and 137 theorem statements. The largest new module has 77 lines. The 1,344 direct aggregate imports reach all 1,452 family modules. The serial list covers them once in order across all 2,192 internal imports. The audit expects 1,453 modules including the aggregate. Its 5,436 print queries cover 5,402 distinct names and query each new theorem once. New source delimiters balanced. The scan of 1,455 Lean files including the aggregate, audit and research original found no whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]`.

**UNVERIFIED.** No Lean process was launched. Nibbles has 32,386,536 KiB of physical RAM. The required `-M24576` exceeds the half-RAM cap and available memory was below 28 GiB. The [tranche 73 repairs](#repairs-before-new-modules) and subsequent tranches await a fresh serial build on bakkie with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`. Check every declaration and all printed dependencies for only `propext`, `Classical.choice` and `Quot.sound`, then run the missing-module negative control and full kernel replay. Tranche 36 at `4cd2936def4a` remains the last coordinator-confirmed build with standard axioms.

**Paper.** `913a56efa1`, `bd694b8160`, `fddfe4b769` and `b6ebcbabe3` update [TeX](preprints/dyadic-rank/paper.tex), the [proof map](lean/docs/dyadic-rank.md) and [README](preprints/dyadic-rank/README.md). Sections 408–420 passed static group, environment and math delimiter checks. TeX SHA-256 is `19dc19e7fbfbf04935e8567e4aacd79f6e396e4e96a896d3c1bbe0a8e54d15cc`. The 196-page [PDF](preprints/dyadic-rank/paper.pdf) remains at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration and visual inspection await the coordinator.

## Tranche 95 · Two expansion tests and a reusable source bank

**PARTIAL · UNVERIFIED.** On 2026-12-28 the successor on nibbles fetched the PR and branch, reset the requested worktree to `d2d8a525d8a4d0b81a55bcba26d856005bdde98b` and confirmed a clean start. Sections 421–430 give two uniform generators with common source programs, a guard for each and a packed path through signed readback. The fallback can still take exponential time.

**The original neighborhoods, Sections 421–424.** At `68a8919ef9` two ordered scatters and dictionaries name equal outgoing and incoming supports. Cache labels once. Write $F,G$ for the fixed vertices of the two maps. The [preflight count](lean/MathProofs/DyadicRank/StoredQuotCount.lean)
$$
 H=\sum_a |I_a\cap F|\,|O_a\cap G|
$$
counts the actual expansion before grouping by destination. It never exceeds the distinct two-step walk count. At `de6cec9c81` the [identity](lean/MathProofs/DyadicRank/StoredQuotIdentity.lean) multiplies the two endpoint class sums by a middle injection on each occupied intersection. Equal representative labels remain eligible. Subtract one return term per actual vertex. This correction needs at most $e$ reciprocal probes. At `2b3e5dd774` the [shared compiler](lean/MathProofs/DyadicRank/StoredBindProgram.lean) reserves slots $1,\ldots,2n$ for the endpoint rows and starts the body at $2n+1$. It copies the result to slot zero. At `77d772f9b9` the [generator](lean/MathProofs/DyadicRank/StoredQuotProgram.lean) has $8n$ row instructions and length at most $8n+7+(2H+e+n)a_p$, with $a_p=\mathrm{factor}(p,2)+7$. Its polynomial identity holds for every commutative ring and $p>0$ on loopless inputs.

**Second test, Sections 425–427.** At `5027902319` a [word guard](lean/MathProofs/DyadicRank/StoredQuotGuard.lean) compares the predicted count with a supplied $U\ge\max(n+1,e)$. For raw length $f$ and $w=c(n+n^3+U)$ it uses at most $2fw+n(2w^2+w)+w$ arithmetic columns in addition to the support passes. At `ffcec5a0bd` and `6fec312681` the first test covers different small sides at different vertices with cap $2Q_r$, and [disjoint bicliques](lean/MathProofs/DyadicRank/StoredQuotBipartite.lean) with cap $Q_r$. It can miss by an unbounded factor on complete loopless graphs of sibling rank one.

At `ce57b99619` add all loops for grouping only, computing the second count $H_+$ with raw length $e+n$. Keep every bucket entry. When a representative arc exists, both endpoint classes lie in the intersection. The [joint injection](lean/MathProofs/DyadicRank/StoredCoverDirect.lean) on its list masks the endpoints and enforces all distinctness constraints. Without that arc the endpoint classes and the intersection are pairwise disjoint, so the [indirect formula](lean/MathProofs/DyadicRank/StoredCoverIndirect.lean) uses shared sums. This gives the original polynomial without a return correction. At `094a9d3db1` the length is at most $8n+3+2H_+(a_p+a_{p+2})$. [Selection](lean/MathProofs/DyadicRank/StoredCoverSelect.lean) tries the first test, then the second only after a miss. One common source suffices if $\min(H,H_+)\le U$, using coefficient
$$
 C_p=\max(8+4a_p,8+2(a_p+a_{p+2})).
$$
The complete family has $H_+\le n$. At `494510e70c` the [ordered tournament](lean/MathProofs/DyadicRank/StoredOrderGap.lean) on $3m$ vertices with $m>13c$ has both counts above $cQ_1$ despite directed sibling ranks at most one. This rules out a rank bound for this pair of tests alone.

**Physical source and delivery, Sections 428–430.** At `ee51194d46`, `de6cec9c81` and `2b3e5dd774` the [writer](lean/MathProofs/DyadicRank/StoredSourceImage.lean) saves one three-bit tag and three addresses per numbered instruction, plus a stop. The [scan](lean/MathProofs/DyadicRank/StoredSourceReplay.lean) reproduces direct staging at any requested prime. At `ffcec5a0bd` a [fixed source](lean/MathProofs/DyadicRank/StoredOnceWrite.lean) costs $W_*+tR_*$ for $t$ prime calls, including one write even at zero calls. A changing family pays $t(W_*+R_*)$. Reserve $(L+1)(3+3a_*)$ bits in the third bank for $a_*=\lceil\log_2((2+p)n+L)\rceil$.

At `494510e70c`, [hit_spec](lean/MathProofs/DyadicRank/StoredCoverRun.lean) applies for positive arity with the baseline and admission bounds. Under the assumptions of Section 418, [rank_spec](lean/MathProofs/DyadicRank/StoredCoverRank.lean) uses $U=Q_r$ and $L=Q_r\max(C_p,C)$ with the prior field coefficient $C$. The schedule adds the inspection and selected emission allowance of Section 427, the source traffic and, only on a double miss, the older walk setup. [Search counts](lean/MathProofs/DyadicRank/StoredCoverSearch.lean) vanish on a hit. A double miss can still require the full reference and finite search. Execution preserves the output outside its interval and returns each signed pin at the Section 417 query price. This is a partial charge. Construction is priced in logical operations and the source ports start with supplied addresses.

### Tranche 95 handoff

`a9367fdac2b6406f26ca55cc6aa6917d48264b06` registers the [aggregate](lean/MathProofs/DyadicRank.lean), [audit](lean/DyadicRankAudit.lean) and [serial order](#reproduction-and-evidence). The family tree is `2bbf9c9d8984b355c8a2f8c6bf002488eefd0ec4`, aggregate blob `47620692b19bbc8a89a451b73cf2cd47c499df3b` and audit blob `b4324598746914dd88b65619bfd010075c3a57b5`.

Static checks counted 71 new modules, 296 distinct explicit declarations and 168 theorem statements. The largest new file has 70 lines. The 1,415 direct aggregate imports reach all 1,523 family modules. Serial order covers each once with all 2,294 internal import edges pointing to earlier modules. The audit expects 1,524 modules including the aggregate. The 5,604 print queries name 5,570 distinct declarations and include each new theorem exactly once. New source delimiters balance. A scan of 1,526 Lean files including the aggregate, audit and research original found no whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]`.

**Lean remains UNVERIFIED.** Nibbles has 32,386,536 KiB of physical RAM. The required `-M24576` exceeds the local half-RAM ceiling and the available headroom was insufficient. No Lean process was launched. Tranche 36 at `4cd2936def4a` remains the last coordinator-confirmed build with standard axioms. The [tranche 73 repairs](#repairs-before-new-modules) and subsequent sources need a fresh bakkie build at `-M49152`, the full audit with only `propext`, `Classical.choice` and `Quot.sound` permitted, and kernel replay.

**Paper.** `97d49d1e6a` extends [TeX](preprints/dyadic-rank/paper.tex) to Section 432. Static checks cover grouping, environments, math delimiters and the [proof map](lean/docs/dyadic-rank.md). TeX SHA-256 is `3492e6ae2511b068966d9a9fddc8c9cb8e28a6d213ce92744ed38f2e42314666`. The unchanged 196-page [PDF](preprints/dyadic-rank/paper.pdf) still ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration on bakkie is pending.

## Tranche 96 · Chain intervals and the cost of addressed recovery

**PARTIAL · UNVERIFIED.** On 2026-12-28 the successor on nibbles fetched PR #182 and its branch, reset the designated worktree to `c6d944a57be111b9a52c450571bfad0ec8512f3e` and confirmed a clean start. The first checkpoint was `da2f4da9e0`. The new route handles the rank-one obstruction of Section 427. A related rank-one family still escapes every guard. The combined charge includes additional physical operations and leaves the general fast compilation problem open.

**Interval reduction, Sections 433–434.** For the distinct successors $O_x$ require a strict order in which the successors of each vertex are comparable. At `da2f4da9e0` only arcs contribute for $p>0$, and the [allowed set](lean/MathProofs/DyadicRank/StoredChainLaw.lean) on $x\to y$ is $O_x\setminus(\{y\}\cup O_y)$. The closed set lies in the open one, giving a difference of two sums for any merged weight. At `576499db48` and `c78e1dc895` the [test](lean/MathProofs/DyadicRank/StoredChainGuardScan.lean) caches distinct degrees, rules out loops and picks a maximum-degree successor $a$ in each nonempty row. Scan $O_x$ against $\{a\}\cup O_a$ and compare the lengths with the carry retained. Equality of the rows is sufficient by induction on degree. Strict degree decrease on arcs and comparability make the test necessary. The [logical price](lean/MathProofs/DyadicRank/StoredChainGuard.lean) includes the census and a full pass even on refusal.

**One common program, Sections 435–437.** At `10b84fdf47` each internal collision head gets its own index with $b_0=0$, $b_{j+1}=1+(j+1)b_j$. Two rows of $b_p n$ [auxiliary cells](lean/MathProofs/DyadicRank/StoredChainTable.lean) hold open and closed sums. The [binding lemma](lean/MathProofs/DyadicRank/StoredBindProgram.lean) now permits a row length independent of $n$. The measure given by the sum of formula sizes plus one per live role starts at $3p$ and is preserved by a merge. At `588288d51b` the [compiler](lean/MathProofs/DyadicRank/StoredChainProgram.lean) works over every commutative ring. For $f\le e$ distinct arcs the code length is at most
$$
 3+2n+f(w_p+7)+b_p(2n+(2f+n)3p)
$$
with the [middle width](lean/MathProofs/DyadicRank/StoredChainLength.lean) of Section 435. The scratch count including the answer fits within that length. At $U\ge\max(n+1,e)$ use $C_p^{\rm all}=\max(C_p,3+w_p+7+b_p(2+9p))$. [Selection](lean/MathProofs/DyadicRank/StoredChainSelect.lean) first tests the chain law and then the two quotient guards. It provides length and scratch at most $UC_p^{\rm all}$ on any hit, with no field search. The [preparation reserve](lean/MathProofs/DyadicRank/StoredChainPrice.lean) counts indexed logical operations.

**Boundary of these tests, Section 438.** At `86decaebd3` the [increasing tournament](lean/MathProofs/DyadicRank/StoredChainSearch.lean) passes despite the two earlier misses. Adding $2\to0$ to the increasing arcs on $3m$ vertices preserves both directed sibling rank bounds at one. The reverse rectangle is a restricted singleton outer product. The chain law fails. Both pairs of label maps still fix every vertex, using vertex one to distinguish zero and two after completion. For $m>13c$, both expansion counts are at least $m^3>cQ_1$. For $1\le p\le m$ the concrete [walk tape](lean/MathProofs/DyadicRank/StoredChainGapWalk.lean) also has at least $m^3$ gates. [Dispatch](lean/MathProofs/DyadicRank/StoredChainGap.lean) at this fixed multiple selects the bounded search. The result gives neither a lower bound on optimal programs nor a forced miss at the varying field coefficient.

**Packed input and reconstruction, Sections 439–441.** At `54827f9c0c` the [signed reader](lean/MathProofs/DyadicRank/StoredTrafficInput.lean) uses an external sign-magnitude image. The optional [packer](lean/MathProofs/DyadicRank/StoredTrafficImage.lean) has its own price. Seeding and rescaling each load the weight. The old charge included one conversion, so the extra term is $ts(V+2F_{\rm in})$. At `0e96b3a3cc` the [in-place walk](lean/MathProofs/DyadicRank/StoredTrafficWalk.lean) leaves unread words and exterior bits intact. One meter accumulates the adjustments with no per-site history. At `874ec26dba` and `eeb30e93b8` the [collector](lean/MathProofs/DyadicRank/StoredTrafficCollect.lean) and [selector](lean/MathProofs/DyadicRank/StoredChainRank.lean) cover one image across primes or an image written at each prime. The shifted column replaces the old flat slot allowance $E=sk(2+2t)$ by $\Pi$ of Section 441 and retains the modulus and bus charges.

**Addresses and delivery, Sections 442–444.** At `8b819c5eec` and `2fcdaa5c3a` a [direct layout](lean/MathProofs/DyadicRank/StoredNumberLayout.lean) numbers all sites before scratch, with the answer at $s=(2+p)n$. The carry of a subtraction separates the two ranges. A second addition tests for the answer even at zero address width. Relabeling commutes with updates that overwrite an operand. [Unit tangents](lean/MathProofs/DyadicRank/StoredNumberAdjoint.lean) identify unscaled adjoints, including at zero inputs. The source writer pays for three labels per gate. Register initialization, reverse seeding and the adjoint reads are priced at each prime. The inner sweeps use the previous file simulation.

At `13203c017d` [hit_spec](lean/MathProofs/DyadicRank/StoredPhysicalRun.lean) assumes positive arity, the baseline, admission and the stated bank and weight hypotheses. [rank_spec](lean/MathProofs/DyadicRank/StoredPhysicalRank.lean) uses $p\ge3$, loopless input, $M\ge1$, both directed rank bounds $\rho\ge1$ and $L=Q_\rho C$, with $C$ the maximum of $C_p^{\rm all}$ and the field coefficient. Supply the signed weight image, register, frame and source banks, prime workspace, $sk$ scratch bits and the output interval. In addition to the earlier base and bias credit, Section 444 includes
$$
 S_{\rm all}(Q_\rho)+ts(V+2F_{\rm in})+\Pi+t(R_*+R_{\rm num})
$$
on the right and $E$ on the left. Add $W_*+J_*$ once on a hit, or $t(W_*+J_*)+\max(Q_\rho,W)G$ on a miss. Each signed query has its own Section 417 price and the output exterior is preserved. Candidate and table counts are separate. A miss can still build an oversized walk reference and search exponentially many candidates.

### Tranche 96 handoff

`eab8d7a82b` registers the [aggregate](lean/MathProofs/DyadicRank.lean), [audit](lean/DyadicRankAudit.lean) and [serial order](#reproduction-and-evidence). At Lean checkpoint `6876f5376bfab1809681a97ca135db1dd15d8aa1` the family tree is `b6078fdacbd341583e145a98a13b20d65cce26d3`, aggregate blob `b0a16cab63f7b4e5c09508093c6da9ca67540ccf` and audit blob `39b72862d158654a824f515b72bd83da6cdc39c8`.

Static checks count 67 new modules, 309 distinct explicit declarations and 163 theorem statements. The largest new module has 86 lines. The 1,482 direct imports reach all 1,590 family modules. The serial order lists every module once and respects all 2,382 internal import edges. The audit expects 1,591 modules including the aggregate. The 5,767 print queries cover 5,733 distinct names and include each new theorem once. Delimiters balance in the 68 edited family files. The scan of 1,593 Lean files including the aggregate, audit and research original found no whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]`.

**Lean remains UNVERIFIED.** The required `-M24576` cap exceeds half of the 32,386,536 KiB physical RAM on nibbles. Available memory also fell below that cap plus 4 GiB. No Lean build was launched. Tranche 36 at `4cd2936def4a` remains the last coordinator-confirmed standard-axiom build. The [tranche 73 repairs](#repairs-before-new-modules) and later sources need a fresh coordinator build on bakkie at `-M49152`, an audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay.

**Paper.** `0b6f148d47`, `b22cc3b00b` and `335a2bf47c` extend [TeX](preprints/dyadic-rank/paper.tex) to Section 446. Static checks cover the new groups, environments, math delimiters and [proof map](lean/docs/dyadic-rank.md) links. TeX SHA-256 is `93f9e99d5eddb9ae1011270259c55c3f0df0f4d62ffa82e373e7f62e1af460c1`. The unchanged 196-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Coordinator regeneration on bakkie is pending.

## Tranche 97 · Direct field programs and the single unmerged branch

**PARTIAL, Lean UNVERIFIED.** Resumed from the fetched PR head `8d6039021659` in the assigned worktree. The first pushed checkpoint was `65958a17a1`. The [proof map](lean/docs/dyadic-rank.md) includes all 61 new modules.

**Sections 447–453.** Given a loopless directed list input of raw length $e$ and an order of depth $d$, use one [modular strip](lean/MathProofs/DyadicRank/StoredBuildStrip.lean) per oriented sibling cut and prime $q\le2^b$. The formula generator takes no weights or rank certificates. It builds constants by doubling and adding bits. At each collision leaf, propagate the contribution through the exterior of the current interval. For a sibling factor $(u,v)$ on $s\times t$, project the first component on outgoing neighbors in $s$ and the second on incoming neighbors in $t$, each time multiplying by the surviving middle row. Both projections contribute to the cross rectangle. Only the second contributes to the child on $s$, since the first endpoint suffices to invoke the factorization there.

At inherited length $k$ and field length $f$, take $R=k+2f+1$. Bind the padded pair of tables at local addresses, including literal zeros on the unused sides. With $j$ surviving roles, $a=|s|$, $a'=|t|$ and $S=a+a'$, compare

$$
3+R^j(4+S(5+3j)) \quad\text{and}\quad 3+a(2+a'(8+j(6R+2))).
$$

The [two bodies](lean/MathProofs/DyadicRank/StoredBuildExchange.lean) agree on arbitrary auxiliary contents. [Selection](lean/MathProofs/DyadicRank/StoredBuildFees.lean) takes the lower constructor bound before emission and expands on ties. [Block emission](lean/MathProofs/DyadicRank/StoredBuildBlockRun.lean) relocates each atom, preserves the input and lower scratch and returns one scalar at the base. For $p\ge3,r\ge1$ with both directed rational sibling ranks bounded by $r$, [`ready`](lean/MathProofs/DyadicRank/StoredBuildProgram.lean) states dual semantics on every assignment, simple instructions, length and scratch at most $B_r C$. This includes characteristic two. The coefficient is specific to this generator. Write $g_0=1$, $g_{i+1}=(i+1)g_i+i+4$ and $h=3\cdot2^p-1$. Then

$$
\begin{aligned}
 B_r&=er+(n+1)\min(r^p,(n+1)r),\\
 T&=(2d+12)(d+2)^p,\\
 C&=\bigl(4(4dp(d+2)(6b+1+h+3)+T(4p+10))+1\bigr)g_p .
\end{aligned}
$$

**Sections 454–456.** For $Q_r=er+(n+1)\lceil r^{p-\lfloor p/2\rfloor/5}\rceil$ the [rank comparison](lean/MathProofs/DyadicRank/StoredBuildGapBudget.lean) gives $B_r\le Q_r\lceil r^{\lfloor p/2\rfloor/5}\rceil$. At rank one $B_1=Q_1$. [Volume and density tests](lean/MathProofs/DyadicRank/StoredBuildGapThreshold.lean) and [`admit_mass`](lean/MathProofs/DyadicRank/StoredBuildAdmission.lean) give other sufficient conditions, including the original local load at most $Q_r T$. The same code is emitted in each case.

[`cached_eq`](lean/MathProofs/DyadicRank/StoredBuildCache.lean) binds two scatters outside the prime loop and the cut functions outside the collision leaves. For $t$ screened primes, capacity $L=QC_*$ and prices $x,y,z$, [`serve_spec`](lean/MathProofs/DyadicRank/StoredBuildServe.lean) includes a separate logical bound

$$
 2P_{\rm tr}+Q_r t\bigl(P_d x+p!\,8dp(d+2)y\bigr)+tLz
$$

for sorting both directions, pivot units, full list inspections including misses and actual emitted gates. Here $P_{\rm tr}$ is `MomentTwin.transposePrice` at $n,e,c(n)$ and $P_d$ is `StoredPivot.rate` at $d$. Signed readback uses odd primes, the packed input image, workspace and capacity assumptions of Section 444, including a numbered source save per prime. In `StoredPhysical` notation the returned charge plus `paid` is bounded by `charge` with `save n p L`. The signed query cost is per addressed pin and the output exterior is preserved. Neither the three tests nor the walk reference nor candidate search occurs in this route. Indexed preparation and sharing remain logical.

**Section 457.** [`reverse_arc_delivery`](lean/MathProofs/DyadicRank/StoredBuildGap.lean) handles the family in Section 438 for $m>13c$ and $3\le p\le m$, comparing the earlier failure at $cQ_1$ with success at the new allowance. [`gap_signed`](lean/MathProofs/DyadicRank/StoredBuildGapSigned.lean) strengthens this to the **same limit** on $n=3\cdot2^k$, $k\ge64$, $p=3$, $1\le M\le2^k$. Use $b=$ `oddBits` for the actual signed radius and $L=Q_1 C(d,3,b)$. The new family fits. The chain guard rejects, both quotient counts exceed $L$, and even the walk tape is longer than $L$. This concerns the specified tests and baseline at that limit. It gives no general lower bound.

**Section 458.** [`sole`](lean/MathProofs/DyadicRank/StoredBuildSplit.lean) isolates the unique leaf choosing the free branch throughout. Replace it by zero before building its rectangles. Each surviving length satisfying $5j+\lfloor p/2\rfloor\le5p$ fits the original quota at the row price for $p$. For $3\le p\le11$ this covers every $j<p$, so [`correction_spec`](lean/MathProofs/DyadicRank/StoredBuildCorrectionCost.lean) gives $Q_r C$ for the entire correction at arbitrary rank. Run that block above the still-initial scratch of a supplied independent-role tape. Then run the tape and add the parked answer. [`reduce_free`](lean/MathProofs/DyadicRank/StoredBuildReduction.lean) and [`complete_spec`](lean/MathProofs/DyadicRank/StoredBuildReductionOutput.lean) give capacity $Q_r(C+H+1)$ and signed delivery **conditional on** a simple free-role tape with both sizes at most $Q_r H$ and dual agreement. This leaves its fast synthesis, higher-arity cases and the physical implementation costs open.

### Tranche 97 handoff

The final Lean checkpoint is `ddcaec91adfad90a754e71b3a3e2696136fd1da3`. Its family tree is `8f7c6a62db1a05880c70c57388cc94260da31a19`, [aggregate](lean/MathProofs/DyadicRank.lean) blob `2fbc94715b1c161f642e0cd377929471f8482e67` and [audit](lean/DyadicRankAudit.lean) blob `fcf0be368e90b160c2ba8519ca246dc71fe6c723`. Registration and [serial order](#reproduction-and-evidence) changes are in `61762ae3d1`, `5500a3fbb9` and `ddcaec91ad`.

Static checks count 61 new modules, 236 distinct explicit declarations and 145 theorem statements. The largest new module has 82 lines. All 61 have balanced delimiters. The 1,543 direct imports reach all 1,651 family modules. The serial order includes each once and respects all 2,480 internal imports. The audit expects 1,652 modules including the aggregate. Its 5,912 explicit print queries name 5,878 distinct declarations and include each new theorem exactly once. A scan of 1,654 Lean files including the aggregate, audit and original research file found no whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]`.

**Lean UNVERIFIED.** On nibbles the required `-M24576` cap exceeds half of 32,386,536 KiB physical RAM. Available memory was also below the cap plus 4 GiB. No Lean process was launched for this tranche. These static checks do not establish elaboration, axioms or kernel acceptance. The coordinator on bakkie still needs a fresh `-M49152` build, the audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay. The [tranche 73 repairs](#repairs-before-new-modules) remain in scope. Tranche 36 at `4cd2936def4a` remains the last coordinator-confirmed build with standard axioms.

**Paper.** `7e1e5d74c9`, `4e07b55c12`, `c773cb11db` and `045e567302` extend [TeX](preprints/dyadic-rank/paper.tex) through Section 461, SHA-256 `e44c13b760b8c1029da57cd8bcac0e375d12e0f35b6d577ab18553de8b8106c9`. The new sections passed static checks for groups, braces, math and environments. The [proof map](lean/docs/dyadic-rank.md) links each new module and the three models. The 196-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 192, unchanged at SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration on bakkie is pending.

## Tranche 98 · One independent program for every surviving length

### Repairs after the December 28 build

The coordinator reported 24 errors and zero `sorryAx` occurrences in `verify-20261228a` at `995ee9168021`, exit code 1. The handoff named eight files. The complete diagnostic log was unavailable here. The following source changes were made first, against the fetched successor head `8bcdf89671e6`. They need a fresh build to determine which errors remain.

| Reported location | Change in `56192d482d` or `1171b4923f` |
|---|---|
| [MomentLinkRun](lean/MathProofs/DyadicRank/MomentLinkRun.lean) 44–66 | Give `arcs` a key-list result and use `Sieve.Pinned.Discovery.expand` so later membership proofs have the intended declaration. |
| [StoredPivotScan](lean/MathProofs/DyadicRank/StoredPivotScan.lean) 29 | Specify `Pivot.rows` in the rank and span arguments and propagate the same choice to the basis and tree. |
| [MomentScatter](lean/MathProofs/DyadicRank/MomentScatter.lean) 40 | Rewrite the self-update and equal-index branch, then apply the existing no-overflow bound. |
| [MomentTraceVC](lean/MathProofs/DyadicRank/MomentTraceVC.lean) 74 | Apply membership congruence to the restricted sets at the selected coordinate. |
| [MomentTwinValue](lean/MathProofs/DyadicRank/MomentTwinValue.lean) 19–20 | Split on allowed membership and use both directions of the Boolean arc equivalence before evaluating the formula. |
| [ElasticBits](lean/MathProofs/DyadicRank/ElasticBits.lean) 40 | Derive `view_eq` from flag and payload loads. Reuse it for unaffected slots and [growth](lean/MathProofs/DyadicRank/ElasticGrow.lean). |
| [SegmentRun](lean/MathProofs/DyadicRank/SegmentRun.lean) 97 | Compose the entry identity with addition congruence on the incoming adjoint. |
| [ProjectionPass](lean/MathProofs/DyadicRank/ProjectionPass.lean) 49–50 | Associate the concatenated lengths to the left, then chain the four prefix bounds explicitly. |

Lean checks surrounding namespaces before `open` declarations. The later pass `96c5e10029` qualified affected uses across 74 modules, including trace rows, physical charges and walk expansion. `b50288a865` uses Lean 4.35's current conditional lemmas in the twin and traffic proofs. The older [tranche 73 repairs](#repairs-before-new-modules) also remain in the build scope.

### Reduction and scope

**Sections 462–463.** For a nonempty loopless directed host, concatenate two copies of the order on disjoint labels. Keep the raw lists and join one extra vertex in both directions to the entire old half. Every other extra vertex is isolated. The root blocks have rank one. The subtrees retain the original blocks and zero blocks respectively. With $r\ge1$, $p\ge3$, $k=\lfloor p/2\rfloor$, $T(r)=\lceil r^{p-k/5}\rceil$ and $Q=er+(n+1)T(r)$, the new quota is $(e+2n)r+(2n+1)T(r)\le4Q$. At each collision leaf extend both endpoints and the surviving rows by zero. For each vacant role use the same unit row at the extra vertex. The independent sum allows repetition, so each of these rows contributes one even if the original allowed set was empty. This works for zero through $p$ survivors over a commutative ring. The empty host uses a constant zero tape.

**Sections 464–465.** Supply one simple tape for distinct endpoints and independent middles per screened odd prime on the enlarged host. Require correctness on all dual inputs with zero scratch and bound both instruction length and scratch by $L=Q'H$. The caller reloads the entire private file before every invocation. Input overwrites inside the call are allowed. The signed sieve uses the same code at each leaf with different input formulas. Put $h=3\cdot2^p-1$, $g_0=1$ and $g_{j+1}=(j+1)g_j+j+4$. The [transferred bound](lean/MathProofs/DyadicRank/StoredPadBudget.lean) is $QC$ with $C=((2(2+p)+4H)(h+2)+4H+h+3)g_p$. The [delivery statement](lean/MathProofs/DyadicRank/StoredPadOutput.lean) retains the original radius, weights, readback sites and bank hypotheses. The [witness](lean/MathProofs/DyadicRank/StoredPadSupply.lean) selects a short program by classical choice from a single visit of the field construction. Its selection time is unbounded here.

**Sections 466–469.** The Python construction emits numbered gates for projections shared down each branch and a separate product of moments per shore. It compares the total shore size with $R^k$ at the actual list width $R$. The smaller case emits direct endpoint products. Otherwise it splits at $R^k$ and pads tiles to a power of four for the rank-48 identity. The paper derives a length and scratch bound of $Q$ times a polynomial in depth and bit width for fixed $p$. The numbered construction and its analysis are written only. The Lean reduction takes a supplier as an input. The Python checks use a flat signed accumulator. They do not execute Lean code.

### Tranche 98 handoff

**Lean UNVERIFIED.** The final Lean checkpoint is `c6a7fee0ebae3d9ec46f5b412ba4fedbfcf77152`. Its family tree is `7a5382911c70145f32f7f7b001de569333919889`, [aggregate](lean/MathProofs/DyadicRank.lean) blob `61143e82e212eb8f7fa212daf2fa05ab44db4214` and [audit](lean/DyadicRankAudit.lean) blob `33dbef22da2a1e045665df51156a080b54dae8fe`. The program and proofs are in `b1ecd99e66`, `f3f25e5b69`, `09d81d811e`, `7215c271f8`, `dac4b62585`, `142886c92b` and `c6a7fee0eb`. Registration and the [serial order](#reproduction-and-evidence) are in `cc4214e1bb`.

There are 22 new modules, 94 explicit declarations in them and 58 theorem statements, plus `Elastic.view_eq` in the repair. The largest new module has 82 lines. The 1,565 direct imports reach all 1,673 family modules. The serial list includes each once and respects all 2,515 internal edges. The audit expects 1,674 modules including the aggregate. Its 5,971 explicit print queries cover 5,937 distinct names, including each of the 59 additions once. A static scan of 1,676 Lean files including the aggregate, audit and original research file found balanced delimiters and no whole-word `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom` or `@[csimp]`.

On nibbles the required `-M24576` exceeds half of 32,386,536 KiB physical memory. Available memory was also below the cap plus 4 GiB. No Lean job ran here. The coordinator on bakkie still needs a fresh serial build with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`, a successful audit with only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay. Reconcile the full set of 24 earlier diagnostics against the new log. The previous zero `sorryAx` count cannot establish acceptance after a failed build.

**Paper.** `36bb1d550b` and `4ac026a527` extend [TeX](preprints/dyadic-rank/paper.tex) through Section 469, SHA-256 `a53ebd0b640e943a3f77962930d96167bcc3b04264501735e38d9918fa9b3f7e`. The [proof map](lean/docs/dyadic-rank.md) links all new modules and both checkers. The 196-page [PDF](preprints/dyadic-rank/paper.pdf) still ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Coordinator regeneration on bakkie is pending.

## Tranche 99 · Numbered independent programs from the field cuts

### Repairs before the construction

The fetched PR head was `e06afef1d795`. The existing worktree was reset to it and checked clean before editing. The [tranche 98 diagnostic table](#repairs-after-the-december-28-build) records eight locations from the failed coordinator build `verify-20261228a` on `995ee9168021`. Those changes are present. The full list of 24 errors was unavailable on nibbles. The number still outstanding is unknown.

The first two pushes address additional possible namespace collisions in 19 pre-existing modules. `0ced014a45` qualifies the slab operations in the compact and flat storage proofs and the two-step walk in [StoredFastTree](lean/MathProofs/DyadicRank/StoredFastTree.lean). `4c3dbdc1b3` identifies the intended `Neighbor.initial`, `MomentKey.decode`, `MomentTail.charge`, `Arena.entries`, `Linked.visit` and `Template.middle`. These are source repairs identified by inspection. Only a new build can establish the remaining diagnostics.

### Construction and scope

**Sections 470–472.** A [numbered net](lean/MathProofs/DyadicRank/StoredNetCore.lean) reads arbitrary repeated live addresses. Its emitter takes a suffix, preserves the sites and earlier scratch, and assigns consecutive results within the sum of the formula sizes. The [rank-48 batch](lean/MathProofs/DyadicRank/StoredNetSquare.lean) uses mixed-radix ports, canonical field numerals and a recursive product on 48 times the batch size. The [grid](lean/MathProofs/DyadicRank/StoredNetGrid.lean) includes copies, zero lanes and summation. At padded width $R$ choose [direct evaluation](lean/MathProofs/DyadicRank/StoredNetBody.lean) when $S<R^{\lfloor p/2\rfloor}$ for combined shore size $S$. The same bank of projected columns serves the direct branch or the two [moment tables](lean/MathProofs/DyadicRank/StoredNetMoment.lean). The source compares the results over dual numbers for all assignments, charging even zero mixture terms.

**Section 473.** For loopless directed lists in a given order, let $n$ be the vertex count, $e$ the raw entry count including repetitions, $h$ the dyadic depth and $r\ge1$ the bound on both rational sibling ranks. Use $p\ge3$, $q$ an odd prime and $q\le 2^b$. Put $Q=er+(n+1)\lceil r^{p-\lfloor p/2\rfloor/5}\rceil$. The [builder](lean/MathProofs/DyadicRank/StoredNetCache.lean) takes the arity, width, order, lists and prime. It obtains the local strips in the field. The rank cap is used only in the estimate. [StoredNet.supplies](lean/MathProofs/DyadicRank/StoredNetSupply.lean) gives the proposed length and scratch cap $QH(h)$ with $H(h)=20\,\mathrm{StoredFast.factor}(h,p,b)+2$. It supplies the independent tape required in Section 465 without choosing a witness program or searching candidate tapes.

**Sections 474–475.** On the doubled host the private program has limit $L=4QH(h+1)$. The [shared relocation](lean/MathProofs/DyadicRank/StoredNetLink.lean) increments a computed label with carry and reserves $(3L+1)2\lambda$ for all operands, destinations and the answer address. Here $\lambda$ is `StoredPhysical.label (n+n) p L`. The [recursive builder](lean/MathProofs/DyadicRank/StoredNetShiftBuild.lean) keeps left summands in place and applies at most $2p$ nonzero shift passes per final instruction. With $Z=Q\,\mathrm{StoredPad.coefficient}(p,H(h+1))$, the further reserve is $6pZ(1+\lceil\log_2 Z\rceil)$. The caller still pays for every initializer and every instruction copy. Order zero takes the direct zero program.

[StoredNet.deliver](lean/MathProofs/DyadicRank/StoredNetOutput.lean) uses a supplied packed weight image and sufficient banks. It combines signed queries at the original radius with the physical delivery account and a separate [preparation schedule](lean/MathProofs/DyadicRank/StoredNetSchedule.lean). The latter uses arbitrary nonnegative prices for logical pivot operations, neighbor inspections and emitted instructions. The generator is specified using noncomputable Lean definitions. Physical graph and order access, pivot work, layout, construction of intermediate tables, allocation, sharing, copying, remaining addresses and control still need a joint time bound. This handles the specific rank-48 arithmetic exponent in source. Other multiplication exponents and the unrestricted bit-time claim remain open.

### Tranche 99 handoff

**PARTIAL · Lean UNVERIFIED.** The Lean checkpoint is `d3b79f5709fd894275686ec0363b877d864cfaf3`. The family tree is `09b197ce744ec9dbc0a018b37a1bb70e8cc863d4`, the [aggregate](lean/MathProofs/DyadicRank.lean) blob is `9d0a410b530405e0e3b33297a0660411d08b5af1` and the [audit](lean/DyadicRankAudit.lean) blob is `225e35bc1136671bc53335760546b536be2168a1`. Use the [serial order](#reproduction-and-evidence) in this revision.

Static checks counted 49 new modules, 208 explicit declarations including instances and 108 theorem statements. The largest new file has 63 lines. The 1,614 direct imports reach all 1,722 family modules. The serial order lists each exactly once, respecting 2,584 internal imports. The audit expects 1,723 modules with the aggregate. Its 6,079 print queries cover 6,045 distinct names including all 108 new theorems. A delimiter scan and whole-word exclusions for `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `axiom` and `extern` passed on 1,725 files including the aggregate, audit and research source. These checks do not establish elaboration or axiom use.

Nibbles reported 32,386,536 KiB physical memory. The prescribed `-M24576` exceeds half that memory, and available memory also fell below the cap plus 4 GiB. No Lean job ran here. The coordinator on bakkie still needs a fresh serial build with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`, a successful exhaustive axiom audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and direct kernel replay including the negative control. Tranche 36 remains the last coordinator-confirmed build. Keep PR #182 in draft.

**Paper.** `408e8a8d0a` and `4088fdede4` add Sections 470–477 to [TeX](preprints/dyadic-rank/paper.tex), SHA-256 `b3e09055355ddea96c726f4827722058baf22906eb1d2b351ff8becbf609a533`. The [proof map](lean/docs/dyadic-rank.md) links all 49 new modules and the three new tests. The unchanged 196-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. PDF regeneration is pending the coordinator on bakkie.

## Tranche 100 · Sparse word pivots from routed lists

### Source repairs and scope

The existing worktree was fetched and reset to PR #182 head `9fc2c9dd6fae` and confirmed clean before writing. The [eight diagnostic locations](#repairs-after-the-december-28-build) identified from the older failed run already had source changes. The complete 24-error log was unavailable on nibbles. No count of resolved errors can be inferred.

The first three pushes address related risks by inspection. `b7bcbdbbb6` selects `Batch.bits` consistently with `height_digits` in [MomentOrbitBill](lean/MathProofs/DyadicRank/MomentOrbitBill.lean) and [MomentOrbitVerifyGate](lean/MathProofs/DyadicRank/MomentOrbitVerifyGate.lean). `892a4dfc44` transports membership along the row equality in [MomentDensityAverageCommon](lean/MathProofs/DyadicRank/MomentDensityAverageCommon.lean). `26594f7424` disambiguates the two writer merges in [MomentSepStore](lean/MathProofs/DyadicRank/MomentSepStore.lean) and [MomentDuo](lean/MathProofs/DyadicRank/MomentDuo.lean). All five files still need strict elaboration.

### From the directed panels to the signed caller

* **Sections 478–479.** `f98b1c2157`, `c5bede1f3b` and `f858ce3279` give [residue-word elimination](lean/MathProofs/DyadicRank/StoredWordScan.lean) and [coefficient replay](lean/MathProofs/DyadicRank/StoredWordProject.lean). At a prime $q\le2^b$ put $F=4(b+1)b$, $A=2(b+1)$ and $U=2bF+F+A$. Add just the hit columns of the current transform, stop at the first nonzero word and share a reciprocal on success. Retain original row IDs. A final transcript of length $\ell$ on $k$ retained rows costs one more scan. The arithmetic to project $m$ sources uses $m\ell(2k(F+A)+A)$ columns. The resulting [ordered numeral banks](lean/MathProofs/DyadicRank/StoredWordFactors.lean) agree with the field specification even after rank loss. `a6c8a225fd` and `5d4e17027d` pass the arithmetic through both cut directions, the prime list and the all-arity caller.
* **Sections 480–481.** `3c33088e2e`, `68ab393e42` and `865fc2f0be` replace the sorted support union as an input to the scan by [successive head comparisons](lean/MathProofs/DyadicRank/StoredWordMerge.lean). `c42b3a8733` advances the [local offsets](lean/MathProofs/DyadicRank/StoredWordWalk.lean) with the final carry retained. Write $H$ for the bit width of a host identifier. Each active column with $a$ hits uses at most $2dH+aH$ columns in a pool of size $d$. Since $d\ge1$ there, the combined charge fits $H$ per logical scan unit. The proof also covers zero width.
* **Sections 482–483.** `6c40cfbddd`, `7c82b84cb8`, `0113b895de` and `bcad7cbf06` connect [one routed directory](lean/MathProofs/DyadicRank/StoredWordPanelSupply.lean) to the numbered generator. The prepared rows are sorted and duplicate-free. The packer preserves this order when masking. Each opening costs one path and each binary probe costs two. [The sum across fields](lean/MathProofs/DyadicRank/StoredWordPass.lean) uses the actual pool sizes for each prime. The [preparation bound](lean/MathProofs/DyadicRank/StoredWordSetup.lean) adds one route at doubled order $2n$ and raw length $e+2n$ to Section 475, replacing its pivot unit price by $2(H+1)+H+U$ at that order. The empty case skips the route. [StoredStream.deliver](lean/MathProofs/DyadicRank/StoredWordDelivery.lean) supplies this builder for $p\ge3$. It assumes a loopless directed input, the sibling rank bound, a packed signed weight image and adequate banks. It keeps the original radius and the separate physical delivery charge.
* **Section 486.** `09a92cc632` uses the two panel directories as projection masks. A [slot is present](lean/MathProofs/DyadicRank/StoredWordMask.lean) at each source vertex, even when the row has no crossing neighbors. The [ordered projections](lean/MathProofs/DyadicRank/StoredWordStencil.lean) therefore agree for incoming and outgoing lists. The [inspection recurrence](lean/MathProofs/DyadicRank/StoredWordInspection.lean) reserves a path of $H+1$ nodes for every entry and header. [Summing over primes](lean/MathProofs/DyadicRank/StoredWordFilters.lean) specializes the inspection price in Section 483.

The source uses noncomputable lists, finite sets and indexing. One shared route and shared intermediate results describe a schedule. Reading a list at a local offset still needs a base address, a length check and memory access. Logical trie nodes still need layout and addressing. The emission price is still a parameter. Input, order, enumeration, storage, sharing, copies, wiring, allocation, generation control and exponents beyond the rank-48 construction remain open.

### Tranche 100 handoff

**PARTIAL · Lean UNVERIFIED.** The Lean checkpoint is `09a92cc632b6155b468c5d167e342e18658d933a`. Its family tree is `45878a65a76180596adfedcbde166bffa3700031`, [aggregate](lean/MathProofs/DyadicRank.lean) blob `aa4fe61ef4ab4b939cb673d3311ab30b07a9f034` and [audit](lean/DyadicRankAudit.lean) blob `5aaa57da52c0f3d62061bcee44cdf66e990168a5`. The [serial order](#reproduction-and-evidence) includes every new dependency.

The static checks count 43 new modules with 179 declarations including 94 theorem statements. The largest new file has 60 lines. All 1,765 family modules are reachable from 1,657 direct imports. The serial order lists each exactly once and respects the 2,654 internal imports. The audit expects 1,766 modules including the aggregate and has 6,173 print queries on 6,139 distinct names. Every new theorem has one query. Delimiter scanning and whole-word exclusions for `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `axiom` and `extern` and a check for `csimp` attributes passed across 1,768 files including the aggregate, audit and research source. These checks cannot establish elaboration or axiom use.

Nibbles has 32,386,536 KiB of physical memory. The required `-M24576` exceeds half of that, and available memory was also below the cap plus 4 GiB. No Lean build was launched. The coordinator on bakkie still needs a fresh serial build with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`, an exhaustive audit allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay with the negative control. Keep PR #182 in draft.

**Paper.** `38ea43dfd6` and `9e789f707e` add Sections 478–486 to [TeX](preprints/dyadic-rank/paper.tex), SHA-256 `1d4b9e7be38c67409e57312aca3cbb14b6196e937983bd640009815fad91ba4a`. The [proof map](lean/docs/dyadic-rank.md) links all 43 modules and four tests. The unchanged 196-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. Regeneration remains pending on bakkie.

## Tranche 101 · Addressed support rows

### Source review of the failed build

Fetched both PR #182 and its branch, reset this worktree to their common head `5b081b905ea3` and confirmed a clean status. Compared the [eight named sites](#repairs-after-the-december-28-build) against `995ee9168021` and their definitions. The link scan uses the directed key expansion and the pivot span uses the submatrix of chosen rows. The scatter uses the adder's no-overflow bound. The trace uses membership congruence and the twin formula uses both implications of the arc test. The segment proof transports only the incoming summand. The elastic view uses the two separate loads. In the projection pass the two child calls need bounds on their ends, while the two rectangle calls need strict bounds on their starts. The prefix inequalities supply those arguments.

**PARTIAL · UNVERIFIED.** These changes were already present. Neither the full list of 24 diagnostics nor a successful rebuild was available here. Nibbles has 32,386,536 KiB of RAM. The required `-M24576` exceeds its half-RAM limit. A fresh coordinator build, audit and kernel replay remain pending on bakkie.

**Addressed rows.** `2d378d1ec2`, `4e43046e27` and `b7d7b24a46` add [terminated key writes](lean/MathProofs/DyadicRank/StoredHeadWrite.lean), consecutive placement, absolute reads and the [packet comparison](lean/MathProofs/DyadicRank/StoredHeadPackets.lean). With $d$ candidates and $a$ active columns both staging and polling use at most $(a+1)d$ words. This includes repeated stop reads and the possible final unsuccessful poll. The field fee covers this number even at $a=0$. For order $N$, raw length $E$ and $\ell(x)=\lceil\log_2(x+1)\rceil$, the [pool bound](lean/MathProofs/DyadicRank/StoredHeadSpace.lean) is $S=(E+N)\ell(N)$ bits.

**Use in the builder.** `a5cfab08e1`, `d08a61961a` and `487a004cf8` connect the addressed batches to the two directed pivot trees, final coefficient replay and the signed family. [Series](lean/MathProofs/DyadicRank/StoredHeadSeries.lean) passes the modified row slice through successive pools of different sizes. The [charge per cut](lean/MathProofs/DyadicRank/StoredHeadCut.lean) also reads the retained basis on the resulting bank. The pure generator can start any scan from an adequate dirty bank. The accounting uses the reference plan for the sequence of pools. It retains the routed path charges and word arithmetic.

**Choice and storage.** `6d86e21733`, `487a004cf8` and `0cefe8d2fd` add the word decision, its price and a model. [Each rectangle](lean/MathProofs/DyadicRank/StoredHeadRectangle.lean) uses a strict comparison with a bounded power. The first addition supplies the child count. [The compiler](lean/MathProofs/DyadicRank/StoredHeadCompile.lean) preserves the numbered program and accumulates both decisions at every split. `e8cd1f31f2` adds a second slice of $N\ell(2^{\ell(S)})$ bits. [Saving and reloading pointers](lean/MathProofs/DyadicRank/StoredHeadPolls.lean) has an exact cost even at insufficient fuel. At full fuel this round trip occurs $\min(N,a+1)$ times. The zero array used in the definition can be [replaced by any adequate scratch](lean/MathProofs/DyadicRank/StoredHeadScratch.lean) with identical results and charges.

**Signed schedule.** [StoredHead.deliver](lean/MathProofs/DyadicRank/StoredHeadDelivery.lean) assumes a loopless ordered host with the sibling rank bound, $p\ge3$, a packed signed image, a row slice for the doubled host and sufficient caller banks. It retains the answer-bank bound. The [preparation budget](lean/MathProofs/DyadicRank/StoredHeadGeneration.lean) substitutes the row and pointer prices into Section 483 and adds the selector cost once per generated program. Neither the free emission price nor physical access to temporary vectors, tries, original lists and order has been discharged. Allocation, hit enumeration, shared table construction, wiring, remaining control, other matrix exponents and unrestricted bit time remain open.

### Tranche 101 handoff

**PARTIAL · Lean UNVERIFIED.** The Lean checkpoint is `e8cd1f31f257dbb66663f360720359f70b50c54e`. Its family tree is `23a22940ae65ee0f58b2c5b1752769f7afefc996`, [aggregate](lean/MathProofs/DyadicRank.lean) blob `c20656e7f1b01845d963ade7a4d66f9a5a2039f4` and [audit](lean/DyadicRankAudit.lean) blob `f3dbbceab25dc076e005ddd0d916034a6d00924c`. The [serial order](#reproduction-and-evidence) includes every new module. Keep PR #182 in draft.

Static checks count 30 new modules and 104 top-level definitions and statements, including 51 theorems. The largest new file has 63 lines. All 1,795 family modules are reachable from 1,687 direct imports. The serial order contains each module once and respects 2,703 dependency edges. The audit expects 1,796 modules including the aggregate and has 6,224 print queries on 6,190 distinct names. Each new theorem has one query. Delimiters balance across 1,798 files including the aggregate, audit and research source. The source scan found no whole words `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `axiom`, `extern` or `csimp`. These are source checks only.

No Lean build ran here. Bakkie still needs a fresh serial build with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`, confirmation against the 24 diagnostics, exhaustive axiom checks allowing only `propext`, `Classical.choice` and `Quot.sound`, and kernel replay with the negative control. A clean build log and audit are necessary before changing the verification status.

**Paper.** `2fb0f8a57e` adds Sections 487–492 to [TeX](preprints/dyadic-rank/paper.tex), SHA-256 `0369de4b10df0c394fa6c6c53226415ce914ab72825637c6c1aec68820a5a198`. The [proof map](lean/docs/dyadic-rank.md) links all 30 modules and both tests. The unchanged 196-page [PDF](preprints/dyadic-rank/paper.pdf) ends at Section 192, SHA-256 `7af1b6be3e4c7a64a978d17e57ecf635a037040a5a13e0fdd442812f1b102a60`. The source passed delimiter checks. Rendering, page inspection and regeneration remain pending on bakkie.

### Tranche 101 resume on bakkie

The fetched PR branch and the clean worktree both started at `34d55034729ba333e1dc1fa883613efa317624ac`. The complete bakkie log `verify-20261228a/182.log` (SHA-256 `457d19a17586c9f10139c2c2a90a94d691b900f63a083a4dcef4bbc5b0ff48c3`) explains the coordinator count. There were 23 Lean diagnostics and a final Lake `error: build failed` line. The [eight reported locations](#repairs-after-the-december-28-build) account for every source diagnostic. Nine were in MomentLinkRun, seven in ProjectionPass (including the separate charge at line 76), two in MomentTwinValue and one each in the other five files.

The fresh build starts with an empty family output directory and the nine local package checkouts at their manifest revisions. It prioritizes the 239 modules needed for the eight targets, including the targets themselves. With warnings treated as errors, an unused simplifier argument in SegmentAdjoints blocked SegmentRun upstream. The proof of `flat_direction` now uses just the formula equation and the two induction hypotheses.

**Paper through Section 492.** Two fresh renders with Tectonic 0.17.0, the cached bundle and `SOURCE_DATE_EPOCH=1797292800` matched byte for byte. Both passed `qpdf --check`. The 496-page PDF has SHA-256 `d44d7e5ebf7b850942010bc7d5894ec31910fccc295f4cdd1c9d1a6ecc46805a`. Nested indices use six-point type in the compact sections. Transposes use an upright T. These choices use the available Latin Modern fonts. The TeX log has no overfull or underfull boxes. Pages 197, 495 and 496 were inspected.

**Fresh results, 2026-12-30.** All eight targets passed. These are `MomentLinkRun`, `StoredPivotScan`, `MomentScatter`, `MomentTraceVC`, `MomentTwinValue`, `ElasticBits`, `SegmentRun` and `ProjectionPass`. The inherited repairs covered many of the original errors. The new build still needed the explicit `Plan.key` comparison and the rewrite by `Plan.mid` in the twin proof, and reduction of the local aliases in the projection charge. The pivot basis proof now bounds the identifiers before specializing to candidate subtypes. The fixes started at `167e683e8`. The [proof map](lean/docs/dyadic-rank.md) gives the new modules in paper order.

**What the packed scan proves.** The 20 new modules culminate at `bd216f4ea` in [StoredHit.screened](lean/MathProofs/DyadicRank/StoredHitRounds.lean). For a supplied order and adjacency lists, a rational sibling rank bound $r\ge1$ and $p\ge3$, it returns the reference sequence of field strips in postorder for both directions of each cut, for exactly the screened list of primes. The [directed cut theorem](lean/MathProofs/DyadicRank/StoredHitPlan.lean) identifies the original row names and projected coefficients and proves that their product with the selected rows reconstructs the cut. The transform starts with the identity. Each successful pivot rewrites its image, including the last pivot. The sample reader follows the compacted prefix of addresses even when the preceding list was longer.

For residue width $b=\mathrm{oddBits}(2,B)$, bank offsets $c,k$ and $D=2r$, set $L=c+k+D+D^2b$ and $A=2(\mathrm{bits}(L)+1)$. Both exclusive ends fit. Given sufficient capacity, the computation reuses $4r^2b$ transform bits and $2rA$ pointer bits from arbitrary initial contents and preserves both exteriors. Let $U$ be [StoredHit.rate](lean/MathProofs/DyadicRank/StoredHitBudget.lean) at $A,b$. For $N$ rows of total support $M$, the directed charge is at most $(\lceil\log_2 N\rceil+2)(6rM+16r^2N)U$, with the ceiling taken as zero for zero rows. At host depth $h$, for $t=\mathrm{Radix.requests}(B)$ and $Q_r$ the [host quota](lean/MathProofs/DyadicRank/MomentLocalRank.lean), the combined bound is $tQ_r[6(h+2)+(16(h+2)+10)h]U$.

This prices image writes, address compaction and addressed ripple reads. It takes the order, keys, membership flags, offsets and transform values as supplied at the relevant operations. It leaves the physical trie and cache, pivot selection, division and arithmetic updates, interpolation arithmetic, allocation, strip storage and movement, instruction numbering and wiring, and the remaining control costs open. The unrestricted bit-time result is **PARTIAL**.

**Build and audit evidence.** The last code commit was `cb94e7dc23b6fe3e3541cac0147c71c5e2a1231c`. Its family tree was `613d98c1befe6233d4153e6894c3b1220a3622ba`, its umbrella blob `1054d707744a2c2e98742216531f678c168fdd6d` and its audit blob `242081278410a4d035d611e43a3dfed5e3f2493b`. One dependency-ordered build used Lean 4.35.0 with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true` and one thread per invocation. The build reused only family outputs from this run. It read the pinned package libraries under `~/projects/math/vb-packages`. For each reported success the final source hash matches the per-file log and success marker, and the log records exit zero. The separate research proof also passed and is excluded from the family counts.

| Fresh family scope | Modules | Explicit axiom queries | Declarations | Theorems | Nonstandard axioms |
|---|---:|---:|---:|---:|---:|
| Eight original targets and dependencies | 239 | 37 | 9,104 | 5,477 | 0 |
| Those eight plus 20 new targets and dependencies | 565 | 65 | 14,083 | 8,423 | 0 |
| All successful family files together | 1,079 | 65 | 21,792 | 13,116 | 0 |

Each row used the aggregate declaration loop restricted to its own imports. The only axioms found were `propext`, `Classical.choice` and `Quot.sound`. All 28 new theorem names occur once each among the explicit queries. The Lean kernel checker separately replayed each of the 28 **modules** in the first two rows' combined target list. Each log names the requested module and matches a replay marker for the final source. The nonexistent-module control failed with the expected missing-olean message. No broader kernel replay is claimed.

The static check covered 1,815 family files, the umbrella, the audit and the separate research proof. No whole-word `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or `csimp` occurred. All family files are reachable from the umbrella's 1,707 direct imports. The serial order below respects all 2,733 internal edges. The full audit source has 6,252 queries for 6,218 distinct names.

**Full branch UNVERIFIED.** The wider build stopped at seven failures. `CompactBoot` and `MomentPackedPatch` had strict linter failures. `CompactRead` and `MomentRediscoverPlan` had unresolved arithmetic goals. `MomentPackedBoot` and `SlabNested` had type mismatches. `SlabClaimFee` left a goal unsolved. This leaves 729 additional family files blocked, along with the umbrella and the complete audit. Of 196 edited family files, 195 passed. The remaining edit quotes the identifier `«seal»` in `StoredTrafficExit` and is **UNVERIFIED**. The signed caller `StoredHead.deliver` also remains **UNVERIFIED**. The last coordinator-confirmed full result remains tranche 36 at `4cd2936def4a`.

The private bakkie record is under `~/projects/math/scratch/math-formalize101-182-RfyXXp6o`. The progress log includes unsuccessful attempts before repairs. The manifests identify the final source bytes. The following SHA-256 values identify the evidence for this run.

```text
95ae482acaeb23fca38de54b662f9a426b2440885936487aca5a0534b78522ea  Snapshot.sources
81291fa40a712e33edb1f9d67d4bb3c5c97e4cefcf1c067f7b26702f09b04340  logs/Snapshot.log
d0c231ae1da5cbece74f9c98ef39fd6741c159976b5fccbd20483c9604663c03  FinalAudit.sources
3d0e72f528c06faf4acac80dd00abb350f426182bf79a53438799a250c5047b7  FinalAudit.lean
59385fcfb3d47bbad76c9c8d62c4c43e17797eae4737d587330e831460fe952b  logs/FinalAudit.log
0508593891ecd7e9c08610c077a59ed0edcb65c0dd573e7007ba311d71a51c69  passes.txt
b5ca396cad03b800228ea161381b65fcb02d62c3fe9f690050a985407d69795a  AllPassed.lean
4462ad4049cef36af902c1ab01781c2b8e4f9f890dd24f97e7476f8b4ad30a40  AllPassed.log
39ac87a4f0d9620df3728708cd0696ee424c17292038c574f9b7d6f014b1d7ab  replayed.log
addc91ab035a90bacee9e387aebf8139de0aeb4755048174b304f7bb8253c5f0  negative.log
1ef1d04786c4e8e6b6a280c68d37ec62caead65d3f01cdccd59d350116a20505  build.log
```

### Reproduce the scoped audit

Run from the repository root with a new absolute scratch directory `S` and the nine manifest-pinned, built package checkouts under `PKGS`. The following serial recipe uses only these package libraries and fresh output. The [scope generator](preprints/dyadic-rank/check_hit_scope.py) orders the imports, scans every source in the closure and extracts the declaration loop from the aggregate audit. Its optional `--snapshot` flag on all three calls restricts the check to the eight older targets.

```bash
set -euo pipefail
cd lean
out="$S/lib"
mkdir -p "$out/MathProofs/DyadicRank"
export LEAN_PATH="$out" LEAN_NUM_THREADS=1
for lib in "$PKGS"/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$lib"
done
scope=../preprints/dyadic-rank/check_hit_scope.py
python3 -B "$scope" sources > "$S/sources"
python3 -B "$scope" roots > "$S/roots"
python3 -B "$scope" audit > "$S/Scope.lean"
check_dyadic() { lean -M49152 -DElab.async=false --trust=0 -DwarningAsError=true "$@"; }
while read -r f; do
  check_dyadic -R . -o "$out/${f%.lean}.olean" "$f" > "$S/${f##*/}.log" 2>&1
done < "$S/sources"
check_dyadic "$S/Scope.lean" > "$S/scope.log" 2>&1
tail -2 "$S/scope.log"
checker="$(lean -M49152 --print-prefix)/src/lean/LeanChecker.lean"
if lean -M49152 --run "$checker" -v MathProofs.DyadicRank.DoesNotExist > "$S/negative.log" 2>&1; then
  exit 1
fi
grep -F 'Could not find any oleans for: MathProofs.DyadicRank.DoesNotExist' "$S/negative.log"
while read -r name; do
  lean -M49152 --run "$checker" -v "$name" > "$S/$name.replay" 2>&1
  grep -Fx "replaying $name" "$S/$name.replay"
done < "$S/roots"
```

### Tranche 101 resume checks

Run `python3 -B check_cut_hit_bank.py` in [the paper directory](preprints/dyadic-rank). Python 3.14.10 tested every binary rectangle up to three by four at 2, 3 and 5, then 96 seeded sparse cases through twelve rows. Both banks persist through the final pass on the retained basis. The check compares addressed sums, transcript, dense rank, reconstruction of every entry, untouched bits and the exact charge. The model prices the stated operations only.

```text
charge=831940476 columns=263055 empty=15499 images=275852 misses=105567 pivots=157488 pointers=341259 scans=118364 shorter=35677 trees=15270
```

The one-line output with trailing newline has SHA-256 `6779a3b43a59824ef23ebd949c973d730f2d3bf7af5d4379e84b39fd1ba55e96`. The two [Section 492 checks](#tranche-101-checks) also ran again. Their output hashes in order were `5626ab01bc54a4f603f330bccbaea9f61421e1ddd22ebf875cdfe76d84dd88ea` and `f56cb914f1e13c094572770e96adced4332fbf3f80f1b0da0135ec9511e60fe7`.

**Paper through Section 497.** At `000c8cab0`, two fresh runs using the [paper recipe](preprints/dyadic-rank/README.md#reproduction) produced identical 501-page, 1,457,814-byte PDFs. Both passed `qpdf --check`. No TeX warnings, missing glyphs or box diagnostics remained. The renderer printed system Fontconfig warnings. Pages 63, 271, 353, 354 and 497–501 were inspected. TeX SHA-256 `67ad6f6de46e50115db23a6bcd7c5c3b4fddc756face14d34ff18f4a8a68c5e1`, PDF SHA-256 `fb1163488650710d7107b4f60aa31fa938771daae57b116aecc9593991c2e71f`.

## Tranche 114 on nibbles

**PARTIAL.** The clean worktree started at the fetched draft PR head `e4ecce1dce17`. All three checks were queued. The [proof map](lean/docs/dyadic-rank.md) gives the 24 new modules by section.

**From grouped graph masses to signed pins.** For each selected prime, [graph_pins](lean/MathProofs/DyadicRank/StoredBitGraph.lean) assumes a legal prefix, enough cells and bits, and live answers with the specified marked tangents. The grouped assignments have distinct endpoints and may still identify different middle blocks. [Cancellation](lean/MathProofs/DyadicRank/StoredBitMixCancel.lean) eliminates repeated middle images. [Looplessness](lean/MathProofs/DyadicRank/StoredBitPattern.lean) separates the middle images from both endpoints. The resulting signed answer equals `Raw.mass` over the pinned injections. The bound on the input weights supplies the signed range.

**Concrete operations.** The [suffix](lean/MathProofs/DyadicRank/StoredBitFold.lean) emits a zero leaf and one gate per partition. The [bit array](lean/MathProofs/DyadicRank/StoredBitSlab.lean) holds literal pairs interspersed with linked records, with room for gaps. [Reverse playback](lean/MathProofs/DyadicRank/StoredBitBack.lean) allows an earlier live seed and repeated parents. The [CRT loop](lean/MathProofs/DyadicRank/StoredBitPinRun.lean) shares the modulus and inverse across the sites in a separate array of bounded words.

**Costs.** [combined_bits](lean/MathProofs/DyadicRank/StoredBitCombined.lean) prices the two record passes including literals and field allowances, screening columns, grouped batches, merge moves, scaling and signed reconstruction. The record price is at most five times the final cursor. The site loop uses at most $32(N+1)A^4$ columns and accesses in Section 611. The combined estimate assumes the cursor, site, group and input size bounds. It places no semantic condition on the supplied groups.

**Remaining work.** Generate the grouped prefix, source references and coefficients from the interleaved file, including the pivot, factor and contraction loops. Prove legality, marked values, capacity and group bounds for those same loops. Integrate the CRT array and other storage into the physical trace. Charge preparation, control, stack traffic and accesses outside the record and site passes. The unrestricted bit-time proof and the analogous compiler for the doubled host remain open.

### Tranche 114 evidence

**Source.** Lean 4.35.0 at commit `f6cf80b8fc5e75bd629848e6269d232907e62c7f`. The family tree is `804ec9dd9b92f82de90bcdb1678f10be6e371cdd`, the umbrella blob is `f581a78ba880c5e78504ad42ba0f6b0242bce0a4` and the audit blob is `b20c73f86d91a3e175624884da8a841914b8cd5f`. The nine package checkouts matched the manifest. Eight supplied library directories.

**Serial build.** The [driver](preprints/dyadic-rank/build_serial.py) ran under the shared lock with `LEAN_NUM_THREADS=1`, `-M24576 -DElab.async=false --trust=0 -DwarningAsError=true` and no other Lean process allowed at launch. The private copy shortened the resource polling interval from five seconds to a quarter second on resume. The 12 GiB lane used the existing 10.5 GiB anonymous-memory watchdog. No Lean process hit the watchdog or timed out. The minimum recorded free space was 115,611,840,512 bytes.

The [StoredBitGraph](lean/MathProofs/DyadicRank/StoredBitGraph.lean) closure contains 222 modules. This run compiled 50, including all 24 additions and the 13 modules from tranche 113. It reused 172 unchanged dependency objects from tranche 110. After repairing the intermediate failures, all 222 final exit codes were zero, with no compiler warnings or errors. Source hashes, dependency traces, log hashes, flags and object paths matched. The 24 new modules took 168.25 seconds in total and peaked at 3,331,028 KiB RSS.

**Scoped audit and replay.** The new modules account for 659 declarations and 88 named theorem queries. All 148 queries since tranche 112 matched in order. Three reported no axioms. The remainder used only `propext`, `Classical.choice` and `Quot.sound`. The declaration audit checked the whole closure. Kernel replay started with 60 external imports and no family modules, followed the exact build order and covered 8,213 declarations including all 5,087 theorems. All 226 exclusions were generated `._unsafe_rec` implementations marked `unsafe=false partial=true`. The audit took 5.15 seconds at 3,320,540 KiB peak RSS and replay took 72.76 seconds at 3,538,208 KiB.

```text
MODULES=222 DECLARATIONS=8439 THEOREMS=5087
AXIOMS=3 NONSTANDARD=0
MODULES=222 DECLARATIONS=8439 THEOREMS=5087 EXCLUDED=226 OTHER=0
```

**Family coverage.** The [tranche 112 audit](#tranche-112-on-nibbles) and its replay covered the 2,145 earlier modules. Their source and dependency hashes and retained build logs still match. The 185 modules shared with this scope had identical declaration counts. All 37 additions since that audit, comprising 1,023 declarations, were freshly compiled and included in this scoped run. The first 7,098 named queries match the earlier report with multiplicities. Together with the 148 scoped queries the current file contains 7,246 queries for 7,212 distinct names.

The serial list contains all 2,182 family sources once, with 3,316 backward import edges. The 2,074 direct umbrella imports reach every source. The full audit expects 2,183 modules including the umbrella. A scan of the family, umbrella, audit and research copy found no `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or `csimp` tokens. The earlier full object tree was unavailable. These checks combine evidence from two runs. A fresh build of the expanded umbrella, full audit and single full-family replay remain **UNVERIFIED**.

**Private records.** SHA-256 digests from `math-formalize114-182-3faNtd` on nibbles. The logs and metadata can be retained separately from the disposable build directories.

```text
7e6b61662ba9a9f815bc4beb5cc74ead046c5d71c33959365adf40fe9a9d10ca  state.json
fb0081dd81b5d0765ba44f4c24b7f9889b5d5b1896c4462b596aa8f6dbddd4cd  logs/build.log
b6fa53aba71d14fcca02b4d0179020f4023c927b39e83df6002800551fe008a1  order.txt
5f96fcf4461e9d36c31638676872aa541f3e39e5b4b445749c200187c63170bf  Audit.lean
47184b8a9a294a61487ebd0ca9ec2a64b1423ffe407342d6c118b7ed18dea0fb  audit.log
9fa5a6b88f29992f73c7e1270aa4776c49c47af09a78aa1a024f479f47fc17b0  Replay.lean
a986bb5c585d32f3cc67c7fa62216835b29767c68ef57d2c3af0a07de2678db3  replay.log
82cb9b939288b6e181056f2dddb8480ad97c03639a047e89e8fd250f6166ae77  static.log
```

**Reproduction.** Use the [tranche 113 scoped recipe](#tranche-113-verification-boundary) at the source commit above with these changes.

1. Visit `StoredBitGraph` and use it for the audit import in place of `StoredBitGrouped`. Expect 222 modules and 60 external imports.
2. Keep `#print axioms DyadicRank.StoredBit.opened_le` as the first query. Expect 148 queries and replace `modules == 2183` with `modules == 222` in the private audit.
3. Use `count == 222 && total == 8439 && thms == 5087 && other == 0` in the [replay program](#tranche-112-kernel-replay). Keep the generated-entry and skipped-theorem checks. Set `LEAN_SYSROOT` explicitly to Lean 4.35.0 and run the serial build, audit and replay in that order under the same lock and resource gates with `-M24576` on every invocation.

### Tranche 114 checks

Run each script with `python3 -B` in [the paper directory](preprints/dyadic-rank/). The five [tranche 113 checks](#tranche-113-checks) also passed again with identical script and stdout digests.

| Script | SHA-256 of script | SHA-256 of stdout |
|---|---|---|
| [check_cut_bit_packed.py](preprints/dyadic-rank/check_cut_bit_packed.py) | `0f27dc69e91b41fae1bc6089f79b8f48ef755bcf62d377b3188f7643cbbd63b2` | `04405ab03e81fa71d71b9a4e4489727a3a25ed13cbddedd8b57e91f0299d7c05` |
| [check_cut_bit_pins.py](preprints/dyadic-rank/check_cut_bit_pins.py) | `13c51977dcad0d3bef69787b7bf64d301a68f83e243778673947c0f1311658e8` | `bbb7abc68bec24bbd6eff27ca99302f0e52044a072e8fb88af85690ecbfd622d` |

Direct contractions on three graphs gave 1,877 modular pins and 81 signed pins, including 16 negative answers. The packed test compared with independent injection enumeration and detected all four injected faults. The site test used 19 cases, 135 prime rounds, 694 updates and 72 signed reads. Its 8,760,762 adder columns and 3,055 accesses matched the formulas. These tests use Python control and do not certify the fast factor loops.

**Paper.** Two fresh offline Tectonic builds with `SOURCE_DATE_EPOCH=1797292800` following the [paper recipe](preprints/dyadic-rank/README.md#reproduction) agreed byte for byte with the checked-in PDF. Sections 605–613 occupy pages 608–616. The file has 616 pages, 1,740,078 bytes and 24 embedded fonts. Both renders and the repository copy passed libqpdf. The two final logs had no box or missing-glyph diagnostics.

- [paper.tex](preprints/dyadic-rank/paper.tex) SHA-256 `76f7f29922ef1f86b72450d30ef666e8d0ae6fb8977af76d31d06dc6a87eaf04`
- [paper.pdf](preprints/dyadic-rank/paper.pdf) SHA-256 `4b50539f9255c44e9b5db4999169be9cf806c03087fae9eb6e39484d2d21a15f`

## Tranche 113 on nibbles

**PARTIAL.** Started on the clean fetched head `a8efbe4fe2ff` of draft PR 182. All three checks were queued. The [proof map](lean/docs/dyadic-rank.md) lists the thirteen additions by section. The preceding [full audit and replay](#tranche-112-on-nibbles) are for the earlier sources.

### Tranche 113 verification boundary

**Scoped build.** Lean 4.35.0 compiled all thirteen additions at `732a25f3ea698f8d1874c9c03f7f30b06f8a6969`. Family tree `6536e74c6a3a2b1ede897e06500d698b7468059f`, umbrella blob `8cebc78f667b49d2a3e12466738fa1e30cdc4100`, audit blob `a7534c2310783de9c8a562dc33b80d8d58ee9352`. The [serial driver](preprints/dyadic-rank/build_serial.py) used the shared build lock, 100 GiB disk floor, 16 GiB available-memory floor, zero other Lean processes at launch and the 10.5 GiB anonymous-memory watchdog under the 12 GiB cgroup. On resume the private driver checked availability every half second. The compiler flags were `lean -M24576 -DElab.async=false --trust=0 -DwarningAsError=true` with `LEAN_NUM_THREADS=1`. No lower compiler cap was used.

The final import closure has 50 modules. This run compiled 32 of them, including every addition. The other 18 are unchanged dependency objects retained from tranche 110. All 50 exit codes, source hashes, dependency traces, log digests, flags and object paths were checked. The strict build had no warnings or errors on the final inputs. An unchanged dependency, `StoredBitKeys`, printed two informational tactic suggestions. Four earlier failures were repaired in `StoredBitPartitions`, `StoredBitWalk`, `StoredBitHeap` and `StoredBitTraffic`. No compiler hit the watchdog or the timeout. Some driver starts ended at the availability gate before launching Lean.

**Audit checkpoints.** The first scoped run through `StoredBitDelivery` matched all 57 named queries. It checked 1,662 declarations in 46 modules and replayed all 955 theorems. The initial replay used the default sysroot lookup, which ran an implicit `lean --print-prefix` without the cap and selected an incompatible Lean 4.34.1 library. It stopped before replay. Setting `LEAN_SYSROOT` explicitly to the 4.35.0 toolchain fixed this. The compiler, audit and replay commands used `-M24576`.

**Final scoped result.** The audit imported [StoredBitGrouped](lean/MathProofs/DyadicRank/StoredBitGrouped.lean) and checked its entire 50-module import closure. The modules added here account for 364 of the 1,723 declarations. All 60 new named theorem queries matched in order. Three reported no axioms. The rest used only `propext` (57 reports), `Quot.sound` (52) and `Classical.choice` (49), with overlap. The exhaustive declaration audit found these same three axioms and zero others.

The pooled replay started with 35 external imports and no family modules preloaded. It replayed 1,678 declarations including all 1,000 theorems. The ordered module list agreed with the build order. All 45 skipped declarations were compiler-generated `._unsafe_rec` implementations marked `unsafe=false partial=true`. The successful compiles of the thirteen additions took a summed 64.82 seconds, with peak RSS 3,219,928 KiB. The final audit and replay took 3.47 and 4.93 seconds. The minimum recorded disk availability at a build checkpoint was 118,152,228,864 bytes.

```text
MODULES=50 DECLARATIONS=1723 THEOREMS=1000
AXIOMS=3 NONSTANDARD=0
MODULES=50 DECLARATIONS=1723 THEOREMS=1000 EXCLUDED=45 OTHER=0
```

**Family-wide static checks.** The umbrella and full audit are **UNVERIFIED** at this revision. The serial order contains each of the 2,158 family modules exactly once and all 3,279 internal import edges point backwards. The 2,050 direct umbrella imports reach the entire family. The audit has 7,158 queries for 7,124 different names. The family, umbrella, audit and research copy had no whole-word hits for `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or `csimp`.

**Scope.** [StoredBitDelivery](lean/MathProofs/DyadicRank/StoredBitDelivery.lean) defines one job per selected prime. Given an input layout and live operands, the emitter supplies the freshness and tangent recurrence required by the earlier sweep. It reserves arbitrary gaps, writes a predecessor and reads that chain in reverse. The output can be any live value. The header, values and adjoints occupy separate views. `recover_eq` additionally assumes the marked output tangents are residues of one integer within the radius.

For time, the numerical ledger at rank at most n+1 and scale at most r^p supplies a ceiling for bit addresses. The width calculation includes the one-past-end bit cursor and the CRT product. [StoredBitMarking](lean/MathProofs/DyadicRank/StoredBitMarking.lean) charges the columns returned by the direct prime search. [StoredBitRounds](lean/MathProofs/DyadicRank/StoredBitRounds.lean) uses this same list and the reversed restricted growth words. `linked_bits` pays the record reads and writes from a cursor bound. [StoredBitGrouped](lean/MathProofs/DyadicRank/StoredBitGrouped.lean) specializes the local charge to the column allowance and merge moves. With the Section 592 group sizes and Q at least n+1, e, re and r²n, the charge is at most 9Qλ³ per traversal. The resulting bit expression is conditional.

**Remaining work.** Derive the jobs from the interleaved file, including the grouped multipliers, factor and contraction loops. Prove their legal operands, cursor bound and marked semantics. Refine the separate views to bit storage, including constants allocated between operations. Charge the other arrays, file preparation, control and stacks, pin scaling and the physical CRT pass. Establish the local cost hypotheses for this execution. The doubled compiler still needs its own integrated proof. No unrestricted bit-time claim follows.

**Evidence.** SHA-256 digests of the private nibbles records in `math-formalize113-182-eNvI1E`. The build and render directories are disposable.

```text
0c71400b94840bd375c0141f3dfb67fc012ddf43c5aa2316ef1ee9c56bb3be5d  state.json
b1cc4e0969c2337b8ffd88d7de7b806b37587291bf0e4bc92814ccbb2bea6d4b  logs/build.log
33d54968acbee58466e01c5a36539038453ce39c4d5ae4cc2d91dd435a6ae1cb  target.txt
d37520dc191ff065b51a218e4a9a4094a359ca3d1601d9c2d646e28a0c9a6711  Audit.lean
44b726fcbebe01504c6bcfa20e4301d79f3c2a31da0dd60c04498b2c4935a9d7  audit.log
aa567284a879ea61f3c2509f36cdf6eaf4e04f94690337aa9ebbc5ff2a1a3fff  Replay.lean
e8a43795e13cc47df2fbf415a325b50b1884f192048eb9a917020bfcd2fd14a0  replay.log
```

<details>
<summary>Reproduce the scoped build, audit and replay</summary>

Use the archive and package setup under [Reproduction and evidence](#reproduction-and-evidence) at the source revision above. Let `S/lean` contain the Lean sources. From the repository root, write the scoped order, external imports, module list and audit into a fresh private scratch directory. Export `S` first.

```bash
python3 -B - <<'PY'
import os, re
from pathlib import Path
s = Path(os.environ['S'])
src = s / 'lean'
modules, external = [], set()
def visit(m):
    if m in modules:
        return
    path = src / 'MathProofs' / 'DyadicRank' / (m + '.lean')
    for dep in re.findall(r'^import (\S+)', path.read_text(), re.M):
        if dep.startswith('MathProofs.DyadicRank.'):
            visit(dep.rsplit('.', 1)[1])
        else:
            external.add(dep)
    modules.append(m)
visit('StoredBitGrouped')
assert len(modules) == 50
(s/'order.txt').write_text('\n'.join(modules) + '\n')
(s/'fullnames').write_text(''.join('MathProofs.DyadicRank.' + m + '\n' for m in modules))
(s/'external').write_text('\n'.join(sorted(external)) + '\n')
audit = (src/'DyadicRankAudit.lean').read_text()
queries = audit[audit.index('#print axioms DyadicRank.StoredBit.opened_le'):]
assert queries.count('#print axioms ') == 60
(s/'Audit.lean').write_text('import Lean.Util.CollectAxioms\n' +
    'import MathProofs.DyadicRank.StoredBitGrouped\n' +
    queries.replace('modules == 2159', 'modules == 50'))
PY
python3 -B preprints/dyadic-rank/build_serial.py --scratch "$S" --packages "$PKGS" \
  --lock "$LOCK" --disk-floor 107374182400 --memory-floor 17179869184 \
  --max-lean-others 0 --anon-limit-gib 10.5 --module-timeout 3600
```

Use the [tranche 112 serial replay](#tranche-112-kernel-replay) program with its generated-entry check and the module, declaration and theorem counts above. Save it as `Replay.lean` under `S`. Set `LEAN_SYSROOT` to the absolute Lean 4.35.0 toolchain directory. Use the same resource gates and shared lock for each command, in order, after confirming all 50 build records succeeded.

```bash
cd "$S"
export LEAN_NUM_THREADS=1 LEAN_SYSROOT
export LEAN_PATH="$S/out"
for lib in "$PKGS"/*/.lake/build/lib/lean; do
  if test -d "$lib"; then LEAN_PATH="$LEAN_PATH:$lib"; fi
done
"$LEAN_SYSROOT/bin/lean" -M24576 -j1 -DElab.async=false --trust=0 -DwarningAsError=true Audit.lean
"$LEAN_SYSROOT/bin/lean" -M24576 -j1 -DElab.async=false --trust=0 -DwarningAsError=true \
  --run Replay.lean external fullnames
```

</details>

### Tranche 113 checks

Run each named script with `python3 -B` in [the paper directory](preprints/dyadic-rank/). The first three are new. The last two reproduce the [Section 596 digests](#tranche-110-checks).

| Script | SHA-256 of script | SHA-256 of stdout |
|---|---|---|
| [check_cut_bit_rounds.py](preprints/dyadic-rank/check_cut_bit_rounds.py) | `e750637117935931a0fdeeeacbf4d8c27bd0b43fd74449100e42db5f7c513794` | `4a75a3f6219af1753d4a318034dcb3fdff3e8925baed2ecb85ac96fbd217a114` |
| [check_cut_bit_links.py](preprints/dyadic-rank/check_cut_bit_links.py) | `e0bf9db6723c0e44c8ef85a3f47ef53f0dfef07b382315566744720e28a86990` | `5993c16ac1973765180d91bb6323c85e835a29ce59e696aff3db21fe9fdaa870` |
| [check_cut_bit_groups.py](preprints/dyadic-rank/check_cut_bit_groups.py) | `d39130fb838c045c006b1ce4d32ba00fa207548fa7a1a410cbee6cfb5c7dfb41` | `7318e505cefd2e98d4b9eb70d9f09defaf8cb4ad48e27a3f92bc882463e5460f` |
| [check_cut_bit_words.py](preprints/dyadic-rank/check_cut_bit_words.py) | `eb9c66f5ba945a472fa4a292ffc1e0158d1386d2d3790745816b2f5d85747d9a` | `5030a8d1cf0f13caada2791c3be19732ebf7b29719c53a09fad6b03e73408b14` |
| [check_cut_bit_steps.py](preprints/dyadic-rank/check_cut_bit_steps.py) | `263b1646e2c205c6a259a1447f4aa77ce39de3f26417806fb525f5a74b572846` | `0339503b66d660dc829f045a3846cef907bd6c01749ba465c7134ff02d8c15b6` |

The grouped check covered 5,296 words and 46,234 permutations through eight roles. It compared the signed cycle multiplicities with the grouped multipliers, 293,354 calls over 437 primes and 1,311 CRT prefix updates. The linked check covered 960 shapes and 576 physical programs. It compared all 2,592 input adjoints with forward derivatives, including 5,249 equal-parent records in 13,728 operations. The group check assigned every batch to one of 9,735 groups, including 12,150 final rescans. It matched 318,600 measured merge moves across 1,250 traversals with a column allowance of 365,265. The reruns covered 11,511,152 columns and 38,880 batches over 12,150 directed cuts. These are bounded tests.

**Paper.** Two fresh offline Tectonic runs using the [reproduction recipe](preprints/dyadic-rank/README.md#reproduction) and `SOURCE_DATE_EPOCH=1797292800` yielded identical PDFs of 607 pages and 1,719,465 bytes. All 24 fonts are embedded. The logs had no box or missing-glyph diagnostics. Both copies and the checked-in file passed the installed libqpdf check. Pages 602, 605 and 607 were inspected after rasterization. The new section headings run from 597 on page 600 to 604 on page 607.

- [paper.tex](preprints/dyadic-rank/paper.tex) SHA-256 `0bbafae1a80ce94552f2b90d428e0f595c6da7bcf3828e95eed400ba22e45e5f`
- [paper.pdf](preprints/dyadic-rank/paper.pdf) SHA-256 `a6e37cecb3d24712c08adeac3795e11c0a0daf7ad4f3047b5805977d1341d1b7`

## Tranche 112 on nibbles

### Completed family build and audit

**PARTIAL.** Lean 4.35.0 checked the 2,145 family sources, the [umbrella](lean/MathProofs/DyadicRank.lean) and the [audit](lean/DyadicRankAudit.lean). The source revision is `daa3576700f25eca1c69d46f8dd89f8e9834b384`. Its family tree is `049cba4a97a1a1d3868217882dff7cefee737704`, umbrella blob `b7a1cad5f459122f854f2e974f5072f7b284ec1f` and audit blob `47e880028fb769d031da7eb3824e4ea47830df12`. This result supersedes the build status at the earlier checkpoints below.

**What closed.** The repairs cover 49 files. They resolve names in the field and rank-48 formulas, preserve the staged bank through playback, restrict rewrites to costs when the state depends on an index, and prove the acquisition and bit-budget inequalities. The [proof map](lean/docs/dyadic-rank.md) locates the input, field, relocation, signed output and cost results in Sections 536–595. All 442 named theorem statements in the last 163 modules have audit queries.

**What remains open.** [`StoredBit.step_le`](lean/MathProofs/DyadicRank/StoredBitTotal.lean) bounds one addition, multiplication, division and inversion together by 600λ⁷ under the width hypotheses. `total_le` assumes a bound on word steps and a price per step. [`reserve_bound`](lean/MathProofs/DyadicRank/StoredBitReserve.lean) bounds the allocation ledger. Section 580 gives a written proof of the bit bound. A full Lean proof still needs a trace from the interleaved input, loop counts, width choices and accounting across primes and partitions. The doubled construction also needs a single cost proof covering the compiler, its intermediate data and control. The finite checks do not establish unrestricted bit time.

| Check | Result |
|---|---|
| Serial build | 2,011 successful family records retained unchanged. The resume added 134 family builds, the umbrella and the audit. All 2,147 final records have exit code zero, matching sources, dependency traces and log hashes, with no compiler errors or warnings. All 2,146 expected objects existed at replay. |
| Bounded passes | 16 completed passes, 136 successful launches and 31 failed attempts resolved by repairs. One additional driver start at 01:34:32 UTC on 2027-01-01 ended while waiting, before launching Lean. No compiler timed out or hit the watchdog. The last pass finished at 02:12:56 UTC. |
| Resource checks | The 136 successful launches took 488.44 seconds summed over the individual timers. `StoredEdgeRun` took the longest at 79.83 seconds. Peak RSS among them was 3,759,664 KiB during the audit. The lowest recorded free space during the resume was 118,927,958,016 bytes. |
| Order and imports | The documented order lists each family source once. All 3,257 internal edges point backwards. The 2,037 direct umbrella imports reach all 2,145 modules. All nine package checkouts matched `lean/lake-manifest.json`. Eight supplied library directories. |
| Source scan | All 2,148 files including the umbrella, audit and research copy passed the whole-word scan for `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` and `csimp`. |
| Named axiom reports | The 7,098 `#print axioms` reports matched the 7,098 requests by name and multiplicity, with 7,064 distinct names. 89 reports listed no axioms. Of the remaining 7,009, 7,004 used `propext`, 6,702 used `Quot.sound` and 6,241 used `Classical.choice`. These counts overlap. |
| Exhaustive audit | The 2,146 per-module counts sum to 34,533 declarations, including 20,851 theorems. The audit collected axioms for every declaration and found exactly the same three, with zero nonstandard axioms. |
| Research copy | A separate strict compile of [TaggedBlock](research/c4-hereditary-dyadic-rank/TaggedBlock.lean) with two appended queries reported only those three axioms for `DyadicCycleCount.oneTaggedBlock` and `DyadicCycleCount.groupMixedTerm`. This source is outside the family totals. |

### Tranche 112 kernel replay

The missing-module control failed as expected. The serial replay started from the union of 59 direct external imports with no family modules preloaded. It checked each module's imports against the current environment, then called `Lean.Kernel.Environment.replay` in the build order, ending with the umbrella. The ordered module names matched the input exactly. The sorted names agreed with both the source list and the audit. This is a pooled environment. The strict source builds checked the declared imports separately.

```text
MODULES=2146 DECLARATIONS=34533 THEOREMS=20851 EXCLUDED=696 OTHER=0
```

The kernel replay covered 33,837 declarations including all 20,851 theorems. The 696 excluded entries were all compiler-generated `._unsafe_rec` implementations marked `unsafe=false partial=true`. The run took 136.70 seconds. The bundled `LeanChecker.lean` also passed on each of `StoredLinkedLists`, `StoredLayerSigned`, `StoredAcquireRun`, `StoredTransitPorts`, `StoredFinishSelected`, `StoredBitReserve` and `StoredBitTotal` against its own imports.

<details>
<summary>Reproduce the bounded build and serial replay</summary>

For this historical run use the order in `VERIFY-182.md` at `a8efbe4fe2ff`. Use the archive command and package paths in [Reproduction and evidence](#reproduction-and-evidence). Set `LOCK` to the checkout's shared build lock. From the repository root, extract the documented order once and run the [driver](preprints/dyadic-rank/build_serial.py). Repeat the driver command for each pass after checking the previous results. It skips successful builds with matching dependency traces.

```bash
python3 -B - > "$S/order.txt" <<'PY'
from pathlib import Path
import re
doc = Path('VERIFY-182.md').read_text()
start = doc.index('for f in ' + 'MathProofs/DyadicRank/{')
loop = doc[start:doc.index('; do', start)]
groups = re.findall(r'MathProofs/DyadicRank/(\{[^}]+\}|\w+)', loop)
order = [m for g in groups for m in g.strip('{}').split(',')]
assert len(order) == len(set(order)) == 2145
print(*order, 'AGGREGATE', 'AUDIT', sep='\n')
PY
python3 -B preprints/dyadic-rank/build_serial.py --scratch "$S" --packages "$PKGS" \
  --lock "$LOCK" --disk-floor 107374182400 --memory-floor 17179869184 \
  --max-lean-others 0 --anon-limit-gib 10.5 --module-timeout 3600 --pass-limit 32
```

The [tranche 102 recipe](#tranche-102-on-bakkie) contains the serial Lean program. Take its `ReplayFamily.lean` heredoc and its external-import list command. In the program, replace the predicate after `unless` for generated entries with `!ci.isUnsafe && ci.isPartial && n.toString.endsWith "._unsafe_rec"`. Replace the final test with `count == 2146 && total == 34533 && thms == 20851 && other == 0`. The count of exceptions is checked separately. For this run use the driver order below in place of the recursive traversal.

With the driver stopped, hold the same exclusive lock, use the same memory and disk gates before each launch and work from `$S/lean`. Put `$S/out` first on `LEAN_PATH`, followed by the package libraries. Run the missing-module control in [Reproduction and evidence](#reproduction-and-evidence) with `-j1`. Use the same checker path and `LEAN_PATH` for the individual checks.

```bash
set -euo pipefail
export LEAN_NUM_THREADS=1
awk '$0=="AGGREGATE" {print "MathProofs.DyadicRank"; next}
     $0!="AUDIT" {print "MathProofs.DyadicRank." $0}' "$S/order.txt" > "$S/order"
lean -M24576 -j1 --run "$S/ReplayFamily.lean" "$S/external" "$S/order" > "$S/replay.log" 2>&1
awk '/^replaying / {print $2}' "$S/replay.log" | diff -u "$S/order" -
test "$(grep -Ec '^excluded [^ ]+\._unsafe_rec unsafe=false partial=true$' "$S/replay.log")" -eq 696
grep -Fx 'MODULES=2146 DECLARATIONS=34533 THEOREMS=20851 EXCLUDED=696 OTHER=0' "$S/replay.log"
for m in StoredLinkedLists StoredLayerSigned StoredAcquireRun StoredTransitPorts \
         StoredFinishSelected StoredBitReserve StoredBitTotal; do
  lean -M24576 -j1 --run "$checker" -v "MathProofs.DyadicRank.$m" > "$S/$m.log" 2>&1
  grep -Fx "replaying MathProofs.DyadicRank.$m" "$S/$m.log"
done
```

The SHA-256 manifests list the digest, two spaces and the relative path of each file in sorted path order. Paths are relative to the repository for sources, to the scratch directory for logs and to its `out` directory for objects. The log manifest includes the 2,147 driver logs. `named.log` concatenates the seven individual logs in the order above. Logs with absolute paths or timing data are specific to this run.

```text
e4cf19023aad120304454bfbabf61dd9c2dbfc9b90b40dcf5787ba4b7e363e42  resume112/sources.txt
4a2f7f3357d0afeaabc96814ab7119ac8f7b4f02e39a19b382f0571f31e4f0a9  resume112/logs.txt
b5f87553500c9ecd0b7898177446aa4fc3b7f9fa34881072799584bca4a263c5  resume112/objects.txt
84fab88a4efdf16d63535c81443dc8f9d9ac7bcbd08926ec6a5738c1c4df68da  state.json
672e5c1dc060ea1e22162ed60feb4a29dd3f31f1235d0b29370b2e34807ede99  logs/build.log
6c6547a6452e6d965d42706918f43ea9f5ddecf251699df074fad94603de79ff  logs/AUDIT.log
e275f25c180fa8e1e1608fc069a61fced855b6ed43685e9b7f22b0b7c40064ef  order.txt
3593f936b3d0a894efaa06b4bb52d66a56f7ad9696488ed9dee689dc2a35cad0  resume112/passes
e2186473cec94abe2d5442ded50113a883e99ba3261234426ca5ae633ce3b90b  resume112/axioms.json
addc91ab035a90bacee9e387aebf8139de0aeb4755048174b304f7bb8253c5f0  resume112/negative.log
5fa87e12f5ced1f22168582b96f4d1721b1ee332f024faeb16a160eb7bbd274d  resume112/ReplayFamily.lean
2fd4b5c04854ffd06a82ae951192d7dafca702b51a4a354f0e9d4b1a1a586da2  resume112/external
9e62674144e8d06239fe101e6958acf7c86a7ad8b067a4f2896748ddc45ffaa5  resume112/order
91fe84b6b39f25cf8984c165561bd472f1199a897a12e2b6a04f52f6baa628ea  resume112/replay.log
81627722f628caf1bfbed03695b326404259167ea29461f751f3fb73ce865c75  resume112/actual
7c4eca6c3f5594327d78461b45f46664eb9e24f84bd262f1069fc626e427275b  resume112/named.log
4a9d1ae209c0e8a63de43b518d5c494fced638cde8ea45a528209dd81b8c1a77  resume112/ResearchAudit.log
```

</details>

### Resumed build and paper

At `2c16748f6347` both fetched branches and the clean worktree agreed. The incoming Lean checks were running with no reported failure. The [driver](preprints/dyadic-rank/build_serial.py) resumed the private snapshot with passes of at most 32 new builds, the shared lock, a 100 GiB free disk floor, at least 16 GiB available memory, no other lane running Lean at launch and a 3,600 second timeout per module. Each compile uses `LEAN_NUM_THREADS=1` and `lean -M24576 -DElab.async=false --trust=0 -DwarningAsError=true`. The 12 GiB cgroup and 10.5 GiB anonymous memory watchdog remain in force. The driver now reads the checkpoint after acquiring the lock. The watchdog and timeout target the timer and its Lean child together. Both paths passed simulated stop checks.

All eleven failed modules from the handoff compiled after the repairs in `07dc240ba4`. The next 32 attempts produced 28 clean builds and four failures. This brought the count to 2,050, including the first 2,005 in order and ten of the twelve bit-cost modules. At that point 95 family sources, the umbrella, audit and kernel replay were still pending.

**Paper and tests.** Section 590 now includes the final selection charge already in `StoredBit.add`. Sections 591 and 592 have separate headings on page 595 so the proof map and the printed section numbers agree through Section 596. Section 595 distinguishes the conditional product from the missing proof of the step count. The two [Section 596 checks](#tranche-110-checks) ran again with `python3 -B` and reproduced both script and stdout digests. The first covered 11,511,152 columns. The second checked 38,880 batches over 12,150 directed cuts.

Two offline Tectonic 0.17.0 renders using the [recipe](preprints/dyadic-rank/README.md#reproduction) were byte-identical with no box warnings or missing characters. The PDF has 599 pages and 1,699,967 bytes. All 24 fonts are embedded. Pages 595, 598 and 599 were inspected. The checks used `pdfinfo`, `pdffonts`, `pdftotext` and `pdftoppm`. The standalone `qpdf` command was unavailable. The installed `libqpdf.so.29` ran `--check` via `qpdfjob_run_from_argv` on both renders and the committed copy. All three returned zero without warnings.

```text
1159826c6b64a64200b51ae2a7d0011137409b44a8c280578e5bb16b282a7b85  paper.tex
b178c3fe7bbe2a36951de41967ca2341d6de2e492ace249d0ad83c303f8e0687  paper.pdf
```

### Handoff after checkpoint 2

At clean draft head `2c16748f6347` the scratch family, umbrella and audit still matched the worktree byte for byte. The predecessor had advanced from 1,696 to 2,011 successful family builds, including `StoredBitLevels`. The first 1,982 entries now compiled. Another 29 compiled independently of the first failure. The completed pass at 01:27:12 UTC on 2027-01-01 recorded 11 failures and 125 skips including the umbrella and audit. The loop retried unchanged failures. It was stopped during its next pass, after which the lock was free and no child remained. All 2,011 success records matched the driver traces and their log digests, with exit zero and the required flags. No axiom or replay claim follows from these builds.

The failing modules were `StoredLinkedRow`, `StoredLayerCursor`, `StoredReservePlan`, `StoredChoiceLoop`, `StoredCoeffHalf`, `StoredTransitAddress`, `StoredCapacitySearch`, `StoredBitPrefix`, `StoredBitRecords`, `StoredBitGrid` and `StoredBitTotal`. The private handoff snapshot in `resume112/` has these SHA-256 digests.

```text
a92d630bbe311948319cb5aeca734a9cf989c9fa5451ed57a1ab2b3e6bd6a946  state.json
3ce2559d2e901395b482cfb5e248fb2798c993385e037270547967aad1c221fb  build.log
```

### Checkpoint 2

**PARTIAL · resumed serial build on nibbles: the first 1691 family modules of the serial order and five additions compile.** Started on 2026-12-31 at clean fetched draft head `7bcc612ee5fd`; both incoming build checks were queued and none had failed. No Lean source or test had changed at this checkpoint. Three tokens that the tranche 111 record left unfilled — the module count in the status bullet of the root `README.md` and the two digests in the reproduction table of the [preprint README](preprints/dyadic-rank/README.md#reproduction) — are filled.

### Harvest of the predecessor driver

**Found alive.** The tranche 111 driver (pid 1167100) had waited at `DestinationRecovery` from 10:17Z because other lanes held two or more Lean processes. At 18:32Z those processes ended and `MemAvailable` rose from 9 GB to 22 GiB; the gate reopened and the driver compiled 179 modules, `DestinationRecovery` through `MomentFastTable`, positions 431–609 of the serial order, with no failure and no repair, until its pass limit of 300 compiles ended it at 18:38Z. It exited by itself with the build lock released and no Lean process of the lane left, so the tranche 112 worker did not stop it by force. The compiler time was 403.3 s; the slowest module was ElasticSpace at 42.40 s, the largest resident set FlatReserveSearch at 3,427,140 kB and the lane's anonymous memory peaked at 252,920 kB (FlatReserveWalk). The host sampler took 335 one-minute samples from 13:03Z to 18:38Z; other lanes held two or more Lean processes in 328 of them, with `MemAvailable` between 1.1 and 24.4 GB. The window of 18:32–18:38Z is the only one in which the lane compiled after 10:17Z.

### Tranche 112 passes

**Checkpoint.** The sources in the scratch snapshot are byte-identical to `7bcc612ee5fd` (`diff -rq` clean on the family, the umbrella and the audit), and the Merkle traces of the recorded modules match, so the driver rebuilt nothing. The same [driver](preprints/dyadic-rank/build_serial.py) was resumed on the same scratch directory under the same gates: `--pass-limit 500`, an 80 GiB disk floor, a 3,600 s module timeout, at most one Lean process of another lane, a 16 GiB `MemAvailable` floor and the 10.5 GiB anonymous-memory watchdog. The lane cgroup reports `memory.max = 12884901888`, `memory.high = 9663676416` and `memory.oom.group = 1`, as before. Every invocation used `lean -M24576 -DElab.async=false --trust=0 -DwarningAsError=true` with `LEAN_NUM_THREADS=1`; the cap was kept above the cgroup limit as required and each compile was left to the cgroup.

**Result.** From 18:40Z the resumed driver compiled `MomentFastScreen` through `StoredNetGridPorts`, positions 610–1691 of the serial order, 1082 modules with 1082 clean and 0 failed, in 3 passes; the compiler time was 2456.2 s. The slowest module was MomentOrbitSingleBound at 62.79 s, the largest resident set MomentDuoPrefix at 3,559,468 kB and the lane's anonymous memory peaked at 710,544 kB (MomentOrbitSingleBound). The watchdog never fired. This is a checkpoint record written while the passes continue; the counts are those of `state.json` at the hash below. Nibbles had 87.5–124.0 GB free and the output directory with its logs occupies about 352 MB. The private nibbles record is under `~/projects/math/scratch/math-formalize111-182-B5bM9g`.

| Range | Result |
|---|---|
| `DestinationRecovery` … `MomentFastTable`, positions 431–609 of the serial order | harvested: compiled by the tranche 111 driver, 179 modules, 403.3 s of compiler time, no failure |
| `MomentFastScreen` … `StoredNetGridPorts`, positions 610–1691 of the serial order | compiled, 1082 modules, 2456.2 s of compiler time |
| `StoredBitBatches`, `StoredBitFrames`, `StoredBitKeys`, `StoredBitSort`, `StoredBitWords` | compiled in tranche 110; traces match, not rebuilt |
| `StoredBitLevels`, `StoredBitPrefix`, `StoredBitTotal` | repaired in tranche 110; awaiting their turn at positions 2135, 2138, 2145 of the serial order
| `StoredBitRecords`, `StoredBitGrid`, `StoredBitRate`, `StoredBitReserve` | not attempted: awaiting their turn at positions 2141, 2142, 2143, 2144 of the serial order |
| `StoredNetGridRun` and the other 455 entries of the order, the umbrella and the audit | not attempted yet: the passes are still running at the time of this checkpoint record |

```text
8e6c2970b6989648ab54276e1e6cb93f3235a95b913003c185cbf1ed6d5b33d7  state.json
ca6b754dab4cac8d02dc8aa46dfb2ebefd8d1c6517ee3fef7579e9403d7167f5  logs/build.log
ae04a1d90d14f7753c803e5d599c70770dda4e7b4426ff66016f50ab34db664a  samples3.jsonl
```

### Verification boundary at checkpoint 2

The Lean and test sources at this checkpoint matched `23442811a2722942621424acc781c876d63ee57b`. Family tree `9acec22b7f06b5914c9811281ae43e9f6f33d4ea`, umbrella blob `b7a1cad5f459122f854f2e974f5072f7b284ec1f`, audit blob `47e880028fb769d031da7eb3824e4ea47830df12`. The build covers the first 1691 modules of the serial order and five additions; these have clean build logs under the required flags but no audit or replay. The remaining 449 family sources and seven additions have no passing build. No axiom report or kernel replay has been produced on nibbles for this revision. Everything since [tranche 105](#tranche-105-on-bakkie) remains **UNVERIFIED** in the sense of the record.

| Static check | Evidence |
|---|---|
| [Aggregate](lean/MathProofs/DyadicRank.lean) and [serial order](#reproduction-and-evidence) | Re-run at `7bcc612ee5fd`: all 2,145 family sources occur once in the serial order and all 3,257 internal import edges point to earlier modules. The 2,037 direct imports reach the entire family. |
| [Audit source](lean/DyadicRankAudit.lean) | 7,098 explicit queries, 7,064 distinct. Expected module count 2,146 with the umbrella. |
| Raw scan | Balanced comments and delimiters in 2,148 files including the umbrella, audit and research copy. No whole-word hits for `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or `csimp`. |

The [completed build and audit](#completed-family-build-and-audit) supersede these checkpoint counts.

**Paper.** The Status of Section 595 and the Scope of Section 596 state the resumed serial build with the count of this checkpoint. Two fresh offline Tectonic 0.17.0 renders at `SOURCE_DATE_EPOCH=1797292800` are byte-identical, 599 pages and 1,700,414 bytes, with no box warnings or missing characters; all 24 fonts are embedded. Pages 598–599 were rendered and inspected. `qpdf` is not installed on nibbles; `pdfinfo` and `pdffonts` were used. The render used private scratch with about 121 GB free.

- [paper.tex](preprints/dyadic-rank/paper.tex) SHA-256 `17ac1d679c06df3b6a97cd3358b1143bb340584fa5c7858aa0b0195f0a335309`
- [paper.pdf](preprints/dyadic-rank/paper.pdf) SHA-256 `79fcb6bc0c3ac6fbf159ace8a34fdf5b53bf62b1a1772965027253fc2435b33a`

## Tranche 111 on nibbles

**PARTIAL · resumed serial build on nibbles: the first 430 family modules of the serial order and five additions compile.** Started on 2026-12-31 at clean fetched draft head `d248a18b334b`; both incoming build checks were queued and none had failed. No Lean source or test changed in this tranche; the paper only states the compile results. The [driver](preprints/dyadic-rank/build_serial.py) gained a concurrency gate and a memory watchdog in `571a711acd`, resumed the tranche 110 checkpoint and compiled the next 121 modules of the serial order cleanly in two memory windows before other lanes took the memory again.

### Resumed serial build on nibbles

**Checkpoint.** The tranche 110 scratch record was copied: the 314 compiled modules with their per-file logs and state, the documented serial order and the sources. The family, umbrella, audit, lakefile, manifest and toolchain sources are byte-identical to `d248a18b334b` (`diff -rq` clean), and the Merkle traces of the 314 recorded modules match their sources, so the driver rebuilt nothing. The three repaired additions whose records show a failure are retried when their turn comes in the order.

**Gates.** The lane cgroup reports `memory.max = 12884901888`, `memory.high = 9663676416` and `memory.oom.group = 1`, as in tranche 110. Every invocation used `lean -M24576 -DElab.async=false --trust=0 -DwarningAsError=true` with `LEAN_NUM_THREADS=1`; the cap was kept above the cgroup limit as required and each compile was left to the cgroup. Before each launch the driver waited while `MemAvailable` was below 16 GiB or while more than one Lean process of another lane ran on the host, so that a launch never made three concurrent Lean processes. A watchdog would have killed the lane's own Lean process at 10.5 GiB of anonymous memory, below the group kill of the lane; it never fired. The disk floor was 80 GiB, below the example's 100 GiB: nibbles had 92.5–97.3 GB free throughout and the whole output directory with its logs occupies about 177 MB.

**Result.** In two windows, about 09:21–09:27Z (53 modules) and 10:03–10:17Z (68 modules), the driver compiled `SegmentAdjoints` through `DestinationLoad`, positions 310–430 of the serial order, with no failure and no repair. The compiler time was 514.6 s. The slowest module was `PackedRecovery` at 14.55 s, the largest resident set was `ScratchDrain` at 3,448,616 kB, and the lane's anonymous memory peaked at 429,676 kB (`ProgramWriter`). Each per-file log records the command, exit code, elapsed time and resident set; the compiled sources match the archive of the commit. The driver then waited at `DestinationRecovery` from 10:17Z. Other lanes held two to six concurrent Lean processes in 221 of 233 one-minute samples taken from 09:10Z to 13:03Z, with `MemAvailable` between 2.7 GB and 24.2 GB. The private nibbles record is under `~/projects/math/scratch/math-formalize111-182-B5bM9g`.

| Range | Result |
|---|---|
| `SegmentAdjoints` … `DestinationLoad`, positions 310–430 of the serial order | compiled, 121 modules, 514.6 s of compiler time, no failure |
| `StoredBitBatches`, `StoredBitFrames`, `StoredBitKeys`, `StoredBitSort`, `StoredBitWords` | compiled in tranche 110; traces match, not rebuilt |
| `StoredBitLevels`, `StoredBitPrefix`, `StoredBitTotal` | repaired in tranche 110; not reached in this pass; awaiting their turn in a memory window |
| `StoredBitRecords`, `StoredBitGrid`, `StoredBitRate`, `StoredBitReserve` | not attempted: import unbuilt sources |
| `DestinationRecovery` and the other 1,710 family sources, the umbrella and the audit | not attempted: no memory window after 10:17Z |

```text
86faa11bba4b842dbb59a8333cd34bc3ace335df1116292053886ebe2dcf335f  state.json
038bb2491e30401131f38c2bbe7b95fcad1ee98b3c94606881649edc73688e0a  logs/build.log
2182ef712065a4e93cd716de5a160fba0834d4d7781c9ad206759e721e71731b  samples.jsonl
```

### Verification boundary for tranche 111

Lean and test sources at `9e079e7668d4d6ea96a13ed4475a737977a0c6b3`, unchanged in this tranche. Family tree `9acec22b7f06b5914c9811281ae43e9f6f33d4ea`, umbrella blob `b7a1cad5f459122f854f2e974f5072f7b284ec1f`, audit blob `47e880028fb769d031da7eb3824e4ea47830df12`. The build covers the first 430 modules of the serial order and five additions; these have clean build logs under the required flags but no audit or replay. The remaining 1,710 family sources and seven additions have no passing build. No axiom report or kernel replay has been produced on nibbles for this revision. Everything since [tranche 105](#tranche-105-on-bakkie) remains **UNVERIFIED** in the sense of the record.

| Static check | Evidence |
|---|---|
| [Aggregate](lean/MathProofs/DyadicRank.lean) and [serial order](#reproduction-and-evidence) | Re-run at `d248a18b334b`: all 2,145 family sources occur once in the serial order and all 3,257 internal import edges point to earlier modules. The 2,037 direct imports reach the entire family. |
| [Audit source](lean/DyadicRankAudit.lean) | 7,098 explicit queries, 7,064 distinct. Expected module count 2,146 with the umbrella. |
| Raw scan | Balanced comments and delimiters in 2,148 files including the umbrella, audit and research copy. No whole-word hits for `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or `csimp`. |

The static checks establish neither elaboration nor dependencies on axioms. The next capable worker should resume the same driver on a free host: it rebuilds only what changed, then compiles the umbrella and the audit and replays the family.

**Paper.** Revision `8c70f8e23f` updates the Status of Section 595 and the Scope of Section 596. Two fresh offline Tectonic 0.17.0 renders at `SOURCE_DATE_EPOCH=1797292800` are byte-identical to the committed 599-page, 1,700,396-byte PDF, with no box warnings or missing characters; all 24 fonts are embedded. Pages 598–599 were rendered and inspected. `qpdf` is not installed on nibbles; `pdfinfo` and `pdffonts` were used. The render used private scratch with about 94 GB free, below the example's 100 GiB disk check.

- [paper.tex](preprints/dyadic-rank/paper.tex) SHA-256 `4aefdba196577bd0f3ebb47015c93755839c326c1ef2226d015289b63ade5f3c`
- [paper.pdf](preprints/dyadic-rank/paper.pdf) SHA-256 `1fe93b17ff271eb9ea5f24d951dfeccddc880b32e4721150d3d38a95e1cedce4`

## Tranche 110 on nibbles

**PARTIAL · fresh serial build on nibbles: 309 family modules and five additions compile.** Started on 2026-12-30 at clean fetched draft head `d31355fb90b2`; both incoming build checks were queued. The [proof map](lean/docs/dyadic-rank.md) links all twelve additions and the [two new finite checks with 15 reruns](#tranche-110-checks). The additions split the passage from word steps to bit steps of Section 586 into separate targets. They do not formalize the refinement itself.

### Word steps and bit steps for the original host

**Bits per operation.** [StoredBitWords](lean/MathProofs/DyadicRank/StoredBitWords.lean) charges the four word routines of Section 14 on a machine with address width $A$, word width $W$ and residue width $b$. One transfer is $1+A$ bits; one adder column on a residue of width $w$ is a visit of $5(1+A)+(w+1)$ bits; shifts and selections cost at most $7w(w+1)$ transfers and the selection after an addition $2(w+1)$. The targets `add_columns`, `mul_columns`, `div_columns` and `inv_columns` identify the second components of `Bits.plus`, `Bits.times`, `Bits.divide` and `Bits.reciprocal` with $2(w+1)$, $4w(w+1)$, $w(w+1)$ and $2b\cdot4b(b+1)$ columns. For $w\le W\le\lambda^2$, $A\le\lambda$, $1\le\lambda$ and $b\le\lambda$: `add_le` $56\lambda^4$, `mul_le` $124\lambda^6$, `div_le` $52\lambda^6$, `inverse_le` $276\lambda^7$, and `step_le` in [StoredBitTotal](lean/MathProofs/DyadicRank/StoredBitTotal.lean) sums four of them to $600\lambda^7$. `mul_pow` and `total_le` multiply a step bound $c_1Q\lambda^{p+3}$ by a bit bound $c_2\lambda^7$. This is the explicit-constant form of the $O_p(\lambda^7)$ per step of Section 586.

**Word steps.** [reverseAccesses_eq](lean/MathProofs/DyadicRank/StoredBitRecords.lean) gives $1+9a+2m$ accesses for the reverse sweep over $a$ records with $m$ products. [StoredBitBatches](lean/MathProofs/DyadicRank/StoredBitBatches.lean) proves $a^3\le(2r)^2a$ for $a\le2r$, $\sum a^3\le(2r)^2n$ over a level with $\sum a\le n$, $\sum am\le2r\sum m$, the account $a+2m+a^2+3a+a(a+1)=2m+2a^2+4a$, and $\sum(1+am+a^3)\le n+2re+(2r)^2n$ per merge level. [StoredBitLevels](lean/MathProofs/DyadicRank/StoredBitLevels.lean) adds $\sum a^2\le2r\sum a$, the word bound $2e+(4r+4)n$ per pair of depths, and the products $L_1L_2$ over a grid of depths; `words_square` is the Section 582 account $H^2[2e+(4r+4)n]$. The disjoint shores are hypotheses. [StoredBitKeys](lean/MathProofs/DyadicRank/StoredBitKeys.lean) places both key formats below $n^2$ and recovers $j$ and $i$ from $ja+i$. [StoredBitSort](lean/MathProofs/DyadicRank/StoredBitSort.lean) gives at most $\beta(m)$ merge passes and $2m\beta(m)$ moves. [StoredBitFrames](lean/MathProofs/DyadicRank/StoredBitFrames.lean) gives at most $L$ live frames below an interval of size at most $2^L$. [StoredBitPrefix](lean/MathProofs/DyadicRank/StoredBitPrefix.lean) fits six disjoint blocks in $3n+2e+2\le2+3n+3e$ words.

**The constant.** [StoredBitGrid](lean/MathProofs/DyadicRank/StoredBitGrid.lean) proves $4^{14/5}\le64$ and `gridRate 0 ≤ 4·64·10002` (the exact value is 1,940,506). [StoredBitRate](lean/MathProofs/DyadicRank/StoredBitRate.lean) gives `rate p ≤ 30(p+1)+5121024`, `extraRate p h ≤ 79(p+1)(h+2)^2` and, for $p\ge1$, `heapRate p h ≤ 10^7(p+1)(h+2)^{p+2}`. [StoredBitReserve](lean/MathProofs/DyadicRank/StoredBitReserve.lean) combines the last with `StoredUniform.reserve_le`: the reserve is at most $2308+2(p+2)n+p!\,Q\cdot10^7(p+1)(h+2)^{p+2}$ for $Q=er+(n+1)\lceil r^{p-\lfloor p/2\rfloor/5}\rceil$. This is the numerical comparison that Section 585 states in words.

**Open.** The construction of a valid trace from the interleaved file, the refinement of every loop of Sections 581–585 to these counts, the choice of the widths $A$, $W$, $b$ from $n,e,M$ and $p$, and the sums over primes and partitions are not formalized.

### Fresh serial build on nibbles

The lane cgroup reports `memory.max = 12884901888`, `memory.high = 9663676416`, `memory.swap.max = max` and `memory.oom.group = 1`. The required `-M24576` exceeds that limit. The cap was kept as required and each invocation was left to the cgroup: a module above the limit would have been killed and marked UNVERIFIED. A separate watchdog watched the lane's anonymous memory and would have killed the lane's own Lean process at 10.5 GB, below the group kill. It never fired; the lane's anonymous memory peaked at 5.7 GB.

Unlike tranches 106–109, the nine package checkouts at the manifest revisions with compiled libraries exist on nibbles at `~/projects/math/math-proofs/worktrees/math-verify-293/lean/.lake/packages` (Mathlib `56a00585`, Lean 4.35.0 `eb6cafb7`, the tranche 26 pins); they were read in place. [build_serial.py](preprints/dyadic-rank/build_serial.py) compiled the serial order below from a Git archive with `LEAN_NUM_THREADS=1` and `lean -M24576 -DElab.async=false --trust=0 -DwarningAsError=true`, one process at a time under the shared lock, resuming by Merkle trace. It waited whenever `MemAvailable` fell below 16 GiB, the lane's 12 GiB cap plus the 4 GiB of the fleet rule. Other lanes ran up to three concurrent Lean processes on the host, which began to swap, and their writes pushed free disk from 106 GB to below 96 GB.

**First pass.** From the archive of `d31355fb90b2`, the first 309 modules of the order compiled with no failure in 2543 seconds of compiler time; the largest resident set is 5640484 kB (EightCorrection). The pass stopped launching when free disk fell below its 95 GiB floor at 06:40Z, after 12 memory pauses.

**The additions.** A separate invocation limited to the eight additions that rest on already compiled sources used disk floors of 96.6, 94 and 93 GB for an output below 10 MB. Each of their compiles waited for the same 16 GiB memory window. Five compiled cleanly. Three failed, were repaired and have not found a memory window since; four import modules that the first pass did not reach. Every per-file log records the command, exit code, elapsed time, resident set and source digest; the compiled sources match the archive of the commit. The private nibbles record is under `~/projects/math/scratch/math-formalize110-182-wxrXhk`.

| Module | Result | History |
|---|---|---|
| `StoredBitBatches` | compiled, 2.79 s, 1761696 kB | after one repair (generalized cubes, `Nat.mul_add`) |
| `StoredBitLevels` | failed before the repair | repaired after the first compile (simp-only split, explicit sums); awaiting a memory window |
| `StoredBitFrames` | compiled, 10.09 s, 1724832 kB | first attempt |
| `StoredBitKeys` | compiled, 2.72 s, 1766476 kB | after one repair (no `omega` on products; the division and remainder lemmas take `x + y * z`) |
| `StoredBitPrefix` | failed before the repair | repaired twice (`rfl` table, `first | absurd | simp`); awaiting a memory window |
| `StoredBitSort` | compiled, 4.73 s, 1771464 kB | after one repair (`Nat.one_mul`) |
| `StoredBitWords` | compiled, 5.63 s, 3215704 kB | after two repairs (`λ` is reserved, the `divide_spec` argument, the unused `NeZero`, bounds at any width below λ²) |
| `StoredBitRecords` | not attempted | not attempted: imports `StoredUniformTrace`, unbuilt |
| `StoredBitGrid` | not attempted | not attempted: imports `StoredFastTile`, unbuilt |
| `StoredBitRate` | not attempted | not attempted: imports `StoredUniformHeap`, unbuilt |
| `StoredBitReserve` | not attempted | not attempted: imports `StoredBitRate`, unbuilt |
| `StoredBitTotal` | failed before the repair | repaired (explicit sums instead of `omega`); awaiting a memory window |

```text
30aab76f42f7ad98d752a59eede200c2616552e74fa26244dbc6ee27d9140f1b  logs/build.log
eda1e9e54f8a61c7e7d41ab04ed59b4dff0d5cf44f3b16955226bffe00b5a6d7  state.json
```

### Verification boundary for tranche 110

Lean and test sources at `9e079e7668d4d6ea96a13ed4475a737977a0c6b3`. Family tree `9acec22b7f06b5914c9811281ae43e9f6f33d4ea`, umbrella blob `b7a1cad5f459122f854f2e974f5072f7b284ec1f`, audit blob `47e880028fb769d031da7eb3824e4ea47830df12`. The build covers the first 309 modules of the serial order and five additions; these have clean build logs under the required flags but no audit or replay. The remaining 1836 family sources and seven additions have no passing build. No axiom report or kernel replay has been produced on nibbles for this revision. Everything since [tranche 105](#tranche-105-on-bakkie) remains **UNVERIFIED** in the sense of the record.

| Static check | Evidence |
|---|---|
| [Aggregate](lean/MathProofs/DyadicRank.lean) and [serial order](#reproduction-and-evidence) | All 2,145 family sources occur once in the serial order and all 3,257 internal import edges point to earlier modules. The 2,037 direct imports reach the entire family. |
| [Audit source](lean/DyadicRankAudit.lean) | 7,098 explicit queries, 7,064 distinct. Each of the 68 new theorem names occurs once. Expected module count 2,146 with the umbrella. |
| Raw scan | Balanced comments and delimiters in 2,148 files including the umbrella, audit and research copy. No whole-word hits for `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or `csimp`. |

The static checks establish neither elaboration nor dependencies on axioms. The next capable worker should resume the same driver on a free host: it rebuilds only what changed, then compiles the umbrella and the audit and replays the family.

**Paper.** Revision `9e079e7668` adds Sections 590–596 and states the compile results. Two fresh offline Tectonic 0.17.0 renders at `SOURCE_DATE_EPOCH=1797292800` are byte-identical to the committed 599-page, 1,700,192-byte PDF, with no box warnings or missing characters; all 24 fonts are embedded. Pages 594–599 were rendered and inspected. `qpdf` is not installed on nibbles; `pdfinfo` and `pdffonts` were used. The render used private scratch with about 96 GiB free, below the example's 100 GiB disk check.

- [paper.tex](preprints/dyadic-rank/paper.tex) SHA-256 `cba32f3b0bde9e60d073e574c7d09bd77ff13eedc485beb7821e1fd24a70e354`
- [paper.pdf](preprints/dyadic-rank/paper.pdf) SHA-256 `b7bc420fd8652f5caacc3779f7f736ee82c1c6dafc10f4cdd90b869fc947e58b`

## Tranche 109 on nibbles

**PARTIAL · New Lean UNVERIFIED.** Started on 2026-12-30 at clean fetched draft head `ab4d010996f53a704d64080c56810265c2cfff1d`. Both incoming build checks were queued. The [proof map](lean/docs/dyadic-rank.md) links all 34 additions and [six new finite checks](#tranche-109-checks). The following distinguishes the written argument, the unbuilt source targets and the scope of the executable checks.

### Bit bound on the original host

Sections 580–586 treat $p$ directed two-edge paths from one endpoint to another for fixed $p\ge3$. All $p+2$ roles have distinct images. Take $e$ raw directed occurrences with repeats, no loops, a supplied permutation of $n$ vertices and signed integer role weights of magnitude at most $M\ge1$. Both orientations at every dyadic split have rational rank at most $r\ge1$. Write

$$
 \beta(x)=\lceil\log_2(x+1)\rceil,\quad k=\lfloor p/2\rfloor,\quad
 T(r)=\lceil r^{p-k/5}\rceil,\quad Q=er+(n+1)T(r),\quad
 \lambda=2+\beta(n+e+1)+\beta(M).
$$

The written result is $O_p(Q\lambda^{p+10})$ random-access bit operations, charging addresses and data, for the signed injection sum and every weighted role pin. The algorithm needs neither a rank input nor a supplied program. It uses the supplied order throughout. There is no claim about finding an order, extending the bound to the other patterns in this PR or implementing the earlier doubled compiler within this time.

* Merge the middle roles by set partitions and weight each block of size $a$ by $(-1)^{a-1}(a-1)!$. This removes coincidences in every characteristic. Looplessness excludes endpoint coincidences with a middle, and sibling rectangles separate the endpoints. There are at most $p!$ partitions.
* Sort the occurrence keys by permutation positions, skip repeats, and keep outgoing targets and row boundaries. Sort the active column hits in each merge batch. Replay the chosen pivots to materialize both thin factors, allowing rank drops at individual primes. Form both projections by scattering and gathering along outgoing rows. Inherited pairs keep their own parent stride. Dummy roles have unit dot product whenever the coordinate width is positive.
* The direct and moment branches write fresh values. A six-word record contains the prior link, two parent addresses, a tag or coefficient, the value and its adjoint. The backward loop can skip intervening arrays. It performs two successive increments even on coincident parents. [StoredUniform.sweep_spec and pin](lean/MathProofs/DyadicRank/StoredUniformSweep.lean) assume the fresh-record and tangent invariants. They target the pairing identity and the value-scaled derivative.
* [Tile accounting](lean/MathProofs/DyadicRank/StoredUniformSquare.lean) gives at most $443\cdot48^m$ words including padding for side $4^m$. Write $h=\lceil\log_2 n\rceil$ with zero at zero, $H=h+2$ and $S=(p+2)n$. The [reserve target](lean/MathProofs/DyadicRank/StoredUniformHeap.lean) gives $2308+2S+p!\,Q\cdot\mathrm{heapRate}(p,h)$ words beyond the persistent prefix. The written argument bounds that rate by $10^7(p+1)H^{p+2}$. It retains even dead arrays until a prime ends. For address precision alone replace $r$ by $\max(1,n)$ and bound $T(r)$ by $r^p$.
* Counting an inverse as one step, the written enumeration uses $O_p(Q\lambda^{p+3})$ steps across all primes. With $O_p(\lambda^2)$ bits per word, allow $O_p(\lambda^7)$ bit operations per step including inversion by powering. The final signed replies use the in-place CRT method below. Sum the pins of any one role to obtain the total.

The resource inequalities and reverse identity are separate targets. The source still lacks the proof that construction from the interleaved file produces a valid trace for the signed polynomial, realizes the allocation ledger and refines all loops to the claimed bit cost. The finite checks use host control and arithmetic.

### Sizing and operand generation on the doubled route

For Sections 574–575 supply the promised file of Section 559, $n,p,r,M$ and its length $D$. Recover $e$ from the frame. [StoredCapacity.scales_spec](lean/MathProofs/DyadicRank/StoredCapacityRadicals.lean) uses the least $i$ with $X\le i^5$ at $X=r^{5p-k}$ and $X=(4(10000(b+1)+2))^5 2^{28}$ for residue width $b$. These compute the two ceilings in the Section 533 allowance. [StoredCapacity.run_spec](lean/MathProofs/DyadicRank/StoredCapacityRun.lean) targets a fresh slab, packet and separate answer bank with an initial zero prime word. For combined length $T_0$, [initialization](lean/MathProofs/DyadicRank/StoredCapacityQuota.lean) costs at most $T_0(3\beta(T_0)+3)+3(\beta(T_0)+1)$. Add the searches and prime bits separately. Remaining scalar sizing and the underlying allocator are outside these charges.

Sections 576–577 [scatter](lean/MathProofs/DyadicRank/StoredOperandCut.lean) the retained terms by vertex. A [guarded probe](lean/MathProofs/DyadicRank/StoredOperandProbe.lean) consults the original shore root before reading a partial array. A projection skips misses and includes zero coefficients on hits. [Indexed reversed rows](lean/MathProofs/DyadicRank/StoredOperandIndex.lean) start from prepared distinct lists. Given matching descriptors, [StoredOperand.table_spec](lean/MathProofs/DyadicRank/StoredOperandTable.lean) targets exactly `StoredLayer.stream (StoredNet.flatten (StoredBuild.bank s t R a))`. The bound is $2pR$ times the sum of the per-vertex prices over the two shores. With depth $d$, scatter rate $C_b$ and row rate $U$ of Section 577, the [access allowance](lean/MathProofs/DyadicRank/StoredOperandBudget.lean) is $Q[4dC_b+8dp(d+2)U]$. On doubling use the new widths, $d+1$ and $4Q$. Preparing the rows and roots, generating descriptors, traversing the table, emitting digits and consuming the stream still need a common implementation and charge. List concatenation specifies the order only.

### Absolute playback through signed readback

Sections 578–579 start with the encoded graph, supplied order, packed weights, directory and compiler workspace. Let $B=(nM)^{p+2}$, $t=\beta(2B)$, $K=bt+1$ and $w=\beta(B)+1$. Keep one $K$-bit word per site in span seven. For each prime $q$, a point query in span five yields the weighted residue $y$. Replace the old word $x$ by $x+m((y+B-x)m^{-1}\bmod q)$ for the previous product $m$. [StoredFinish.playback_good](lean/MathProofs/DyadicRank/StoredFinishPlayback.lean) targets stability under these writes. When the common product exceeds $2B$, [compact and query](lean/MathProofs/DyadicRank/StoredFinishCompact.lean) at width $w$, reading each old word in full before any overlapping write. This releases $S(K-w)$ live bits.

For absolute address width $A$ set $D_i(v)=6(i+1)+(2A+1)(v+1)$, $Y=D_5(b)$, $V=D_7(K)$ and $W=D_7(w)$. With opening allowance $U$ from Section 569, [StoredFinish.selected_spec](lean/MathProofs/DyadicRank/StoredFinishSelected.lean) targets installation plus

$$
 t[U+S(V+Y+V)]+S(V+W)
$$

and $W$ per final read. [Arithmetic columns](lean/MathProofs/DyadicRank/StoredFinishColumns.lean) are separate. The supplier still uses logical compiler storage. The physical suffix excludes screening, compilation, conversion of weights, local offsets and control. The earlier sizing target retains a separate answer bank. This does not close physical allocation and control for the whole doubled compiler.

### Verification boundary for tranche 109

Lean and test sources at `16c13abd11e0b69bdb84c28f7f9b9edf391b4a13`. Family tree `f5eddd4839b169257b8f8bdbf7e570fd19fd21e3`, umbrella blob `89bce9d82a32bd68908135face5bf12cd50e5d4c`, audit blob `702e0fe9acb2590de0d5f5d105f88283de402943`. The lane reported `memory.max = 12884901888` bytes and preflight `MemAvailable = 22797480 kB`. The required `-M24576` exceeds the 12 GiB cgroup and host availability was below the 28 GiB threshold. No Lean invocation, substitute cap, fresh build, axiom report or kernel replay. All 151 new modules since [tranche 105](#tranche-105-on-bakkie) are **UNVERIFIED**.

| Static check | Evidence |
|---|---|
| [Aggregate](lean/MathProofs/DyadicRank.lean) and [serial order](#tranche-26-evidence-at-the-previous-head) | All 2,133 family modules occur once. All 3,243 internal import edges point to earlier modules. The 2,025 direct imports reach the entire family. |
| [Audit source](lean/DyadicRankAudit.lean) | 7,030 explicit queries, 6,996 distinct. Each of the 101 new theorem names occurs once. Expected module count 2,134 with the umbrella. |
| Raw scan | Balanced comments and delimiters in 2,136 files including the umbrella, audit and research copy. No whole-word hits for `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or `csimp`. |

The outstanding replay requires a fresh build with pinned dependencies, trust zero and warnings as errors, explicit axiom reports and declaration audit limited to `propext`, `Classical.choice` and `Quot.sound`, the negative control and direct kernel replay. The static checks establish neither elaboration nor dependencies on axioms.

**Paper.** Revision `a616ded6aecd12a2c9e374d56e664e96500fb2bc` adds Sections 574–589. Two fresh offline Tectonic 0.17.0 renders and the 1,682,979-byte repository PDF agree byte for byte. All three passed `--check` via the libqpdf 29 job API. All 24 fonts are embedded. The fresh logs show no overfull or underfull boxes. Layout text of pages 1–577 matches the incoming PDF. Checked the headings and page numbers and visually inspected pages 578–593. Used the [cached render settings](preprints/dyadic-rank/README.md#reproduction) with private scratch, about 99.8 GiB free, below the example's 100 GiB disk check.

- [paper.tex](preprints/dyadic-rank/paper.tex) SHA-256 `15f47c56f65d68d5f66ae926969af83216194d6d01158f1e6af6bfa2f1250690`
- [paper.pdf](preprints/dyadic-rank/paper.pdf) SHA-256 `00be9cb84945ca5ceee1017881ee8df724cb3a79a010b693bf979dcd77a653b0`

## Tranche 108 on nibbles

**PARTIAL · New Lean UNVERIFIED.** Started on nibbles on 2026-12-30 at clean fetched draft head `1aa56b0a83898ff8f7ef02ad309e35291d303b5d`. Both incoming build checks were queued. [Five new finite checks and nine reruns](#tranche-108-checks) passed. The [proof map](lean/docs/dyadic-rank.md) links all 47 additions. The bounds below are written arguments and targets of unbuilt source.

### Compact input and storage

Keep the loopless directed input, both rational sibling ranks at most $r\ge1$, $p\ge3$, signed magnitudes at most $M\ge1$, prime state and output capacity of Section 556. In Sections 559–561 the reader gets an exact immutable file of $D$ bits, dimensions, widths, and dirty banks. The graph, order, raw occurrence count and signed rows are absent from the run arguments. Put $S=(2+p)n$, $h=\beta(M)$, $w=\beta(n)$, $V=S(h+1)$ and $d=\max(1,2w)$. Supply $B$ with $2+p,n,h+1,d,D,V<2^B$.

* [Framing](lean/MathProofs/DyadicRank/StoredAcquireFrame.lean) computes $V$, rejects a short prefix and divides $D-V$ by $d$. Require zero remainder and quotient $K\ge n$. Use $e=K-n$. The charge is $4B^2+5B+B(B+1)+4$, or $4B^2+B+1$ on a short prefix.
* [Weight validation](lean/MathProofs/DyadicRank/StoredAcquireWeights.lean) rejects negative zero and magnitudes over $M$. With $F_a(t)=t(2a+1)+a$ the price is $T_w=S(F_B(h+1)+2h+4+B+2)+1$.
* [Acquisition](lean/MathProofs/DyadicRank/StoredAcquireGraph.lean) reads the interleaved pairs backwards and inserts only after testing $x\le n$, $y<n$ and $x\ne y$. The final row has length $n$. The packet reader checks its permutation. With $A$ from Section 547 and setup, clear and insert prices $S_0,Z,I$ from Section 548, $T_p=S_0+Z+K(2F_B(w)+5w+A+8+I+A+1)+2A+3$.
* [StoredAcquire.run_spec](lean/MathProofs/DyadicRank/StoredAcquireRun.lean) uses the Section 556 signed bound at weight offset zero. Replace the earlier expansion price by framing plus $T_w+T_p+(\beta(C)+2)+2(\beta(C')+2)+6$ for slab and packet capacities $C,C'$. Retain the stamp, linked read, order check and installation. The promised inputs give the stable packet and weighted replies at $C\ge\max(U,H)$ with sufficient packet space. The theorem assumes the images and rank bound. It does not certify all rejected files.

### Tensor digits and one saved callee

Sections 562–563 convert the packed left, right and output digits at an odd prime $q\le2^b$. The [output decoder](lean/MathProofs/DyadicRank/StoredCoeffHalf.lean) uses four halvings, adding $q$ to an odd residue before each shift. The three costs are $12,8,24$ times $b+1$ adder columns. A [numeral](lean/MathProofs/DyadicRank/StoredCoeffDigits.lean) uses at least $4b+1$ gates plus four for the rest of a mixture term. The column cost is at most six times its gate count. With $f=p!$, the Section 533 program allowance $L$ and $J=\lfloor L/f\rfloor$, [StoredCoeff.selected_spec](lean/MathProofs/DyadicRank/StoredCoeffSigned.lean) targets $6J$ for one local image or $6L$ across $f$ regenerations. Digit selection, non-mixture coefficients and other token sources still need a full charge.

For $n>0$ let the independent doubled-host program $P$ have $D=2S+P.k+1$ registers and $t$ records including the stop. Use $c(x)=\lceil\log_2 x\rceil$ for $x>0$. [Scratch sizing](lean/MathProofs/DyadicRank/StoredTransitSize.lean) starts at $s_0=2D+3\cdot2^p$ and takes $s_{j+1}=(j+1)s_j+2$. Given $s_0$, use $p(2\beta(L)^2+\beta(L))$ columns to obtain $s_p$. Set $a=c(D)$ and $w=c(S+s_p)$. Section 555 gives $D+t+1\le J$. The [relocator](lean/MathProofs/DyadicRank/StoredTransitRecord.lean) adds $S+\sigma+1$ to all three local numbers at frame offset $\sigma$. It suppresses each local stop.

Write $a_*=c(2S+J)$, $w_*=c(S+L)$ and $B=\beta((J+1)(3+3a_*))$. Put $R(B,t,a,w)=\mathrm{unitFee}(B,t,3+3a)+\beta(t)+3w+5$ as expanded in Section 566. The [closed writer](lean/MathProofs/DyadicRank/StoredTransitBuild.lean) agrees with the collision controller and adds $f(w+tR(B,t,a,w))\le T=L(R(B,J,a_*,w_*)+w_*)$. Since $S\le J$ and $2J\le L$, the [local image](lean/MathProofs/DyadicRank/StoredTransitRoom.lean) fits in the future frame span. Retire it at the global stop.

[StoredTransit.signed](lean/MathProofs/DyadicRank/StoredTransitSigned.lean) uses the supplied ordered host, packed weights and ready banks. For $W=\mathrm{StoredSink.price}$ the added supplier allowance inside `StoredPhysical.charge` per prime is

$$
 W(n,p,L)+W(2n,p,J)+5J(2\beta(J)+7)+6J+T+p(2\beta(L)^2+\beta(L)).
$$

This charges both writers, local wiring, mixture normalization, replay and the scratch recurrence. It does not include full graph compilation. This route is separate from the compact reader.

### Absolute transfer bounds

Keep the Section 550 plan with eight spans, capacity $C$, base $k$ and sufficient room. Write $D_i(z)=(i+1)(\beta(8)+2)+(z+1)(2\beta(C)+1)$. [StoredTransit.pipe_spec](lean/MathProofs/DyadicRank/StoredTransitPorts.lean) transfers one saved body directly from span six into a caller interval in span four for $tD_6(3+3a)+(t-1)D_4(3+3w)$. This includes the outgoing writes.

For $m$ caller records including the stop and $N$ registers, take $w=c(N)$, $X=D_4(3+3w)$, $Y=D_5(b)$ and $Z=D_6(2+3w+2b)$. The [physical opening](lean/MathProofs/DyadicRank/StoredTranslateRun.lean) charges at most

$$
 m(2X+Z)+2NY+m(2Z+3Y)+(m+1)(Z+6Y).
$$

The first term already includes all source writes. The two seeds cover untouched slots too. Take $m=L+1$ and $N=S+L$ for a uniform bound. [StoredTranslate.selected_spec](lean/MathProofs/DyadicRank/StoredTranslateSelected.lean) derives validity and collision emission for the metered compiler on the first four local views. Given the encoded lists, order, rank promise, packed weights and an admissible prime, each subsequent point targets the weighted pin residue for $Y$ in absolute accesses with no further slab change. This price is additional to local arithmetic and addressing. The compiler itself and outer signed recovery still need translation.

### Verification boundary for tranche 108

The Lean revision is `723b0239733a5d482d7e39610fd6d9dd0f28cd12`. Family tree `814f4d8a6c5c0b884dbaa2ebe1f67074ec1a69b5`, umbrella blob `1c2b322d699f692100cf457d01ccdae0c2c42a06`, audit blob `a9b64db2675b5f7f699ee2f56c865be85e0d8f21`. The running lane's cgroup reported `memory.max = 12884901888` bytes. The required `-M24576` exceeds that limit, and available host memory was below the 28 GiB preflight threshold. No Lean invocation, lower cap, fresh build, axiom report or kernel replay. All 117 modules added in tranches 106–108 remain **UNVERIFIED**. The last completed audit is [tranche 105](#tranche-105-on-bakkie).

| Static check | Evidence |
|---|---|
| [Aggregate](lean/MathProofs/DyadicRank.lean) and [serial build order](#tranche-26-evidence-at-the-previous-head) | All 2,099 family sources occur once in the serial order. The 1,991 direct imports reach all of them. All 3,190 internal import edges point to earlier entries. |
| [Audit source](lean/DyadicRankAudit.lean) | 6,929 explicit queries, 6,895 distinct. Each of the 105 added theorem names occurs once. The expected module count is 2,100 including the umbrella. |
| Raw source scan | Balanced comments and delimiters in 2,102 files including aggregate, audit and research copy. No whole-word hits for `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or `csimp`. |

The next capable worker should build all family sources afresh with pinned dependencies, trust zero and warnings as errors, inspect the explicit reports and declaration audit for only `propext`, `Classical.choice` and `Quot.sound`, and rerun the negative control and direct kernel replay. The static checks cannot establish elaboration or axiom dependencies.

**Paper.** Revision `8c870f91121dfde68229e2c8186bdb28a62a5787` adds Sections 559–573. Two fresh offline Tectonic 0.17.0 renders matched each other and the 1,640,522-byte repository PDF byte for byte. Both renders and the repository copy passed the libqpdf 29 job API with `--check`. All 24 fonts are embedded. No overfull or underfull boxes appeared in the logs. Layout text of pages 1–562 matches the incoming PDF exactly. Inspected pages 563–577 and checked each heading and page number. The render used the [cached recipe](preprints/dyadic-rank/README.md#reproduction) in private scratch with about 97 GiB free, below the example's 100 GiB disk check.

- [paper.tex](preprints/dyadic-rank/paper.tex) SHA-256 `ec68b347bb5817b516156744e3a6a8d3ad25738d8833cdccef0be07a5fcaf1af`
- [paper.pdf](preprints/dyadic-rank/paper.pdf) SHA-256 `954283175ea4002ceb91f3fd7bd4bc2b4b8a7fc1f5a38aee96123b1c12aca5f0`

## Tranche 107 on nibbles

**PARTIAL · New Lean UNVERIFIED.** Started on 2026-12-30 at clean fetched draft head `611c0eed8da462342b2daa301e3d9c869f0be326`. Both build checks were queued. The [proof map](lean/docs/dyadic-rank.md) links 38 new modules. [Five new checks and 14 direct reruns](#tranche-107-checks) passed, including a complete unmodified run of the test interrupted in tranche 106. The following are written bounds and Lean source targets. The last completed kernel replay is still [tranche 105](#tranche-105-on-bakkie).

**Input and lifetime.** Retain the Section 533 hypotheses of [tranche 106](#tranche-106-on-nibbles). The $e$ loopless directed occurrences can repeat. The supplied order on $n$ vertices has both directed rational sibling ranks bounded by $r\ge1$. Take $p\ge3$, integer weights of magnitude at most $M\ge1$, the packed weight image, odd prime state, packet capacity and reply space. Let $K=e+n$, $w=\beta(n)$, $\beta(x)=\lceil\log_2(x+1)\rceil$, $A=2(\beta(1+3(n+1+K))+1)$, $s=1+(n+1)A$ and $U=s+K(2A+1)$. Starting at $s$, supply $K$ pairs of $w$-bit words. Filtering on the first word gives each successor list in order and the permutation at row $n$.

[StoredEdge.unpack_spec](lean/MathProofs/DyadicRank/StoredEdgeImage.lean) targets stable expansion in the same bank. Both words are read before any overlapping store. The heads are the only directory. Section 548 gives the expansion price $P$. Once the linked read has populated the packet bank, reuse the entire source for the eight working lengths of sum $H$. The capacity requirement for these two lifetimes is $C\ge\max(U,H)$. This saves $\min(U,H)$ bits. With $U\le C<H$, [run_short](lean/MathProofs/DyadicRank/StoredEdgeRun.lean) targets failure with unchanged reply after consuming the input.

**Storage.** For capacity $C$, $a=\beta(C)$, supplied base and $m$ tagged lengths, [install_spec](lean/MathProofs/DyadicRank/StoredReserveInstall.lean) charges $G=m(4a+7)+a+3$ on failure or $B=G+2a+H(3a+3)+1$ on success. A separate [adaptive program](lean/MathProofs/DyadicRank/StoredReserveTrace.lean) keeps the plan across subsequent commands. Its absolute execution targets the same result and contents, including on branches taken after a read. The transfer rate for $t$ bits at bank $i$ is $D_i(t)=(i+1)(\beta(m)+2)+2a+1+t(2a+1)$. This assumes supplied commands with in-range offsets.

**Controller and field charges.** The [collision machine](lean/MathProofs/DyadicRank/StoredChoiceMachine.lean) uses three phases. Let $I_0=0$, $I_{j+1}=1+(j+1)I_j$, $f=p!$, $E=I_p+f-1$, $v=\beta(p)$, $u=\max(0,2p-2)$ and $\ell=\beta(u)$. Sections 552–553 give a written postfix realization using $W=pv+(2p+u)\ell$ temporary bits plus registers. For $M_*=\sum_{i=1}^p(f-f/i)$ mergers, the digit, endpoint and successor counts are

$$
 N_0=2E+pf,\qquad N_1=6pf+2M_*+2n(pf-M_*),\qquad N_2=2(n+1)M_*.
$$

These give the separate physical transfer price $N_0D_0(v)+N_1D_1(\ell)+N_2D_2(\ell)$ in the first three spans of a plan. The signed source uses the [data allowance](lean/MathProofs/DyadicRank/StoredEdgeBudget.lean) $R_0=pv+(10p+2pn)\ell$ per leaf, plus pushes and pops. It does not implement the postfix memory accesses. To keep those arrays alongside the eight views, Section 556 gives the larger sufficient capacity $\max(U,H+W)$ and a separate installation at base $H$.

For the signed length bound $L$ put $J=\lfloor L/f\rfloor$. The [field pass](lean/MathProofs/DyadicRank/StoredLayerBuilder.lean) connects sites and local numbers using at most two bases at a join. For a nonempty host [selected_spec](lean/MathProofs/DyadicRank/StoredLayerSigned.lean) identifies the doubled-host callee chosen by the metered compiler. Each private initialization, moved call and copy costs at least the callee footprint. Repeating it $f$ times puts that footprint within $J$. Local wiring before relocation is covered by $5J(2\beta(J)+7)$ per leaf, at most $5L(2\beta(J)+7)$ in all.

**Signed accounting.** Use the Section 539 core at scratch base zero, increasing the per-prime allowance by

$$
 (3E+1)+2Ev+f\big(R_0+5J(2\beta(J)+7)\big).
$$

Reserve this also for the empty-host bypass. Write $D$ for the resulting [core](lean/MathProofs/DyadicRank/StoredChoiceDelivery.lean) before the order check and workspace setup. [StoredEdge.run_spec](lean/MathProofs/DyadicRank/StoredEdgeRun.lean) targets acceptance, a signed injection sum at every role and vertex including its own weight, preservation outside the reply, and

$$
 \tau+\mathrm{StoredPhysical.paid}\le D+\mathrm{StoredOrder.fee}+\beta(n)+B+P+X+\mathrm{StoredInput.stamp},
$$

with $B$ at $m=8$ and $X$ from Section 536. This uses the local views after installation. The wiring allowance is supported by a separate equality with the local writer. The signed run has no fused physical field producer.

**Open work.** Unrestricted bit time still requires access beyond the promised images, list and set operations, sizes and backing allocation, live compiler storage and map production, coefficient and operand generation, and remaining control. In particular one must generate the adaptive programs for the signed client and carry the field stream through relocation with its transport costs. The written controller bound stops at token delivery.

**Verification boundary.** The Lean source revision is `f01775b866a73b0653866b1d289d40c8cb75393d`. Family tree `e4402f666c9f31e8db311c8244776eacf84a3ccc`, umbrella blob `8c2ac8944dd3a774781ac835d1573cb5e4596873`, audit blob `2f3166468d7b996728f83caca95643066c8b5e66`. The lane's cgroup `memory.max` was 12,884,901,888 bytes. The required `-M24576` exceeds that limit. No Lean invocation, fresh build, axiom audit or kernel replay ran. No lower cap was used. The 32 modules of tranche 106 also await verification.

| Static check | Result |
|---|---|
| [Umbrella](lean/MathProofs/DyadicRank.lean) and [serial order](#tranche-26-evidence-at-the-previous-head) | All 2,052 family files occur once. The 1,944 direct imports reach every file. All 3,119 internal import edges point to earlier entries. |
| [Audit source](lean/DyadicRankAudit.lean) | 6,824 explicit queries, 6,790 distinct. The 98 appended names match the new theorem statements exactly. The expected module count is 2,053 including the umbrella. |
| Static scan | Balanced delimiters and comments across 2,055 files including umbrella, audit and research copy. No whole-word hits for `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or `csimp`. |

On a worker with the required memory, use the updated serial order with fresh family output and the pinned dependencies. Retain trust zero, warnings as errors, the explicit queries, the declaration audit for only `propext`, `Classical.choice` and `Quot.sound`, the missing-module negative control, and direct kernel replay. The static results cannot establish elaboration or axiom dependencies.

**Paper.** Revision `96a7e96a7b6caace8535d40da9a89e3d01bac35f` adds Sections 547–558. Two [offline Tectonic renders](preprints/dyadic-rank/README.md#reproduction) agree byte for byte with the 1,604,831-byte PDF. Both passed the libqpdf 29 job API with `--check`. All 24 fonts are embedded. The final logs have no box warnings. Layout text from pages 1–550 matches the predecessor. Pages 551–562 have the expected headings and page numbers and were visually inspected.

- [paper.tex](preprints/dyadic-rank/paper.tex) SHA-256 `b8a7b62774a2787158663de3194f67a56bf10decf4d1b78f3a3b9bfa9be5612e`
- [paper.pdf](preprints/dyadic-rank/paper.pdf) SHA-256 `8cd090aeef4e79c0bedc6cf423aad2493b7d2d98c0826238e0efb2a923bbd84c`

## Tranche 106 on nibbles

**PARTIAL · New Lean UNVERIFIED.** Started on 2026-12-30 at clean fetched draft head `b06feb8db6ee1fe1f2b68627a6767e51cbb7e9b9`. Both build checks were queued. The [proof map](lean/docs/dyadic-rank.md) links the 32 new source modules and [five finite checks](#tranche-106-checks). The paper and tests are at `041367834abd9b7b3e66aef85788adb8fd55061e`. The following statements describe written arguments and the targets of the Lean sources.

**Signed interface.** Retain the [tranche 105](#tranche-105-on-bakkie) hypotheses. The directed lists $N$ are loopless with $e$ occurrences on $n$ vertices, repetitions allowed. The order bounds both directed rational sibling ranks by $r\ge1$. Use $p\ge3$, signed integer weights bounded by $M\ge1$, an odd prime state, packet capacity and sufficient weight and output storage. The answer is the signed injection sum at each pinned role and vertex with its own weight included. The caller must preserve all bits outside the reply interval.

Write $\beta(x)=\lceil\log_2(x+1)\rceil$ and $F(A,w)=w(2A+1)+A$. A promised [linked image](lean/MathProofs/DyadicRank/StoredLinkedWrite.lean) carries $n+1$ heads at width $A$, graph rows first and order last. Null is zero. The reader streams every occurrence to the combined image before the prime loop. Its fee adds $X$ to `StoredInput.stamp`. Placing an unshared image from available values adds $Y$.

$$
\begin{aligned}
X&=(n+1)(F(A,A)+A+2)+(e+n)(2F(A,A)+2(A+1)),\\
Y&=(e+n)(2F(A,A)+F(A,1))+(n+1)F(A,A).
\end{aligned}
$$

[StoredPulse.linked_spec](lean/MathProofs/DyadicRank/StoredPulseLinked.lean) targets the linked image, including shared tails, and packed weights. It adds $X$ and the stamp once to `StoredPulse.charge`. [StoredLinked.fromLists_spec](lean/MathProofs/DyadicRank/StoredLinkedLists.lean) also makes the source and packs weights. Its [layout](lean/MathProofs/DyadicRank/StoredLinkedLayout.lean) requires $1+(n+1)A+(e+n)(2A+1)$ bits at $A=2(\beta(1+3(2n+e+1))+1)$. For the latter entry point the target fee, with $B$ as in Section 533, is

$$
\tau+\mathrm{StoredPhysical.paid}(n,p,B)
\le\mathrm{StoredPulse.charge}(n,e,p,r,M,j,l)+\mathrm{StoredOffset.packing}(n,e,p,M,l)+X+Y.
$$

| Sections | Increment and scope |
|---|---|
| 536–537 | [Row induction](lean/MathProofs/DyadicRank/StoredLinkedRow.lean) follows two fields per occurrence and charges every revisit. [Placement](lean/MathProofs/DyadicRank/StoredLinkedPlace.lean) writes the order and rows backwards. The header write preserves the cells. Original value acquisition and the temporary head vector still need access charges. |
| 538–539 | The [consumer](lean/MathProofs/DyadicRank/StoredPulseTree.lean) returns the entering offset, including for nested sums and signs. It needs one $\beta(k)$-bit word at greatest index $k$. The [comparison](lean/MathProofs/DyadicRank/StoredPulseCost.lean) replaces $3L\beta(L)$ in Section 532 with $2(3L+1)$, strictly smaller for $L\ge4$ at fixed other costs. This covers tags, moves and label arithmetic. [Delivery](lean/MathProofs/DyadicRank/StoredPulseDelivery.lean) retains the earlier local wiring allowances. |
| 540 | Written only. At arity $p$ the producer uses $p\beta(p)$ choice bits and replays the path for each leaf. The controller count excludes expanding leaf programs. |
| 541–542 | The [map](lean/MathProofs/DyadicRank/StoredLayerMap.lean) installs every input name. The [table](lean/MathProofs/DyadicRank/StoredLayerTable.lean) prices map accesses, inverse numbering, tags, motion and one frontier addition. At start $s$, size $c$ and output count $o$ the two endpoints are $s+o$ and $s+c$. The writer itself is separate. |
| 543 | [Composition](lean/MathProofs/DyadicRank/StoredLayerSeq.lean) overwrites one dirty map window. For $d$ inputs, $o$ outputs, size $c$, $r$ passes and the [rate](lean/MathProofs/DyadicRank/StoredLayerRate.lean) $T$, the target is $P+oT\le(d+2c+r)T$. The intermediate terms cancel. A [rectangular grid](lean/MathProofs/DyadicRank/StoredLayerGrid.lean) has two passes per rank-48 level plus three. |
| 544–546 | The iterative grid supplier is written only. It takes normalized tensor words. The finite joined example chooses a specific endpoint split. No general signed cost theorem incorporates the grid pass yet. |

**Open cost.** Unrestricted bit time still needs general access to original inputs, list and set processing, storage and access for live producers, coefficient generation and delivery, non-grid wiring and map supply, physical allocation, and remaining compiler control. The linked reader assumes correctly encoded chains. The syntax of the scripts in Lean does not itself supply a physical producer.

**Static evidence and handoff.** The Lean revision is `635ec6dda8d84c8f64ae0b294456e0e46a72cf0d`. The family tree is `1debc9c1977708441c7ef11bf26babf093243f79`, umbrella blob `808251bdbdafef015deda0efd5493998e19891fd` and audit blob `418503e79ec59a7812b5412b31707daa4ce83c6b`. The required `-M24576` exceeds this lane's 12 GiB cgroup limit (12,884,901,888 bytes) and the host's half-RAM rule (32,386,544 KiB total). The available memory also fell short of cap plus 4 GiB. No Lean invocation, fresh build, axiom evaluation or replay took place here. No lower cap was used. The predecessor's 19,129-theorem replay covers the previous sources only.

| Static check | Result |
|---|---|
| [Umbrella](lean/MathProofs/DyadicRank.lean) and serial order | 1,906 distinct direct imports reach all 2,014 family files. All 3,059 internal import edges point to earlier entries in the expanded recipe. Each family file appears once. |
| [Audit](lean/DyadicRankAudit.lean) | 6,726 explicit queries, 6,692 distinct. All 70 named new theorem statements are included. Expected module count including the umbrella is 2,015. This is a source count. The declaration count and actual axiom dependencies await a build. |
| Delimiters and source words | Scanned the family, umbrella, audit and research copy, 2,017 files in all. Delimiters balance. No whole-word matches for `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or `csimp`. |

Use the dependency order in the [serial recipe](#tranche-26-evidence-at-the-previous-head) with the pinned libraries and fresh family output when the required cap is permitted. Check compilation with warnings as errors and trust zero, the explicit queries and all declarations for only `propext`, `Classical.choice` and `Quot.sound`, the missing-module negative control and full kernel replay. Preserve the logs. The static checks alone do not establish elaboration or the axiom result.

**Paper.** Two fresh offline Tectonic 0.17.0 renders matched the committed PDF byte for byte. Both passed the libqpdf 29 job API with `--check`. The 550 letter pages occupy 1,573,794 bytes. All 24 fonts are embedded. The final logs contain no overfull or underfull boxes. Layout text extracted from the first 539 pages matched the predecessor. Pages 540–550 each have their expected heading and page number and were visually checked. See the [reproduction instructions](preprints/dyadic-rank/README.md#reproduction).

- [paper.tex](preprints/dyadic-rank/paper.tex) SHA-256 `6db31c5aff8dc98f2cefe70272e945c88d3bd98b5b2b823a2dc5ad70f33ab7a2`
- [paper.pdf](preprints/dyadic-rank/paper.pdf) SHA-256 `867fbf6e02284de99201a94716215cb9dbc557f3901e5e5830031193d6445b42`

## Tranche 105 on bakkie

**PARTIAL.** Work began on 2026-12-30 at the clean, fetched draft PR head `aff3feee9e54eaf3b10159cbab1e338282784c16`. The workflow was queued. The [proof map](lean/docs/dyadic-rank.md) links 42 additions to Sections 525–535. This extends the [tranche 104 caller](#tranche-104-on-bakkie). The [eight computational checks](#tranche-105-checks) include two new models.

**Signed result.** Let $N$ be loopless successor lists on $n$ vertices with $e$ occurrences, repetitions allowed. Supply an order with both directed rational sibling ranks at most $r\ge1$, take $p\ge3$ and use integer weights of magnitude at most $M\ge1$. Keep the prime state of Section 507, a combined input bank of the Section 518 capacity, weight storage at $l$ and space for $(2+p)n(\beta(B)+1)$ output bits at $j$. Here $B$ is the signed bound, $\beta(t)=\lceil\log_2(t+1)\rceil$ and the recovery offset is zero.

[StoredOffset.run_spec](lean/MathProofs/DyadicRank/StoredOffsetRun.lean) starts with the graph, order and weight images. The order and the eight working banks are no longer arguments to this run. The run accepts and returns the signed sum over injections for each pinned role and vertex, with the pinned weight included. `StoredCover.reply` protects every bit outside the answer interval. For returned fee $\tau$ the bound is

$$\tau+\mathrm{StoredPhysical.paid}(n,p,B)\le\mathrm{StoredOffset.charge}(n,e,p,r,M,j,l).$$

[StoredOffset.fromLists_spec](lean/MathProofs/DyadicRank/StoredOffsetLists.lean) takes raw lists, an order and weight values. It writes both images and adds `StoredOffset.packing` once. The permutation is checked. Correct graph and weight encodings and the rank promise remain hypotheses for the packed result.

| Sections | Verified increment |
|---|---|
| 525–526 | The [two writers](lean/MathProofs/DyadicRank/StoredInputImage.lean) need $(2n+e+1)\beta(n)$ bits in the packet bank. A [seeded countdown](lean/MathProofs/DyadicRank/StoredOrderSeed.lean) clears and marks the first $n$ order bits after reading the order. The [test](lean/MathProofs/DyadicRank/StoredOrderOpen.lean) accepts exactly decoded lists of length $n$ with no repetition. It preserves the graph prefix. Even without a graph promise [rejection](lean/MathProofs/DyadicRank/StoredArenaExecute.lean) preserves the output and costs at most `StoredOrder.fee n e + bits n` before workspace setup. |
| 527–528 | The [compiler counters](lean/MathProofs/DyadicRank/StoredMeterTraversal.lean) recover the pair and filter schedules. For padded size $m=2n$, $E=e+2n$ and $d=h+1$, their bounds are $mdr(r+2)$ and $4d(m+2E)p((d+1)r+1)$. The [installed roots](lean/MathProofs/DyadicRank/StoredMeterImage.lean) price test lists within these counts. [StoredMeter.budget_lt](lean/MathProofs/DyadicRank/StoredMeterSavings.lean) gives a strict saving against `StoredPath.budget` at the same quota, width, root, relocation and local wiring prices. It compares the compiler allowances before adding the offset stack. |
| 529–530 | [Copying](lean/MathProofs/DyadicRank/StoredArenaBanks.lean) recovers eight nonoverlapping intervals of total length $H$ and preserves the suffix. [Fresh setup](lean/MathProofs/DyadicRank/StoredArenaZeroReady.lean) costs $H(3\beta(H)+3)+8(\beta(H)+1)$ and needs no backing input image. [StoredArena.saving](lean/MathProofs/DyadicRank/StoredArenaRun.lean) gives the exact difference $H(\beta(H)+2)$ in the two allowances. These charges start with known sizes. |
| 531–532 | One [offset word](lean/MathProofs/DyadicRank/StoredOffsetWord.lean) composes all ancestral collision shifts. [Saving and restoring](lean/MathProofs/DyadicRank/StoredOffsetSlots.lean) works for arbitrary initial words. For length and scratch count at most $L$ there are at most $(p+1)(p+2)/2$ levels, $2L$ child additions, $3L$ label calculations and $3L$ word transfers. The [writer](lean/MathProofs/DyadicRank/StoredOffsetTraffic.lean) returns the same bank, cursor and writer fee. |
| 533 | [Binding](lean/MathProofs/DyadicRank/StoredOffsetPlan.lean) uses the padded driver selected at the current prime. [Playback](lean/MathProofs/DyadicRank/StoredOffsetFeed.lean) uses the stack writer's actual state. [Delivery](lean/MathProofs/DyadicRank/StoredOffsetDelivery.lean) adds $2L\beta(L)+3L(\beta(L)+1)+3L\beta(L)$ to the metered compiler allowance while retaining the earlier port and local map reserve. |

**Open cost.** These are schedule bounds. The directory read lemma assumes bounded lists of tests at installed roots. The counters do not construct a full physical trace. Access to values supplied to the writers, support preparation, sorting and traversal of lists and sets, storage for intermediate vectors, expressions and live producers, field wiring and the remaining maps still need bounds. Generating sizes and counters, implementing array reservation, stack addresses, return control and other compiler control also remain open. Neither the strict per-prime comparison nor the initialization saving gives unrestricted bit time from the original lists.

**Build evidence.** The Lean revision is `44a6da095f4e1417628ebea218551dd6d6e97967`, family tree `0cdef1db9147e587cebd6177b9e15bc00dcd71f7`, umbrella blob `7724f7e3180671b612819da62fb46a28d4c3e85e` and audit blob `8473780befba2ec6a67122fe1971593800e0b9f4`. The nine external package checkouts were clean at their manifest revisions. The 1,943 inputs before edits matched the previous source manifest, SHA-256 `80b840b7b21f1b14500c8f05b11e42a3bf39c030e736f5d412b6024a807158d9`. A fresh output directory inherited 1,940 unchanged family objects, all checked by SHA-256 against the predecessor build.

Lean 4.35.0 ran serially with `LEAN_NUM_THREADS=1` and `lean -M49152 -DElab.async=false --trust=0 -DwarningAsError=true`. The 42 new modules, umbrella and audit were built afresh. An earlier combined proof reached the 3,200,000 heartbeat limit. Separating the signed delivery result from the packed caller resolved it. All 44 final logs match the source hashes and record exit zero.

The 1,874 direct imports reach all 1,982 family sources with 3,009 internal import edges. The [declaration audit](lean/DyadicRankAudit.lean) including the umbrella reported **1,983 modules, 31,555 declarations and 19,129 theorems**. All 6,656 explicit axiom reports matched by name and multiplicity, covering 6,622 distinct names and all 114 new named theorem statements. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. A whole-word scan of the 1,985 inputs including the umbrella, audit and research copy found no `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or `csimp`.

Source paths in the SHA-256 manifests are relative to the repository, log paths to private scratch and object paths to the output directory. Each line has a digest, two spaces and a path. The inherited object list is sorted by full line.

```text
0806cc53d495665427c83c17e0c2b0caeeb43a287e6dbd85f7e266c0362dd82b  passes.txt
a47e0b21a8a6a7dd735b882394033b9f0b927f6992be4063879fe006adfa37b9  inherited-olean.txt
a3cef6a045fbb247638a5b5b5114c71b77f1cd753de1f825760fa760057ca262  fresh-sources.txt
375e5adbd9cabe8b243d862845559a56f0ca444d223d5a4cd77163b16b7af465  fresh-logs.txt
e5fe1938c7df90bd095b16a6fb73bdcb381b34d89581faec651e396473997dba  logs/DyadicRankAudit.log
```

**Kernel replay.** The missing-module control failed as expected. With 58 direct external imports and no preloaded family modules, the serial driver checked dependencies and replayed all 1,983 modules exactly once. `Lean.Kernel.Environment.replay` covered 30,921 declarations including **all 19,129 theorems**. Every one of the 634 exclusions was a generated `._unsafe_rec` implementation with `unsafe=false partial=true`. The axiom audit included them. The bundled checker separately passed each of the six modules below with its own imports.

```text
addc91ab035a90bacee9e387aebf8139de0aeb4755048174b304f7bb8253c5f0  negative.log
5bae44d2bcf64e56292f7e6bec2bdac7338759b480856af6e98538cc83de3e96  ReplayFamily.lean
876c3c5e0af92fdc53eacdebf9d27d83a7d3691642cc1ac9bcdf5f832f47d4f0  external
3ff6b457eb1ee717d097cab2049055ea089c4301c19cad720f97ee12fc6aba5d  order
140b4302e0903c894d7bbcb86e8e25db1e7b65c1c03dcd7eca6dfac4c3d66ce9  actual
5740f49871c3850d28ab81d975aa24409dd30eb438e324b79ace7e3ead787bd3  replay.log
200eb303f69694f4492ce69057b22c065498fea8cab5221f7229f631147ca5ef  individual.txt
```

**Reproduction.** The [full build recipe](#reproduction-and-evidence) now includes the 62 modules omitted from its tranche 104 version and the 42 new modules. For the serial replay use the [tranche 102 driver](#tranche-102-on-bakkie) in place of the final prefix replay. Change its Python dependency loop header to these two lines and retain the indented `visit(dep)` body. The last 149 direct imports are the additions from tranches 103–105. A separate traversal reproduced the exact replay order.

```python
    todo = sorted(set(deps[:-149])) + deps[-149:] if name == 'MathProofs.DyadicRank' else sorted(set(deps))
    for dep in todo:
```

Use `unless !ci.isUnsafe && ci.isPartial && n.toString.endsWith "._unsafe_rec" do` for the driver exclusion test and `unless count == 1983 && other == 0 do` for its final condition. Require 634 matching exclusions in the shell check and compare the three totals with the audit. Run the individual checks in the same environment, one at a time.

```bash
grep -Fx 'MODULES=1983 DECLARATIONS=31555 THEOREMS=19129 EXCLUDED=634 OTHER=0' "$S/replay.log"
checker="$(lean -M49152 --print-prefix)/src/lean/LeanChecker.lean"
for m in StoredOffsetLists StoredOffsetTraffic StoredArenaRun StoredOrderSeed StoredInputReject StoredMeterSavings; do
  lean -M49152 -j1 --run "$checker" -v "MathProofs.DyadicRank.$m" > "$S/individual-$m.log" 2>&1
  grep -Fx "replaying MathProofs.DyadicRank.$m" "$S/individual-$m.log"
done
(cd "$S" && sha256sum individual-*.log > individual.txt)
```

**Paper.** Commit `3620e2ab1` adds Sections 525–535 to the [source](preprints/dyadic-rank/paper.tex). Two fresh untrusted, cached Tectonic 0.17.0 renders gave byte-identical [539-page PDFs](preprints/dyadic-rank/paper.pdf) of 1,546,198 bytes. Both renders and the repository copy passed `qpdf --check`. All 24 fonts are embedded. The TeX logs contain no box, missing-character or LaTeX warnings. Fontconfig warned about system files `48-guessfamily.conf`, `48-spacing.conf` and `49-sansserif.conf`. Text extraction confirmed the new sections on pages 529–539. Pages 532, 533, 537 and 539 were inspected visually. See the [render recipe and hashes](preprints/dyadic-rank/README.md#reproduction).

## Tranche 104 on bakkie

**PARTIAL.** Work began on 2026-12-30 from the clean, fetched draft PR head `2a147a0d561521f95543abcd08d8ae9a1a0e338c` with CI queued. This extends the [previous signed caller](#tranche-103-on-bakkie). The [proof map](lean/docs/dyadic-rank.md) links all 62 additions. The [finite checks](#tranche-104-checks) include both old and new tests.

**Interface.** [StoredThread.run_spec](lean/MathProofs/DyadicRank/StoredThreadDelivery.lean) takes loopless raw successor lists with repetitions allowed, an order of depth $h$, $p\ge3$, integer weights of magnitude at most $M\ge1$ and $r\ge1$ bounding both directed rational sibling ranks. It assumes the specified capacities for the raw image, weights, directory, temporary bank, compiler workspace, source, playback, recovery and output. Each pinned role and vertex gets its signed sum over injections, including its own weight. `StoredCover.reply` gives the addressed read and preserves the bits outside the answer interval. For run fee $\tau$ the proved inequality is

$$\tau+\operatorname{StoredPhysical.paid}(n,p,B)\le\operatorname{StoredThread.charge}(n,e,h,p,r,M,j,l,i).$$

Here $B$ is the signed bound of Section 507, $e$ counts input occurrences and $j,l,i$ are the output, weight and recovery offsets.

| Sections | What the estimate now includes |
|---|---|
| 513–516 | [Inserting a path](lean/MathProofs/DyadicRank/StoredPathCopy.lean) reads both old child words, appends the replacement and preserves the old roots. [Building a panel](lean/MathProofs/DyadicRank/StoredPathPanel.lean) pays for target masks, linked rows and replaced paths. One root per directed cut is written and consumed in preorder. The candidate pool pays for each linked row through the terminating null. |
| 517–518 | [Two stack passes](lean/MathProofs/DyadicRank/StoredStackRun.lean) recover the same root, heap, frontier and heap fee as recursive insertion. The frame fee is exact. Its bound composes over the routing tree. The caller [reuses the returned bank](lean/MathProofs/DyadicRank/StoredThreadGenerate.lean) for packets. |
| 519–520 | The [source writer](lean/MathProofs/DyadicRank/StoredSinkPrepare.lean) returns the exclusive length at the stop. A literal uses one label calculation, a binary gate three. The [producer](lean/MathProofs/DyadicRank/StoredPathCompile.lean) follows the measured body choice and composes its register maps through the collision wrapper. |
| 521–522 | [Map counts](lean/MathProofs/DyadicRank/StoredSinkLinksFamily.lean) cover the padded call and nested shifts, including zero shifts. The [signed caller](lean/MathProofs/DyadicRank/StoredPathDelivery.lean) charges the writer and a local arithmetic reserve, with no supplied price per emitted instruction. |

**Capacities and charges.** In the notation of Sections 513–522 the two retained banks need $1+R(2A+1)$ and $4mA$ bits. The temporary bank needs $\max(1+w(2A+1),(3E+m+1)\beta(m))$ bits. The frame fee for one insertion is $w(2J+1)$. The combined heap, frame and root write allowance is $3RD+4mF_A(A)$ once. The writer uses the old uniform save allowance. Holding the other allowances fixed removes $\operatorname{requests}(B)L\beta(L+1)$ for the tally. A wider cursor can still be more expensive on a short source. The collision map count is at most $3L(p+1)(p+2)/2$ and its local arithmetic uses the rate of Section 521.

**Open cost.** The estimate scales the working allowance by $3Z+1$ even for work unrelated to path probes. The raw inputs and order are supplied as values. Bound their access and the remaining list and set operations, temporary vectors, live expressions and producers, construction and traversal of maps, field wiring, allocation and compiler control. In particular, pricing register labels, writes and local shifts does not pay for creating every symbolic argument to the producer. The fast rank-dependent bound from raw lists remains open.

**Build evidence.** The Lean revision is `e7b117793ea12d5a315cb816e46edcf6d9efc87e`, family tree `2e7bb1ab918c14f0e08fd96b17dcc58aff828967`, umbrella blob `869354a2afb55bf87bd15422c646f4a8483245f8` and audit blob `2d7afe5eee41ab89f551d409de8ade0440b09e54`. Lean 4.35.0 used `LEAN_NUM_THREADS=1` with `lean -M49152 -DElab.async=false --trust=0 -DwarningAsError=true`. The nine external package checkouts were clean at the manifest revisions. All 1,881 inputs matched the [tranche 103](#tranche-103-on-bakkie) manifest before changes, SHA-256 `b36cb2c739add5960829afbf97d80f845d93c641f2f6f0fb3f9b4295420f66df`. The fresh output tree started with 1,878 unchanged family objects. SHA-256 comparisons confirmed every reused object matched the predecessor build. A serial build compiled the 62 additions, umbrella and audit afresh. All 64 final logs match the current source hashes and record exit zero. The first audit included a query parsed from a prose comment. Three follow-up invocations ended during import loading. The completed run used the corrected audit and took 283 seconds. Removing the stray query and checking against declarations outside comments gives **148** new named theorem statements and matching reports.

The 1,832 direct umbrella imports reach all 1,940 sources through 2,950 internal edges. The [all-declaration audit](lean/DyadicRankAudit.lean) covers 1,941 modules with the umbrella, 30,794 declarations and 18,674 theorems. All 6,542 explicit reports match by name and multiplicity, covering 6,508 distinct names. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. The whole-word scan of 1,943 inputs, including the umbrella, audit and research copy, found no `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or `csimp`.

SHA-256 manifests use two spaces between digest and relative path. Sources are relative to the repository, logs to the private build directory and inherited objects to the build output root. The inherited manifest lists the sorted digest and path lines for the 1,878 reused `.olean` files.

```text
80b840b7b21f1b14500c8f05b11e42a3bf39c030e736f5d412b6024a807158d9  passes.txt
e4b8bb9c405261766340bbc6188fc06747b41d458a5fe19c931d3d78a3518538  inherited-olean.txt
62b88c773d939ed407d5d2ab0ad3b95bc5b2bd1333c46b45c9aa8a993d9ec3ac  fresh-sources.txt
c380ffd7d6b7414976c006cc2bc4b9bb96c0f9edfb203070c694b27d27bfd61e  fresh-logs.txt
74f381ce5fedc474b07cbc6f3a00fa7002ca7736710ecc8bd744849f9ebae479  logs/DyadicRankAudit.log
```

**Kernel replay.** The missing-module control failed as expected. Starting with 58 direct external imports, the serial driver rejected preloaded family modules and checked import order and uniqueness. Its output listed exactly the 1,940 sources and umbrella, once each. Of 30,794 declarations, `Lean.Kernel.Environment.replay` checked 30,177, including **all 18,674 theorems**. The 617 exclusions were generated `._unsafe_rec` implementations, all `unsafe=false partial=true`. The axiom audit covers those declarations too. The bundled checker passed separately on each of the six modules below against its own imports.

```text
addc91ab035a90bacee9e387aebf8139de0aeb4755048174b304f7bb8253c5f0  negative.log
fad035ff99227988e6f824c69efff6f0eb7973e78308dfaa093cedc8ce1bbc1e  ReplayFamily.lean
876c3c5e0af92fdc53eacdebf9d27d83a7d3691642cc1ac9bcdf5f832f47d4f0  external
30822ce66ec902d9593db5a359027a73b70038bc29bc2f5a06499e5467d438cc  order
4016de5b3feeb32985310c425d8af86a69c5927b60c54f6f923ac786fd420992  actual
2ff39f38c19cce09b1639f73f939472b564b6d18900e86db54cdcafbe4125de1  replay.log
8ec60267b43e298703bed355580f0a8407a4e3d18a87d3421bfc36d64e7623d2  individual.txt
```

**Reproduction.** Use the [full build recipe](#reproduction-and-evidence) with `LEAN_NUM_THREADS=1`. For this host use the [tranche 102 serial replay](#tranche-102-on-bakkie) in place of the final prefix replay. Change its dependency loop header as follows, keeping the indented `visit(dep)` body. The last 107 direct imports are the 45 additions from tranche 103 and 62 from tranche 104. This order also matches a separate traversal of the umbrella and source imports.

```python
    todo = sorted(set(deps[:-107])) + deps[-107:] if name == 'MathProofs.DyadicRank' else sorted(set(deps))
    for dep in todo:
```

Use `unless !ci.isUnsafe && ci.isPartial && n.toString.endsWith "._unsafe_rec" do` for the exclusion test and `unless count == 1941 && other == 0 do` for the final condition. Require 617 matching exclusions in the shell check, compare all three census fields with the audit and run the six checks serially in the same environment.

```bash
checker="$(lean -M49152 --print-prefix)/src/lean/LeanChecker.lean"
for m in StoredThreadDelivery StoredPathDelivery StoredStackRun StoredSinkWrapped StoredPathCompile StoredPathInstall; do
  lean -M49152 -j1 --run "$checker" -v "MathProofs.DyadicRank.$m" > "$S/individual-$m.log" 2>&1
  grep -Fx "replaying MathProofs.DyadicRank.$m" "$S/individual-$m.log"
done
(cd "$S" && sha256sum individual-*.log > individual.txt)
```

**Paper.** At `a8fde042e` the [TeX](preprints/dyadic-rank/paper.tex) reaches Section 524. Two fresh cached, untrusted Tectonic 0.17.0 renders produced the same [528-page PDF](preprints/dyadic-rank/paper.pdf) of 1,520,482 bytes. Both renders and the checked-in copy passed `qpdf --check`. All 24 fonts are embedded. The TeX logs showed no box, glyph or LaTeX warnings. Fontconfig warned about the system `49-sansserif.conf`. Text extraction verified Sections 513–524 on pages 517–528. Pages 517, 522, 526 and 528 were also inspected visually. See the [reproduction recipe and hashes](preprints/dyadic-rank/README.md#reproduction).

## Tranche 103 on bakkie

**PARTIAL.** The worktree started clean on 2026-12-30 at `bc7a4415f485c7707e25320682fb991033524035`, the fetched draft PR head. CI was queued. The predecessor's [packed strip theorem](lean/MathProofs/DyadicRank/StoredBankRounds.lean) covered the screened fields. This tranche puts the supplier inside the signed caller and stores the two membership tests in a shared bit directory. The [proof map](lean/docs/dyadic-rank.md) covers all 45 new modules.

**Interface and scope.** [StoredIndex.run_spec](lean/MathProofs/DyadicRank/StoredIndexDelivery.lean) takes loopless adjacency lists with repeats allowed, a supplied order, integer weights bounded in magnitude by $M\ge1$, $p\ge3$ and $r\ge1$ bounding both rational sibling ranks. It assumes the stated capacities for the input, work, directory, source, recovery and output banks. It specializes to the program capacity equal to the original quota times the length coefficient. `StoredCover.reply` gives the signed sum over injections at every pinned role and vertex, its separate read charge and preservation outside the output window. The run charge plus `StoredPhysical.paid` is at most `StoredIndex.charge`.

| Sections | New step in the signed computation |
|---|---|
| 503–504 | Read terminated raw lists from their written image, prepare the two orientations and route once. Overwrite each batch's staged rows with the active keys and positive names. Repeated polls recover negative flags without advancing. |
| 505 | The selected cardinality and final scan length both equal the actual modular rank. This prices the binary requests even on a rank drop. The main bank holds the transform, then one term at a time. |
| 506–507 | Count the two shores and relayed terms before each branch, pass each child its updated count, then tally the generated code starting at one. Both numbering and playback take the measured header. The opening pays generation once, and the next prime receives the updated banks. |
| 508–510 | A source mask distinguishes a present empty row from an absent row. A second trie answers ordered pair queries. The forest writer preserves earlier absolute pointers. Each prime reads the same serial vector of roots. The recursive compiler consumes the right prefix and preserves any remaining views. |
| 511–512 | The [finite checks](#tranche-103-checks) exercise both choices at a rank drop and compare every signed reply with direct enumeration. |

**Open cost.** The index replaces the two binary tests with bit readers. Each has a pointwise physical charge. The generator multiplies the previous schedule charge by one plus the per-position bound and adds a root read. This coarse allowance scales even unrelated work. It does not give a complete machine trace. Preparing and opening ordered keys, routing and forming the logical tries, storing decoded views, temporary sets, cursors, vectors and expressions, allocating space, wiring and remaining control still need full bounds. The emitter takes a price per instruction as a parameter. The raw writer starts with the list values and a supplied order. The target unrestricted bit time remains open.

**Build evidence.** The last Lean commit is `921e1f7bf9f8a39979cd05b51d50cb66b53c1ebb`. The family tree is `51496d1f06d728a3f8dc449ec432c99380f91ee8`, umbrella blob `db317d2470d01a958e50ec19777f824e64d09756` and audit blob `5da59ffee2e434e6a5bdba3372b11c441c12d219`. There are **108** newly written theorem statements and matching axiom queries. The subject of `921e1f7bf` counted the updated module-count line as an extra query.

Lean 4.35.0 used one serial build with `LEAN_NUM_THREADS=1` and `lean -M49152 -DElab.async=false --trust=0 -DwarningAsError=true`. All nine package checkouts were clean at their manifest revisions. The fresh output tree started with the predecessor's 1,833 unchanged family objects, checked against the source hashes from its accepted build. The predecessor manifest SHA-256 is `11ab7315521250f855555dc60e98f200d275ff5287445398727f3046e93b9ebe`. The separate research copy also matched that manifest. This run compiled all 45 additions, the umbrella and the audit afresh. Each of the 47 final logs records the current source digest, command and exit zero. The outer command session later reported status 143 after printing all 47 passes. The accepted per-file logs and output objects were checked separately.

The 1,770 direct umbrella imports cover all 1,878 sources through 2,848 internal edges. The all-declaration [audit](lean/DyadicRankAudit.lean) counted 1,879 modules including the umbrella, 29,787 declarations and 18,211 theorems. All 6,394 explicit reports matched the queries by name and multiplicity, covering 6,360 distinct names. Only `propext`, `Classical.choice` and `Quot.sound` occurred. A whole-word scan of all 1,881 inputs including the audit and research copy found no `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or `csimp`.

The SHA-256 manifests use two spaces between digest and path. Source paths are relative to the repository and log paths to the private build directory.

```text
b36cb2c739add5960829afbf97d80f845d93c641f2f6f0fb3f9b4295420f66df  passes.txt (all 1,881 sources)
6a6223bd391b2564321b4b35abcd27681595446006c1f0e3cb6a4aaf69ddd78d  fresh-sources.txt (47)
f80c724614abe7c8c04e3361b5bb424d5077db0577624694c90e75344e119d94  fresh-logs.txt (47)
33014be8095f83c7d093364204730da141344eba00423c20d1331cc14d4898ea  logs/DyadicRankAudit.log
```

**Kernel replay.** The missing-module control failed as expected. An interrupted run stopped after 100 modules. A new serial run against the same objects completed, with the list of replayed names equal to the family and umbrella exactly once each. It started from the 58 direct external imports, rejected preloaded family modules and checked every dependency before replay. Of 29,787 declarations, `Lean.Kernel.Environment.replay` checked 29,192, including **all 18,211 theorems**. The 595 exclusions were generated `._unsafe_rec` implementations, each `unsafe=false partial=true`. The all-declaration axiom audit includes them. This time `OTHER` tests for exceptions to that observed pattern. It was zero. The bundled checker also passed separately for `StoredIndexDelivery`, `StoredDispatchLists`, `StoredPortsCompile` and `StoredTrieProbe` against their own imports.

```text
addc91ab035a90bacee9e387aebf8139de0aeb4755048174b304f7bb8253c5f0  negative.log
c9a42c80767ac57409253dac9d938993d99b18411a007860ecd96860f427a709  ReplayFamily.lean
876c3c5e0af92fdc53eacdebf9d27d83a7d3691642cc1ac9bcdf5f832f47d4f0  external
cba8a903479e2aa3151145cf21c5cf018e4cd3df4336f0eaa4e21e00fba3cea4  order
9c5d66206b2240d4a9eeaee7ea3a3cf720dfc34b49697bee1289d970040762a2  actual
99a01aebc933967ecba77ec3e832cec302ce8e1a0d29f4c711b2e868354e02ea  replay.log
53cad8ff4fd0d54927eddfb53e56e1ae6ae5a0f47820bf690584cfeca52e6d78  individual.txt
```

**Reproduction.** For a fresh build of all sources use the [full recipe](#reproduction-and-evidence) with `LEAN_NUM_THREADS=1`. Its compile list contains every family source exactly once after its dependencies. On this host replace the final prefix replay with the serial recipe in [tranche 102](#tranche-102-on-bakkie). In that recipe use the following changes to reproduce the current order, checker and exclusion test.

* Replace the loop header `for dep in sorted(set(deps)):` with the two lines below, keeping the indented `visit(dep)` body. This retains the original traversal for the predecessor objects and appends the new imports in dependency order.
* In the Lean driver use `unless !ci.isUnsafe && ci.isPartial && n.toString.endsWith "._unsafe_rec" do` for the exclusion test. Use `unless count == 1879 && other == 0 do` for the final condition. Compare the three census fields with the audit and require **595** matching exclusion lines instead of 577.

```python
    todo = sorted(set(deps[:-45])) + deps[-45:] if name == 'MathProofs.DyadicRank' else sorted(set(deps))
    for dep in todo:
```

Run the four individual checks serially in the same environment after replay.

```bash
checker="$(lean -M49152 --print-prefix)/src/lean/LeanChecker.lean"
for m in StoredIndexDelivery StoredDispatchLists StoredPortsCompile StoredTrieProbe; do
  lean -M49152 -j1 --run "$checker" -v "MathProofs.DyadicRank.$m" > "$S/individual-$m.log" 2>&1
  grep -Fx "replaying MathProofs.DyadicRank.$m" "$S/individual-$m.log"
done
(cd "$S" && sha256sum individual-*.log > individual.txt)
```

**Paper.** [Sections 503–512](preprints/dyadic-rank/paper.tex) and the [516-page PDF](preprints/dyadic-rank/paper.pdf) are at `dfe06492c`. Two clean, cached and untrusted Tectonic 0.17.0 renders were byte-identical at 1,494,734 bytes. All 24 fonts are embedded. Both renders and the committed copy passed `qpdf --check`. Text extraction placed Sections 503–512 on pages 507–516. Both TeX logs were free of box warnings and missing characters. Fontconfig warned about the system `49-sansserif.conf`. See the [recipe and SHA-256 hashes](preprints/dyadic-rank/README.md#reproduction).

## Tranche 102 on bakkie

On 2026-12-30 the worktree started clean at `7db01220176ea96a1b78690b417e5f9a71031f8e`. Lean Action CI was queued. The fresh local build resolved the seven failures in the [tranche 101 record](#tranche-101-resume-on-bakkie).

| Modules | Repair |
|---|---|
| `CompactBoot`, `CompactRead` | Simplify the boot proof and split the read proof by index and width. |
| `MomentPackedBoot`, `MomentPackedPatch`, `MomentRediscoverPlan` | Transport size bounds across writes, identify the initial links pointwise and reduce the rediscovery scores. |
| `SlabNested`, `SlabClaimFee` | Disambiguate nested storage and establish the required fee bound. |

The wider build exposed further proof failures in their dependents. The repairs include explicit induction steps for `MomentPacked.loop_spec`, qualified names, corrected simplifications of successful branches, and arithmetic on lengths and addresses. The initial `MomentPackedLoop` attempt developed heavy swap traffic. Superseded compiler attempts were interrupted as the proofs changed. The explicit loop proof checked on the next attempt. Temporary diagnostics isolated related expensive simplifications in the separator proofs. The final inputs contain no diagnostic markers. The driver retains the earlier diagnostics separately from the logs accepted for the current sources.

**Sections 498–501.** The packed transform itself now supplies the next elimination step. Ripple addition computes both offset vectors. A scan keeps the two banks between keys and recovers the entire transform only after locating a pivot. The charge includes testing the sampled words, normalization, update and replacement. The induction identifies the ordered transcript, including the chosen rows and normalized words. Each merge reuses the two scratch regions. Interpolation uses the last transcript once. With sorted keys and binary entries from the same routed panel, the resulting coefficient words reconstruct the cut. [The finite check](#tranche-102-checks) covers this local cursor scan.

**Section 502.** The addressed variant writes the terminated support rows, polls the heads and advances the cursor vector on each candidate set. The strip construction reads the selected binary rows from the routed panel and takes the other factor from the coefficient words. It processes both directions in postorder, then repeats the traversal in screen order on the same directory. The read charge counts openings, interpolation probes and the selected rows on the actual field plans. A rational rank bound of at least one, a fitting prime width and adequate banks are hypotheses. The cleaned rows, logical orders, temporary vectors, program storage, physical trie representation and remaining controller costs prevent an unrestricted bit-time conclusion. This is a separate supplier of ordered strips. The prior signed caller does not invoke this new supplier.

**Build and audit evidence.** A single dependency-ordered build started with empty family output and the nine existing package checkouts at the manifest revisions. Lean 4.35.0 runs with `-M49152 -DElab.async=false --trust=0 -DwarningAsError=true`. The driver exited with status 143 after 1,786 accepted jobs. With the build lock released, the same build resumed using those matching outputs and logs. The driver admits only jobs whose dependencies passed, with one Lean thread per compiler. It preserves completed outputs through graph extensions, retrying failed files after source edits. The [full recipe](#reproduction-and-evidence) gives the serial order. The private bakkie directory is `~/projects/math/scratch/math-formalize102-182-1QPFDeCl`. It contains `pins.log`, `build.log`, per-file commands, inputs identified by SHA-256, exit codes and timings under `logs/`.

For a smaller check, follow the [scoped recipe](#reproduce-the-scoped-audit) and add `--bank` or `--heads` to each of its three Python commands. The former covers the seven repairs and twelve new modules through `StoredBankPanel`. It checks 828 modules, 18,521 declarations and 10,880 theorems. All 40 explicit axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The latter adds addressed support rows and `StoredBankDirected`. That audit checked 1,055 modules, 20,837 declarations, 12,467 theorems and 43 explicit queries, again using only the three standard axioms.

**Complete family.** The last Lean commit was `acd4acbb4c25add7fc36cd5948d109605d7ad132`. Its family tree is `bee4107f115f56d7812b486a6155be8e9c992a6f`, the umbrella blob is `87756e07a647d3a7915b3c5c38f56d1c62dcc824` and the audit blob is `13eae7e94e15e4caf67e8c03d7b2c6a4e591ee82`. The delta from `7db01220176e` changes 208 existing family files and adds 18 modules with 33 theorems. All 1,833 family modules, `MathProofs.DyadicRank`, `DyadicRankAudit.lean` and the separate research `TaggedBlock.lean` have successful strict build logs matched to the final source hashes. This includes `StoredTraffic.finish_spec`, `StoredHead.deliver` and `StoredBank.screened`.

The umbrella has 1,725 direct family imports. Its closure contains all 1,833 modules through 2,766 internal import edges. The all-declaration audit lists exactly 1,834 module names including the umbrella, 29,044 declarations and 17,835 theorems. All 6,286 explicit `#print axioms` reports for 6,252 distinct names were checked. Only `propext`, `Classical.choice` and `Quot.sound` occurred. A whole-word scan of all 1,836 inputs found no `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or `csimp`. The [proof map](lean/docs/dyadic-rank.md) links each added module. The serial reproduction order covers each source once after its imports.

The SHA-256 manifests below identify the accepted source and log files. The progress log also includes superseded attempts.

```text
ba4030d3f6618bdbb0a12faa1f00f95be9959de34ab3a041e979398310c5c4c2  pins.log
de40ae0cb082fdf4ac3a564ce4574891e31e0617059695b19523af31a086154d  bank.sources
6b03f8fbb547132f821ff7aa641b7da658a97f7e1d8ab09d0c4865adf0c0eab2  BankScope.lean
b8756ed86e1aa20a364a7b111a12b7adf15728c0e42419cdaa40e3cd55922d4c  logs/BankScope.log
a59da35bcca060f80400e6bb5f0490c05dadc957eb8a056ecaa50cd3c71191f1  heads.sources
3af22b88d4be4f56674f8d1a02dce4adf87ad3291ace96f6e120608881910ba5  HeadScope.lean
f747cf52a9a7bd3d24664122c7b72324cca4e7b3cc1a54db4f2a19ff19866528  logs/HeadScope.log
11ab7315521250f855555dc60e98f200d275ff5287445398727f3046e93b9ebe  passes.txt
ddfc5bb2a5a9a7b943677fb40d30f41cb26b47de306c018c3ad761e8366efa9e  logs.txt
004fe4baed3825faeafe24aeacf4f646c9560b2e318bf66dd184c5b8b720591c  logs/DyadicRank.log
42ba3dd67da5e9483a7e55be992841464727d33bc2b9c0d144482084dd6d46f3  logs/DyadicRankAudit.log
2cf7942ba3b4d796eddfa289260238038fece425dce5d2ca3144c09e91773372  build.log
```

**Direct kernel replay.** The missing-module control failed with the expected diagnostic. An initial parallel prefix replay reached the worker's memory pressure threshold and was interrupted. The replacement serial check uses Lean 4.35.0's `Lean.Kernel.Environment.replay` over the same fresh objects. It starts from the 58 distinct direct external imports and rejects any preloaded family module. The 1,834 replayed module names agree exactly with the sources, including the umbrella. The research copy and the audit file were compiled separately.

The first serial run reached the end of the list but failed an additional expectation of zero exclusions. The instrumented rerun enumerated the exclusions. Of 29,044 declarations, the kernel replay routine took 28,467, including all 17,835 theorems. The other 577 were compiler-generated `._unsafe_rec` implementations, each marked `unsafe=false partial=true`. Lean's replay routine skips partial and unsafe constants. The `OTHER` counter below counts exclusions outside the unsafe, non-partial case, so it includes all 577 partial implementations. The all-declaration axiom audit above includes these names.

Lean's bundled `LeanChecker.lean` also passed separately on 28 named modules against their own imports, one at a time. These are the seven inherited failures, all 18 new modules, `StoredTrafficExit`, `StoredHeadDelivery` and `StoredPhysicalRank`. The SHA-256 hashes cover the replay inputs, logs and sorted name list.

```text
addc91ab035a90bacee9e387aebf8139de0aeb4755048174b304f7bb8253c5f0  negative.log
63983c521ef26fe89d413d2ff2b956ba7efdccf27575b61cdc8d23e5bbbe3a8c  named.log
6b8313ac48d95814e14b1ff75a3a91e0811e94f8352f3e558b80903985157533  ReplayFamily.lean
876c3c5e0af92fdc53eacdebf9d27d83a7d3691642cc1ac9bcdf5f832f47d4f0  external
c67e332fd2e9a280a57d882a3bcb84d84240be5d7ef3d6a141e35be258e7aa6a  order
861bce7f1aff12c47c082687d897c1c4806ffdb4e9771a0771de688438badae4  replay.log
03b2d7b6a5ab959a326f927f4986b78ac02accfe8f19f3167bb1e56c3d26a124  actual
```

<details>
<summary>Reproduce the serial kernel replay</summary>

Use the fresh objects from the [full build recipe](#reproduction-and-evidence), with the same `LEAN_PATH`, scratch directory and working directory as the build. The following commands replace the final prefix replay on a memory-constrained host. They use one kernel environment initialized from the union of external imports. This checks the declarations in dependency order, with the earlier declarations available. It does not check import minimality. The strict source builds check each module with its declared imports.

```bash
set -euo pipefail
export LEAN_NUM_THREADS=1
grep -h '^import ' MathProofs/DyadicRank/*.lean |
  awk '$2 !~ /^MathProofs[.]/ {print $2}' | LC_ALL=C sort -u > "$S/external"
python3 -B - > "$S/order" <<'PY'
from pathlib import Path
import re
seen = set()
def visit(name):
    if name in seen:
        return
    path = Path(name.replace('.', '/') + '.lean')
    deps = re.findall(r'^import (MathProofs\.DyadicRank\.\w+)', path.read_text(), re.M)
    for dep in sorted(set(deps)):
        visit(dep)
    seen.add(name)
    print(name)
visit('MathProofs.DyadicRank')
PY
cat > "$S/ReplayFamily.lean" <<'LEAN'
import Lean.CoreM
import Lean.Replay
open Lean

def lines (path : String) : IO (Array Name) := do
  let xs ← IO.FS.lines path
  return xs.map (·.toName)

def main (args : List String) : IO Unit := do
  let [packages, family] := args | throw <| IO.userError "Expected package and family lists"
  initSearchPath (← findSysroot)
  let imports := (← lines packages).map fun n => ({ module := n } : Import)
  let targets ← lines family
  let (_, s) ← importModulesCore imports |>.run
  let env ← finalizeImport s imports {} 0 false false (isModule := true)
  let mut included : NameSet := ∅
  for name in env.header.moduleNames do
    if (`MathProofs.DyadicRank).isPrefixOf name then
      throw <| IO.userError s!"Unexpected base module {name}"
    included := included.insert name
  let mut kernelEnv := env.toKernelEnv
  let mut total := 0
  let mut skipped := 0
  let mut count := 0
  let mut thms := 0
  let mut other := 0
  for name in targets do
    if included.contains name then throw <| IO.userError s!"Already present {name}"
    let file ← findOLean name
    let parts ← readModuleDataParts #[file]
    unless parts.size == 1 do throw <| IO.userError s!"Invalid module {name}"
    let some (data, _) := parts[0]? | throw <| IO.userError s!"No data for {name}"
    for dep in data.imports do
      unless included.contains dep.module do
        throw <| IO.userError s!"Missing {dep.module} before {name}"
    let mut cs : Std.HashMap Name ConstantInfo := {}
    for n in data.constNames, ci in data.constants do
      if ci.isTheorem then thms := thms + 1
      if ci.isUnsafe || ci.isPartial then
        if ci.isTheorem then throw <| IO.userError s!"Skipped theorem {n}"
        skipped := skipped + 1
        IO.println s!"excluded {n} unsafe={ci.isUnsafe} partial={ci.isPartial}"
        unless ci.isUnsafe && !ci.isPartial && n.toString.endsWith "._unsafe_rec" do
          other := other + 1
      cs := cs.insert n ci
    unless cs.size == data.constNames.size && cs.size == data.constants.size do
      throw <| IO.userError s!"Inconsistent declaration list for {name}"
    kernelEnv ← kernelEnv.replay cs
    included := included.insert name
    count := count + 1
    total := total + cs.size
    IO.println s!"replaying {name}"
    if count % 25 == 0 then (← IO.getStdout).flush
  IO.println s!"MODULES={count} DECLARATIONS={total} THEOREMS={thms} EXCLUDED={skipped} OTHER={other}"
  unless count == 1834 && total == 29044 && thms == 17835 && skipped == 577 do
    throw <| IO.userError "Unexpected replay totals"
LEAN
lean -M49152 -j1 --run "$S/ReplayFamily.lean" "$S/external" "$S/order" > "$S/replay.log" 2>&1
tail -1 "$S/replay.log"
test "$(grep -Ec '^excluded [^ ]+\._unsafe_rec unsafe=false partial=true$' "$S/replay.log")" -eq 577
awk '/^replaying / {print $2}' "$S/replay.log" | LC_ALL=C sort > "$S/actual"
find MathProofs/DyadicRank MathProofs/DyadicRank.lean -name '*.lean' |
  sed 's/\.lean$//;s,/,.,g' | LC_ALL=C sort | diff -u - "$S/actual"
```

For the individual checks, use the missing-module control and loop in the [scoped recipe](#reproduce-the-scoped-audit) with `-j1` on the checker. Generate the roots using `--heads` and append these names before the loop.

```bash
printf '%s\n' MathProofs.DyadicRank.Stored{BankStrip,BankHost,BankPrimes,BankRounds,TrafficExit,HeadDelivery,PhysicalRank} >> "$S/roots"
```

</details>

**Paper through Section 502.** Two fresh cached, untrusted Tectonic 0.17.0 runs at `SOURCE_DATE_EPOCH=1797292800` produced the same 506-page, 1,471,194-byte [PDF](preprints/dyadic-rank/paper.pdf). Both and the repository copy passed `qpdf --check`. All 24 fonts are embedded. No box diagnostics or missing characters appeared. Fontconfig warned about the system `49-sansserif.conf` file. See [reproduction and hashes](preprints/dyadic-rank/README.md#reproduction).

## Remaining proof obligations

**After tranche 109.** For the original host, prove that the outgoing scans, modular pivots, moment and direct loops generate a valid fresh trace with the right polynomial in every characteristic. Connect that trace to the heap bound, reverse sweep and signed replies. Verify the complete bit simulation, including enumeration, addressing and control. The written exponent $p-\lfloor p/2\rfloor/5$ uses the fixed rank-48 construction. Extending the result to other supplied multiplication exponents needs its own uniform implementation and bound. For the doubled route, join the file-based sizing and the guarded operand producer to a physically stored compiler with generated descriptors. Charge all remaining tokens, weight accesses and control through the input to the physical suffix. Both routes still require a fresh Lean audit.

**After tranche 108.** The compact reader assumes an exact file end and fitting dimensions. The reuse proof concerns one local source. The absolute transport result covers a single body, and the absolute playback result starts from issued code. The next integration needs to generate those ports throughout the actual compiler, from sizing the requests and holding the live producer state through collision control, all remaining operands, weights, outer CRT and output. The earlier obligations below describe the broader target.

The front claim in [parallel paths](research/rational-parallel-path-homs/PROOF.md) is deterministic $\widetilde O(mr+nr^E)$ bit time for fixed $p\ge3$, including true $K_{2,p}$ injections, signed/list weights and role profiles. For theta this is $\widetilde O(mr+nr^w)$. Here $w\in[2,3]$ must be a realizable uniform exact square multiplication exponent for the required fields, allowing any stipulated exponent slack. To obtain this conclusion all of the following are still needed.

1. Verify the packed archive and both traversals. Complete the charges for selection metadata, square-product storage and table indexing. The new board path avoids the dense support scan by using the measured overlap rectangle. Implement and charge the remaining trial enumeration, flag production, index lookup and filtering. Account for input and order access, physical allocation, headers, interning, enumeration, slicing, scattering, packing, repeated array reads, temporary storage, addresses and control. The shared selection arrays remove repeated host queries across prime trials. Supply uniform rank, determinant, adjugate and square-product algorithms at the stipulated exponent, including singular characteristics. The word proofs here cover selection and product arithmetic at exponent three, the Gram entries of the plan at the price of a counter given the membership bits, the tile products of the integer projection with the adjugates at the characteristics coprime to the Gram determinant, and the determinant and the inverse at exponent three (Sections 30 and 31). The words fed at the reconstruction characteristics are reconstructed into the stored integer projections per entry by the mixed-radix signed CRT of Section 17, within the CRT price, once per factor (Sections 29 and 32), and the adjugate charge is stated once per factor. Row replacement handles singular characteristics at fifth degree (Section 31). Section 33 handles all adjugates on supplied residue words at exponent three. The smaller exponent in Section 36 applies to supplied word grids. Section 39 removes the pivot promise for rank and generalized inversion on dyadic squares and handles binary determinants and adjugates. Section 40 handles arbitrary rectangles and returns original pivot IDs. Sections 41 and 42 supply the unrestricted odd-prime arithmetic schedule and a separate ballot on indexed squares. Section 43 counts the scans and sign operations and transports the returned basis through signed board storage. Sections 44–45 supply stable gathering from flags, the uniform feeds, the exclusion product and both traversals for these bases. Section 46 gives the cubic reference per prime and forms the selected product with the framed rate. Sections 47–48 give the odd-prime board divisor. Sections 49–214 await verification. Sections 49–60 combine the integer archive and framed product with schoolbook queries or a blocked traversal using $w=14/5$. Sections 61–64 retain overlap counts for modular projection by adjugates. Sections 65–68 add offset construction and direct entry access, then use the screened inverse and count logical transfers in the shared products. Sections 69–72 materialize the projection subproducts, specify scratch frames and include their cursor columns. Sections 73–76 assign addresses to the projection grid and retained answers and charge carry checks. Sections 77–80 place the inverse intermediates, emit and check stack moves, initialize the array and open signed queries from retained answers. Sections 81–84 measure the peak online, bound the pending calls and separate the rank dependence of the opening fee. Sections 85–88 bound the raw answers, pack them with one checked cursor and add the two-array storage and copy charge. Sections 89–92 reserve space from the largest rectangle during tape sizing. Sections 93–96 initialize one workspace with a checked cursor and pass it across primes. The signed solver reads each current prefix before the next projection. It needs neither a plan survey nor a copy of the answers. Sections 97–100 use a forward prime writer and a reverse cursor, with the CRT and workspace invariants at each call boundary. Sections 101–104 remove the fuel and running charges from the prime loop, bound the wide update outputs and give a packed restart at every cut. Sections 105–108 reuse the freed prime slots for the CRT fields. Sections 109–112 implement the variable shifts and charge routing through a full-word port. Sections 113–115 count binary copies and shifts for a separate prime register with an explicit phase reset. The alternative low-block schedule still needs its own routing and addressing costs. Account for fan-out, fixed wiring, reset and peak circuit storage. Verify these sources and the writer, inverse and rectangular charges. Implement the remaining index maps, data-pass control, address arithmetic and physical memory. The alternative exact survey still needs plan construction and continuation storage. Bound peak workspace for the whole program. Connect the ballot inverse reservation to the binary lift implementation, charge coefficient decoding, rank tallies, flag generation and prefix reads, and address exponents beyond the fixed square routines. Section 6 now covers the grid arithmetic and readback for one supplied rectangular multiply-add at each split at exponent three. It leaves operand construction and memory costs open.
2. Sections 25 to 27 form the product tree, the remainders and the exclusion product at the rates $2400N(c(N)+2)^2$ and $\delta_F$, with the memory traffic, addresses, control steps and frame stack of both recursions charged in Section 27 and the layout, traffic, addresses and loop control of the trees in Section 24. Shifts, constants, bit lengths, word selection and wiring are not charged, and the frames are a charge on a schedule. Section 6 now derives the width and charges the list count, child lengths, power loops, stopping tests and regime comparisons. Section 37 charges the width arithmetic. Section 38 counts bits on canonical lists. Reading delimiters and materializing the plan in memory remain open. Implement remaining thresholds and account for the complete sieve controller, storage and traffic internal to the screen, integration of any singular adjugates used at the target exponent, field operations and output conversion; the reconstruction of the stored tables from the fed words is charged within the CRT price (Section 29), the stored strips are reduced once for the whole run to the words of every chosen prime, by the cheaper of the remainder tree and the direct reduction on words, whose traffic, addresses and control are charged (Section 32), and every residue can reduce them directly with that layout (`Hier.runDirectColumns_le_budget`). The reconstruction of the stored table and the arrays of the remainder-tree route now carry the layout of their accesses, and the choice between the two routes of the shared reduction is made by the laid bounds (Section 32). Integrate the proved CRT arithmetic with these stages and account for shifts, wiring, word selection and the remaining memory and control: the plan, the words formed from the residues and the other regime selections. Charge shared work once in an actual program and prove the end-to-end bit bound.
3. The traversal of the stored hierarchy, which is the leaf computation of the integer sieve and of the field sieve, now has a proved count of ring operations at the schoolbook exponent and a column price per operation (Section 28). The support probes, the modular eliminations, the tile products of the projection and the path construction of the same per-residue bound are now charged in columns and residue words, the plan of the host is charged once and every residue of the signed run stays within a residue budget (Section 29), the determinant and the inverse are implemented on residue words and the adjugates are built at the characteristics coprime to the Gram determinant, whose lists avoid it (Sections 30 and 31); the trie lookups of the membership bits are charged at one column per node of a read, the pivots are found by zero tests of the adder in explicit orders (Sections 30 and 31), the stored strips are reduced once for the whole run by the cheaper of the remainder trees and the direct reduction on words with its traffic, addresses and control, the words of each residue are formed from that reduction when there are paths to evaluate, the signed run of at least two residues is within their number times the abstract budget at two rates, with the layout of whichever route the shared reduction takes charged at a rate above two cubes of the word rate plus twice the address width and two, and the run without the sharing at any rate above the plan's word rate and three cubes of the word rate plus twice the address width and two (Section 32), and a singleton with the shared layout fits one budget at twice the plan rate and the same laid price. The separate uniform cubic adjugate is outside that budget. Sections 53–56 include the initial factor and role transfers and the logical merge and scalar transfers. Sections 57–60 add logical operand traffic and the choice of mode and side. Sections 205–206 bound the blocked field budget by a common rank multiplier and carry it through the signed solves. Sections 211–214 extend the bound to the host, framed screening and reconstruction with explicit incidence and row coefficients. Sections 224–227 give explicit digit bounds for these coefficients with the address parameters still free. Derive the required address widths from a concrete layout and prove the asymptotic estimate. Implement the physical arrangement and sharing inside the traversal, then account for the remaining storage, control, output encoding and normalization overhead. The alternative integer sieve still needs implemented signed accumulators and merged rows if that route is used.
4. Construct the short programs of Sections 390–400 uniformly within the target time. The new source gives weight-independent dual semantics and the length bound at every odd prime with exponent 14/5. Sections 401–405 price concrete screening, joint signed recovery, packed records and the output slice. Sections 408–418 give a sparse field schedule and a separate finite search that can bypass enumeration when the walk program fits. They also account for packed register ports, direct staging, site indexing and bias formation. Sections 421–430 add two guarded common programs and price the source bank after numbering. Sections 433–438 cover the increasing tournament using a chain test and shared interval sums. One reverse arc still defeats all three guards at any fixed multiple of the rank-one quota on large enough instances. Sections 439–444 charge register numbering at the source and register boundaries, two packed weight loads and in-place CRT storage. Sections 447–457 bypass the tests, the oversized reference and candidate search with a per-prime cut program. That earlier program can lose a factor $\lceil r^{\lfloor p/2\rfloor/5}\rceil$ without a volume condition. For $3\le p\le11$ Section 458 reduces the missing fast tape to independent middle roles and distinct endpoints. Sections 462–465 extend that reduction to every $p\ge3$ by allowing a doubled host with the same rank bound and at most four times the quota. Sections 470–475 give a separate numbered emitter, independent supplier and all-arity signed caller at the target length. Sections 478–483 and 486 add arithmetic, identifier comparisons, cursor additions and trie paths on the routed schedule, including the projection masks. Sections 487–491 price the addressed row and cursor transfers and the branch decisions. Sections 493–502 charge the transform image, address list, elimination and replay through both directions on every screened field. Sections 503–510 integrate the packed supplier with the signed program, including a terminated input image, sparse packets, the three rectangle counters, a measured record count, absolute trie probes and a sequential root vector. Sections 513–522 build the directory and open linked keys, reuse an insertion stack, return the source length at the stop and price labels, writes and local collision maps. Sections 525–533 read and validate the order in the graph bank, add directory charges from the two compiler counters, prepare eight banks and compute composed collision shifts on a word stack. Bound access to input values supplied to the writers, set and list processing, remaining temporary storage, field wiring and map construction, size arithmetic, allocation, stack addressing and compiler control within the target time. If the host must remain unchanged, the higher surviving lengths outside Section 458 still need a separate argument. Bound support construction and sorting and shared code generation without repeated expansion. The preparation reserve still includes indexed logical operations. The exhaustive fallback and unbounded walk survey do not meet the target in general. Extend the fast construction to other stipulated realizable exponents. Sections 379–381 give the arithmetic estimate and tape interface. Sections 382–388 supply a different pair program whose staged bound requires an incidence hypothesis. Section 384 rules out using that compiler unchanged for all ranks. Implement the stack, register accesses and field-to-integer reconstruction with explicit bit and address costs. Prove the bit bound for all role-conditioned outputs. The factors now come from the host alone, but the existing verified profile compiler may still enumerate $n^h$ assignments. Section 116 gives a separate injection algorithm via repeated pinned solves. Sections 117–120 share preparation, screening, openings, prime delivery and the modulus product, then copy a staged signed array. Sections 121–124 share CRT digit preparation, charge extra binary copies, reject impossible inputs and enumerate active pins of representative middle rows and both endpoints. Each retained pin still incurs a field query per prime. Account for pivot selection, representative tables, pin masks, indexing, staging and remaining distribution of shared values. Sections 125–128 use a different tape with one reverse pass per prime. Sections 129–132 split it into pair segments, reuse two register files and a bounded stack, and count their logical transfers and cursor operations. Sections 133–136 emit and fetch instructions in the frame store, encode the three literal values and measure the least capacity for that layout. Sections 137–140 discover eligible pairs from directed walks, construct expression trees in list order and charge logical tree transfers. Sections 141–144 precompute a template for each arity and use checked image arrays to size and emit the same programs without a stored forest. Sections 145–148 pack the jobs into a single directory and image array. They charge outer cursor control during prime sweeps and measure capacity while packing. Sections 149–152 replace discovery events, bucket lists and the host-wide job list with one reusable table and two arrays for the current source. Sections 153–156 stage a raw row and index both hops with forward interval scans. Sections 157–160 accept the first occurrence directly, avoid a supplied raw width, size the packed store from a longest retained list and skip compilation when no pair survives. Sections 161–164 give the forward neighbor array a checked growth policy and charge copying and simultaneous blocks. Sections 165–168 measure the largest source by first-hop reads, reuse two fixed scratch arrays and charge the sizing pass, initial fills and cursor resets. Sections 169–172 grow both packed blocks, bound their overlap during each type of move and retain the live cursors for charging and readback. Sections 173–176 count through the heads, check both capacities and replay into fixed banks with an untouched suffix in each. Fresh banks occupy exactly the two live lengths. Sections 177–180 allocate within two supplied banks, restore earlier intervals on return and characterize the free lengths needed by sequential and nested calls. Sections 181–184 add first fit and arbitrary release within supplied banks. The bitmap and slot records preserve live signed readers across edits to other slots. Sections 185–188 use the live interval lengths to size both banks, initialize payload and metadata arrays, find the first vacant slot, charge full-table rejection and reuse the heap across a batch. Sections 189–192 instead separate the page number from the local ports, reserve a universal page per simultaneous request, encode all five page arrays and resume signed calls after arbitrary changes to other pages. Sections 193–196 give the word store a contiguous region in a supplied bit array. They count its bit probes and return the region when it is empty and at the frontier. Sections 197–200 construct the initial bank and also allow growing arrays for arbitrary interleaved graph orders with no preset concurrency limit. Each order retains its peak slot count. Sections 201–204 give an alternative fixed capacity shared by different orders. They count directory probes and relocation within two bit arrays, give exact sizing for a history and check the total using a carry. Sections 207–210 place the two arrays together in one finite memory, check absolute addresses for reservation, initialization, preflight and return, and bound all pool probes through a fresh signed call. Sections 206 and 214 retain an input and field charge for each representative pin on the earlier blocked path. Sections 215–220 start the pool from an empty array, grow it with separately addressed blocks, relocate the live words and resume a suspended signed call. Sections 221–223 give a directed degree filter and charge each surviving pin separately. Sections 228–230 move the live data and directory in a single bank and include the fixed-port reservation cost. Sections 231–234 use a supplied symmetry to share pins and give a checked one-pin case. General inputs can still admit linearly many pins for fixed arity. Sections 235–238 back one compact pool with a blank sequential tape. Sections 239–242 bound a separate template sweep for all roles, with an excess term when the walk test fails. Sections 243–246 admit arbitrary tape capacities and recover an earlier page after refusal. Sections 247–254 use filtered walks or endpoint classes and retain an excess even for some rank-one inputs. Sections 255–257 meter a separate tape for the bias and use the addressable prefix after overflow. Sections 258–264 charge a single formula from local sibling signatures, with exponential rank dependence. Sections 265–274 add the one-tape page layout and a separate logical writer for active reports. Sections 275–283 back the inter-prime state and signed delivery of that writer with two finite tapes, conditional on capacity. The local bound requires an additional cut hypothesis. Sections 284–291 reuse one prefix and choose among three routes. Their rank estimate still needs a bound on at least one count. Sections 292–300 store the waiting left rows on that prefix and add a fourth count from surviving classes. The rank estimate still needs a small count or a suitable trace cover. Sections 301–312 store the returning row and reuse a three-field record slot. Sections 313–322 reuse one prefix across two choices and merge their images. Sections 323–332 discover an eligible partition and transfer three columns through the answer prefix. Sections 333–359 choose components by their record counts, provide indexed bit storage for the scan and sums, and allow one universal row to be shared. Sections 360–375 generate the component field addresses, count distinct outdegrees on a mark array and compare seven calls sharing an arbitrary set of universal vertices. The residual still needs a small count or a suitable subtree cover in the given order. Prove the structural hypotheses for the written examples and obtain an unrestricted estimate. Implement and charge the bidirectional input supply, construction of the hit list, layout parameters, other address generation, staging of input summands, changes of representation and remaining survey control. The dictionaries, arithmetic and remaining solver buffers still need physical costs. Complete the physical costs of report enumeration, mask construction, formula generation and sizing, and the shared level directory. Charge the external input interface, storage for the rest of the solver, physical backing on the array paths, raw block supply and retirement on the replacement path, selection and conversion of changing address widths, remaining directory control and absolute address arithmetic, page encoding and decoding, plan computation and validation, failures outside the shared plan's length limits, suspended calls, accounting counters and the outer batch controller. Complete the costs of template generation and decoding, fuel management, shared inputs, register address conversion, physical allocation and wiring. The degree bound can be cubic. Establish the fast rank-dependent joint bound for the field computations.

The other packets add distinct claims. In this table $\Delta$ is maximum degree and all displayed times suppress logarithmic factors. These are obligations in addition to the relevant common steps above.

| Packet | Further claims still outside Lean |
|---|---|
| [Binary C₄](research/c4-hereditary-dyadic-rank/PROOF.md) and [occupied types](research/c4-hereditary-dyadic-rank/occupied-types/PROOF.md) | Implement sparse binary tag discovery and assemble the recursive trace whose corrected value is now verified. Implement histogram construction, storage and sparse interning. Prove the discovery, cutoff and evaluation costs for the choice among $S^3,S2^{d_S},m_S q+S q^2$ where $q$ is the smaller occupied count. The global $m+n2^d$ bound uses binary rank, distinct from rational $r$. |
| [One-sided injections](research/c4-hereditary-dyadic-rank/injective-c6/PROOF.md) and [signed rational expansion](research/hierarchical-rational-rank-c6/PROOF.md) | General fixed-pattern injection recursion via one-shore types, unary filters and disjoint images in $m+nQ^{|E(P)|}$ with maximum smaller type count $Q$. The alternate signed expansion needs determinant-scaled coefficients, exact divisions, and polynomial bit bounds multiplying the input and $nr^{|E(P)|}$ terms. |
| [C₆ products](research/hierarchical-exact-c6-products/PROOF.md) and [fast Gram](research/hierarchical-c6-fast-gram/PROOF.md) | `Six.corrected` certifies the 10 loopless quotient types, their coefficients and correction formulas and the agreement with the normalized cycle routine. Compute the scaled products and edge overlaps in the stored hierarchy. Derive $mr+nr^3$ and $mr+nr^w$ bit costs from the new selection, projection and product results, including the common implementation obligations. |
| [Boundary tensors and C₇](research/rational-boundary-tensors-c7/PROOF.md) | `Seven.corrected` certifies the 12 C₇ shapes, their coefficients and diagonal formulas and the agreement with the normalized cycle routine. Ancestor-coordinate tables and elimination width $\kappa(P)$ for $mr+nr^w+nr^{\kappa(P)}$ remain, as does partition inversion for arbitrary patterns. The edge lookups and scaled products must still be computed in the stored hierarchy with the bound $mr+nr^w$. |
| [C₈](research/rational-cut-rank-c8/PROOF.md) | `Eight.corrected` certifies the census of 35 shapes, their coefficients and the agreement with the normalized cycle routine. The elimination widths, the boundary of at most four for 29 shapes, separate identities and fast paired products for the six wider shapes, and $mr+nr^{w+2}$ remain. |
| [Block homomorphisms](research/rational-block-homs/PROOF.md) | Articulation messages, weighted bridge and cycle kernels, maximum block exponent and simultaneous rooted counts for cactus and one-sum patterns in $mr+nr^w$ for cacti. Injective quotients may cease to be cacti. |
| [Certified series-parallel](research/rational-cut-certified-sp/PROOF.md) | Zero-error rank certificates, delayed projection and coarsened arithmetic in expected $m\min(r,\max(1,\Delta))+nr^{w-1}$. Realize the proved width recursion in a coarsened stored hierarchy and prove the replacement $nr^{\kappa(w-1)}$. |
| [Hybrid](research/raw-cut-rank-hybrid-gram/PROOF.md) and [rectangular Gram](research/raw-cut-rank-rectangular-gram/PROOF.md) | Light/heavy postings, verified fresh-prime pivots, success probabilities and expected cost with sparse multiplier $\min(\max(1,\Delta),r^{(w-1)/2})$. The rectangular variant assumes a realizable exponent $\beta$ for shape $(1,k,1)$, $k\ge1$, and needs sparse rank exponent $(\beta-k)/2+\epsilon$ and additive exponent $\beta-1+\epsilon$, including partial tiles. |
| [One-sided Gram](research/rational-cut-one-sided-gram/PROOF.md) | Prove support aggregation and cached merges, exact selection and expected $m+nr^{w-1}+\sum_v T_v$ with the stated posting costs. Verify the connected twin-free family and $21/16$ versus $221/140$ for the specified prior schedule. Neither this nor the rectangular numerical comparisons are lower bounds or verified literature claims. |

The explicit separation families, numerical matrix-multiplication coefficients and comparisons with other algorithms in these packets have no Lean validation here. No unrestricted speedup, timing result or end-to-end implementation follows from this verification.

## Independent checks

### Tranche 110 checks

Python 3.12.3 on nibbles with assertions enabled. Both new tests passed. The last fifteen scripts are unchanged from the incoming head and each reproduced its previously recorded stdout digest. Run from `preprints/dyadic-rank`.

```bash
set -e
for part in bit_words bit_steps; do
  python3 -B "check_cut_$part.py"
done
for part in bank_capacity bank_operands bank_finish uniform_pivot uniform_square uniform \\
    bank_pipeline bank_acquire bank_translate bank_coeff bank_grid bank_layers \\
    bank_choices bank_reserve bank_sink; do
  python3 -B "check_cut_$part.py"
done
```

| New check | Evidence and limits |
|---|---|
| [Bit model](preprints/dyadic-rank/check_cut_bit_words.py) | Widths one to seven, primes from three to below $2^7$, address widths one to three. 12,663 additions, 12,663 multiplications, 71,971 divisions and 1,329 inverses by powering agreed with modular arithmetic; 11,511,152 columns equal the formulas of `StoredBitWords`. Every measured access count is at most the charged cost, with a largest ratio of one. At 168 triples with $w\le\lambda^2$ the charged costs obey the four bounds and the step sum. The integer fifth root of $(4\cdot10002)^5\,2^{28}$ is 1,940,506. The model prices the stated operations only. |
| [Word steps](preprints/dyadic-rank/check_cut_bit_steps.py) | The joined computation of Section 589 with three instrumented parts on the same seven graphs and 112 primes. 38,887 merge sorts took exactly $\lceil\log_2m\rceil$ passes (31,190 passes, 319,520 moves). 38,880 batches at 12,150 directed cuts kept keys below $n^2$, used at most $2m+2a^2+4a$ words and offered at most $2r$ candidates. Replaying each split tree matched every pool with its children's selections. At all 6,390 pairs of a tree depth and a merge depth the shores were disjoint, with candidates at most $n$, cubes at most $4r^2n$, hits at most $e$ and words at most $2e+(4r+4)n$. Every shore's split tree was at most $\lceil\log_2|X|\rceil$ deep. After each prime the heap used was at most the explicit reserve $2308+2S_0+p![Z+2hnH^pT(r)F]$ of Section 585, below the constant of Section 594. The first prefix layout was rejected for an overlapping null cell before the current one passed. Host arithmetic and control; particular traces only. |

The two scripts take about 24 seconds and three minutes on nibbles. They use 64-bit heap cells, host arithmetic and control. They do not certify the asymptotic running time, and the Lean statements of Sections 590–595 are separate targets.

| Script suffix after `check_cut_` | SHA-256 of script | SHA-256 of complete stdout |
|---|---|---|
| `bit_words` | `eb9c66f5ba945a472fa4a292ffc1e0158d1386d2d3790745816b2f5d85747d9a` | `5030a8d1cf0f13caada2791c3be19732ebf7b29719c53a09fad6b03e73408b14` |
| `bit_steps` | `263b1646e2c205c6a259a1447f4aa77ce39de3f26417806fb525f5a74b572846` | `0339503b66d660dc829f045a3846cef907bd6c01749ba465c7134ff02d8c15b6` |
| `bank_capacity` | `f8f43350ea3528cda5e4e95aceb4d7f94d4332c477012178e64b6b002f3fa55d` | `476463662b604b81d68e7a3c71862f13f7cadb2a815e72de6d68a358651c59d7` |
| `bank_operands` | `552aa746690cda13d927e6efb2286a6003b8bb48cef04b395e1cb53255481675` | `1268cefbdd0c03a60fb548ebf74608055cfce3594ccccbe5f9ff70dda40618d1` |
| `bank_finish` | `fbb4bb3cf42539b77c85687031c4678e38303bb14ea2d94d2d7eb03eec7a1a97` | `b906674f000cceb0f758bb97e43383c7ea632b6f85d300d3ab0192341b6e3d28` |
| `uniform_pivot` | `dcd63a07d67f183c3287e787f4687637e4b07a502d253a70885d7200b40379cb` | `d8295da5fd5cdcd542c591afdba4a8867e2627239d2c15566bcc5263e6682aed` |
| `uniform_square` | `d520143c31b6aefab287a73b6e3480081c71bea0afbb1dc6226ff589f613d6c6` | `ae141eec86127e129338bf414c962d4149d87d8e51bd369f9be6c01a593b1ece` |
| `uniform` | `aadf5cd54d687f1cfaa78d444322290f98efc8f8a9a05553063dfe8d162167f6` | `419d5cbbd93b29130163942eba2e97cbc1579c1dc3cabdcb8d8f0e5e67af9132` |
| `bank_pipeline` | `abdf25e1b45f7631f77a1bbba9efadb0140d7bb13883526f81d70a98b56ac458` | `70c1e179363ee1dc5f1c8646a7b26d1fd46a77403f5c650e02cff942259f9a38` |
| `bank_acquire` | `3df2994cdaea44d183190f7892bcea4664745704074cb3b7ab2b3e5fc2b51314` | `035ebd9e0ffed9269b4a498240c80031e3607e0f68fe923d2c8c7b244ebd9513` |
| `bank_translate` | `2e616cdcbfbf3f925c702e1740725064d8413ca5619b6af6a440a571a8ddb1f6` | `ed604abc8a41cb8973def246c64fa15636ed40e1fd2f3a52cf24a07ed9d63b57` |
| `bank_coeff` | `f69e0d6dc9733079ff6beac1f27857a93ae95b0cab72de46bb120241a2da9bcf` | `524fd3024ee6777051fc9396c136804a32291acc762025e8a71bbd89fe729f76` |
| `bank_grid` | `5957132c1f9b8b0aa0276d09a5d6986bdc3f8110b4fd51c1f93cb9ae93d7c8da` | `f81fbc0c355da6506ca6261b1e337261934efc7a73448bc6020af9cb4ed06f25` |
| `bank_layers` | `21d5bb3a49e9950a4bb30e4b6f02df6cdb2734c8704144f5e023cb10a4915d57` | `f0c9e967606b7ae9980915cca207dee3bb8afd34280f9e860ce6ae7d6eca7b2d` |
| `bank_choices` | `286633e44694bc12537c727a7b97ab10cf3d19db7ca20676bb9f0682c5bd87d` | `5d1f7de71bd130f799c8868b1d6ed2fa1f7b439951b441592a3f409c4c23f051a` |
| `bank_reserve` | `b93161269bed57f51880687062a18a36a11d5ab1bdd7fd3ee9583e148f24741c` | `661312cca94d9a46f78857e84d2ca600adfe30abc3fd7813e7528a70a394df6f` |
| `bank_sink` | `9bb55b2abdfe94d99c4f783efed2f05037b7bf3618fdcb24dfdc81cff37c8e31` | `0f78bc19584c79c796614df19820be12e85be57ccf1ad5208d662ca1b9e8cce2` |

### Tranche 109 checks

Python 3.12.3 on nibbles with assertions enabled. All six new tests passed. The hashes below identify the tested files at `16c13abd11e0b69bdb84c28f7f9b9edf391b4a13`. The last nine scripts are unchanged from the incoming head and each reproduced its previously recorded stdout digest. Run from `preprints/dyadic-rank`.

```bash
set -e
for part in bank_capacity bank_operands bank_finish uniform_pivot uniform_square uniform; do
  python3 -B "check_cut_$part.py"
done
for part in pipeline acquire translate coeff grid layers choices reserve sink; do
  python3 -B "check_cut_bank_$part.py"
done
```

| New check | Evidence and limits |
|---|---|
| [Sizing](preprints/dyadic-rank/check_cut_bank_capacity.py) | 96 ripple searches used 472 digits and 4,080,996 columns. A further 305 searches covered fifth-power boundaries. The 1,060 layouts included 48 empty hosts and 8,480 span checks. In 1,029 layouts the slab exceeds 64-bit range. The tests check integer endpoints and rejection one bit short without allocating those banks. |
| [Operands](preprints/dyadic-rank/check_cut_bank_operands.py) | 30 hosts, 300 directed cuts, 197 terms, 734 inherited uses, 866 writes and 507,744 tag comparisons. Of 30,535 probes, 14,685 missed and 6,318 hit zero. Setup cost 103,168 separately. The access cost 230,357,108 fits 3,145,270,303. The doubled comparison used all 30 tables and 1,302 probes. All 14,511 table tags, 9,498 table instructions and 2,487,981 callee instructions matched, including stage boundaries. |
| [Recovery](preprints/dyadic-rank/check_cut_bank_finish.py) | 101 interval cases including 12 empty and 67 equal-width cases, 29,610 wide updates, 7,058 signed reads and 6,804 overlapping replacements. The live prefixes released 42,727 bits. The cost was 93,396,734 access units and 118,820,023 columns. Separately, a ten-input product over seven primes gave ten pins of −48, using 254,710 access units and 432,956 columns. |
| [Pivots](preprints/dyadic-rank/check_cut_uniform_pivot.py) | 1,302 directed cases, 13,656 batches and 31,986 entries checked against dense computation at 3, 5 and 17. There were 213 zero ranks and two rank drops on the four by four all-ones matrix minus the identity modulo three. |
| [Tiles](preprints/dyadic-rank/check_cut_uniform_square.py) | Ten products at 3 and 17, 20 tiles including ten fringe tiles, 332,452 internal records and 21,188 internal pointers. All 80 outputs and 156 partial derivatives agreed with explicit sums. |
| [Original host](preprints/dyadic-rank/check_cut_uniform.py) | Seven graphs, 112 prime rounds, 1,250 partition instances and 12,546,536 operation records. All primals, 3,491 modular adjoints and 163 signed pins matched enumeration. The linked heap counted 145,789,391 reads and 109,237,173 writes. Peak occupancy was 1,747,670 words. |

For the Section 573 dimensions the general allowance uses $Q=58$, $L=1{,}134{,}498{,}872{,}464{,}822{,}392$, slab length 448,127,054,623,604,982,705 bits and a 69-bit address. The [earlier joined example](#tranche-108-checks) uses its small pair program's actual size. Its rerun recovered all 25 pins over 18 primes. The new operand comparison uses the Python join order, shares the other callee stages and keeps compiler storage external. This tranche did not rerun the six-copy relocation test.

The original-host test exercised 10,125 direct bodies, 810 moment bodies and 1,215 zero-width skips. The two five-vertex totals were −4 and 102. The four-path cases on six and eight vertices gave −48 and −8,064 respectively. The latter ran 26 primes with maximum sibling rank three at the first prime and four elsewhere. The test uses 64-bit heap cells, host arithmetic and control, external input, sieve, fixed tables, spans five and seven and observation storage. It excludes Python allocation overhead. These counts test particular traces and do not certify the asymptotic running time.

| Script suffix after `check_cut_` | SHA-256 of script | SHA-256 of complete stdout |
|---|---|---|
| `bank_capacity` | `f8f43350ea3528cda5e4e95aceb4d7f94d4332c477012178e64b6b002f3fa55d` | `476463662b604b81d68e7a3c71862f13f7cadb2a815e72de6d68a358651c59d7` |
| `bank_operands` | `552aa746690cda13d927e6efb2286a6003b8bb48cef04b395e1cb53255481675` | `1268cefbdd0c03a60fb548ebf74608055cfce3594ccccbe5f9ff70dda40618d1` |
| `bank_finish` | `fbb4bb3cf42539b77c85687031c4678e38303bb14ea2d94d2d7eb03eec7a1a97` | `b906674f000cceb0f758bb97e43383c7ea632b6f85d300d3ab0192341b6e3d28` |
| `uniform_pivot` | `dcd63a07d67f183c3287e787f4687637e4b07a502d253a70885d7200b40379cb` | `d8295da5fd5cdcd542c591afdba4a8867e2627239d2c15566bcc5263e6682aed` |
| `uniform_square` | `d520143c31b6aefab287a73b6e3480081c71bea0afbb1dc6226ff589f613d6c6` | `ae141eec86127e129338bf414c962d4149d87d8e51bd369f9be6c01a593b1ece` |
| `uniform` | `aadf5cd54d687f1cfaa78d444322290f98efc8f8a9a05553063dfe8d162167f6` | `419d5cbbd93b29130163942eba2e97cbc1579c1dc3cabdcb8d8f0e5e67af9132` |
| `bank_pipeline` | `abdf25e1b45f7631f77a1bbba9efadb0140d7bb13883526f81d70a98b56ac458` | `70c1e179363ee1dc5f1c8646a7b26d1fd46a77403f5c650e02cff942259f9a38` |
| `bank_acquire` | `3df2994cdaea44d183190f7892bcea4664745704074cb3b7ab2b3e5fc2b51314` | `035ebd9e0ffed9269b4a498240c80031e3607e0f68fe923d2c8c7b244ebd9513` |
| `bank_translate` | `2e616cdcbfbf3f925c702e1740725064d8413ca5619b6af6a440a571a8ddb1f6` | `ed604abc8a41cb8973def246c64fa15636ed40e1fd2f3a52cf24a07ed9d63b57` |
| `bank_coeff` | `f69e0d6dc9733079ff6beac1f27857a93ae95b0cab72de46bb120241a2da9bcf` | `524fd3024ee6777051fc9396c136804a32291acc762025e8a71bbd89fe729f76` |
| `bank_grid` | `5957132c1f9b8b0aa0276d09a5d6986bdc3f8110b4fd51c1f93cb9ae93d7c8da` | `f81fbc0c355da6506ca6261b1e337261934efc7a73448bc6020af9cb4ed06f25` |
| `bank_layers` | `21d5bb3a49e9950a4bb30e4b6f02df6cdb2734c8704144f5e023cb10a4915d57` | `f0c9e967606b7ae9980915cca207dee3bb8afd34280f9e860ce6ae7d6eca7b2d` |
| `bank_choices` | `286633e44694bc12537c727a7b97ab10cf3d19db7ca20676bb9f068b2c5bd87d` | `5d1f7de71bd130f799c8868b1d6ed2fa1f7b439951b441592a3f409c4c23f051` |
| `bank_reserve` | `b93161269bed57f51880687062a18a36a11d5ab1bdd7fd3ee9583e148f24741c` | `661312cca94d9a46f78857e84d2ca600adfe30abc3fd7813e7528a70a394df86` |
| `bank_sink` | `9bb55b2abdfe94d99c4f783efed2f05037b7bf3618fdcb24dfdc81cff37c8e31` | `0f78bc19584c79c796614df19820be12e85be57ccf1ad5208d662ca1b9e8cce2` |

### Tranche 108 checks

Python 3.12.3 on nibbles, assertions enabled. All five new checks passed at source revision `723b0239733a5d482d7e39610fd6d9dd0f28cd12`. The last nine in the command below are unmodified earlier checks. All nine exited successfully and each complete stdout SHA-256 matched its previously recorded digest. Run from `preprints/dyadic-rank`.

```bash
set -e
for part in acquire coeff transit translate pipeline edges reserve choices pulses input frames grid layers sink; do
  python3 -B "check_cut_bank_$part.py"
done
```

| New check | Evidence and limits |
|---|---|
| [Acquisition](preprints/dyadic-rank/check_cut_bank_acquire.py) | 19,122 trials, 2,002 accepted, total accepted handoff cost 79,332,795. Rejections by framing, weight, pair, order count, permutation and one-bit shortages numbered 12,322, 3,464, 1,146, 80, 94 and 14. Three signed examples gave totals −4, 4 and 0, with 75 derivatives and weighted pins using a separate 232-gate pair program. |
| [Coefficients](preprints/dyadic-rank/check_cut_bank_coeff.py) | 5,896 raw digit cases and 46,080 fixed entries at ten primes and two widths each. Eight graph programs matched 943,478 instructions, 32 values and 608 derivatives. The doubled program's 120 grid tables read 58,368 digits per family, 583,680 bits and 7,704,576 normalization columns. The two Python programs share the non-grid generator and put the joins after four children. The Lean source interleaves them. |
| [Relocation](preprints/dyadic-rank/check_cut_bank_transit.py) | 72 boundary scans, 4,028 gates. At $n=5,p=q=3$, six scans read 14,927,892 records. All 14,927,886 moved gates matched direct renaming. 84,551,580,438 units fit 177,138,756,892. Staging 29,856,344 records overwrote the saved source. The host evaluator agreed modulo three on totals −10, 388 and 0 and all 75 derivatives and pins. Elapsed 477.79 seconds, maximum RSS 974,444 KiB. |
| [Absolute playback](preprints/dyadic-rank/check_cut_bank_translate.py) | 276 small runs including six zero-width runs, 770 point queries. A six-call destructive pair tape at rank one uses 3,007 instructions, 957 registers and a 459,246-bit slab at base eleven. Across 18 primes, 704,797 transfers moved 18,791,449 bits at cost 786,386,898. All 25 signed pins recovered. The cost includes the extra total probe and CRT ports. |
| [Joined slab](preprints/dyadic-rank/check_cut_bank_pipeline.py) | A 153-bit file with eight directed occurrences and order 4, 1, 0, 3, 2 gives rank two. Handoff costs 46,802. The 459,339-bit slab costs 27,560,285 to install. An 8,232-bit cache and one 391-word buffer share the future frame span. At 18 primes all 54,144 source records including stops match recursive placement. The 450 derivatives and weighted residues match enumeration. All 25 pins reconstruct, and the enumerated total −4 matches every output residue. |

The length-only comparison in tranche 107 used $L=29{,}856{,}343$. The doubled program actually reserves 29,856,524 scratch slots, 181 more. The relocation test therefore uses $L=29{,}856{,}524$ and $J=4{,}976{,}087$. A 358,278,336-bit cache capacity fits 2,418,378,525 staging bits. The large test uses host storage for the generator, label oracle and evaluator. The smaller joined test uses the acquired order for the padding anchor, an independent pair compiler and supplied capacities. It uses one temporary moved body in span six. The direct single-copy source in Section 568 does not require that buffer.

In the joined test the cache, temporary buffer and playback including CRT make 838,645 absolute transfers, 22,615,729 bits and 946,375,506 access units in total. The weight rereads cost 22,950 separately. The reported 41,617,368 local units overlap the cache traffic. The compiler, collision workspace, packet, immutable input and comparison oracle are external. The small tests memoize the pure ripple adder while retaining each call's model charge. These are finite comparisons, with no end-to-end bit-time claim.

| Script | SHA-256 of script | SHA-256 of complete stdout |
|---|---|---|
| acquire | `3df2994cdaea44d183190f7892bcea4664745704074cb3b7ab2b3e5fc2b51314` | `035ebd9e0ffed9269b4a498240c80031e3607e0f68fe923d2c8c7b244ebd9513` |
| coeff | `f69e0d6dc9733079ff6beac1f27857a93ae95b0cab72de46bb120241a2da9bcf` | `524fd3024ee6777051fc9396c136804a32291acc762025e8a71bbd89fe729f76` |
| transit | `218bf464a540dc47886d14cc4584691bc3f9cd268b8f8450cf9d9b5d50dac962` | `274d50746fc0c1d8ad864cf62791245847b7bd946f1fda6438b0b3b257af4336` |
| translate | `2e616cdcbfbf3f925c702e1740725064d8413ca5619b6af6a440a571a8ddb1f6` | `ed604abc8a41cb8973def246c64fa15636ed40e1fd2f3a52cf24a07ed9d63b57` |
| pipeline | `abdf25e1b45f7631f77a1bbba9efadb0140d7bb13883526f81d70a98b56ac458` | `70c1e179363ee1dc5f1c8646a7b26d1fd46a77403f5c650e02cff942259f9a38` |

### Tranche 107 checks

On nibbles Python 3.12.3 ran the five new scripts with assertions enabled. All passed. The source and output digests below apply to revision `16a42b79ace878d599722347d432e37e4dee3daa`. Run from `preprints/dyadic-rank`.

```bash
set -e
for part in edges reserve choices moment reuse; do
  python3 -B "check_cut_bank_$part.py"
done
```

| New check | Evidence and limit |
|---|---|
| [Edges](preprints/dyadic-rank/check_cut_bank_edges.py) | 2,374 exhaustive cases up to three vertices and two directed occurrences, with all orders and interleavings. All 14,001 boundaries checked, then another 2,700 on 54 larger tapes. The 18-prime example expands 78 bits in 462. At base 13 the clear reuses 449 of these bits. |
| [Reserve](preprints/dyadic-rank/check_cut_bank_reserve.py) | 21,036 requests, 13,402 exact fits, 394 overflows and 6,728 other failures. On 54 adaptive traces, 6,886 reads and 6,938 writes transferred 31,869 bits for 973,791 access and 57,705 setup units. Eight views of a 54,080-bit slab served a 232-instruction pair program over 18 primes, giving 25 pins and total $-4$. The 252 transform scans are separate from that compiler. |
| [Choices](preprints/dyadic-rank/check_cut_bank_choices.py) | For $0\le p\le8$, one scan per call, 1,387,301 events and 46,234 calls. The counts matched 614,207 digit, 2,903,032 endpoint and 952,496 successor transfers. Also 96 paths through $p=257$. At $p=3,4,5$ the destructive calls matched 302,623 instructions and 990 derivatives and pins over 27 evaluations. |
| [Moment](preprints/dyadic-rank/check_cut_bank_moment.py) | Eight independent programs, 360 stages, 943,478 matching instructions, 432,392 records in six bank comparisons, 32 values and 608 derivatives. Two rank drops and six empty grid batches. The doubled-host check evaluates the 2,487,981-instruction callee six times and differentiates the initial products separately. It counts the caller without materializing it. The two Python emitters share a formula generator and join four results after producing them. Lean interleaves its scalar joins. |
| [Reuse](preprints/dyadic-rank/check_cut_bank_reuse.py) | The five-vertex example feeds 27 interleaved pairs into a 988-bit bank. After a rejected reservation, eight custom spans reuse 263 bits for the controller and scalar data. The three temporary spans use 36 bits. The 48 digit, 232 endpoint and 84 successor transfers cost 34,152 units within 109,968 total access units. The materialized six-call tape has 29,856,343 instructions. Totals $-10,-43,0$ and all 75 derivatives and pins agreed modulo three. The compiler, tape and evaluator use separate host storage. Relocation uses integer labels. |

The last two checks use actual caller length as $L$. The minimum call footprint of 4,976,013 fits $J=4{,}976{,}057$. The local charge 65,312,098 fits 1,318,655,105 per call. Neither check measures transport of a general compiler stream.

| Script | SHA-256 of script | SHA-256 of complete stdout |
|---|---|---|
| edges | `9ebc76f5629fc35c5595f5c0cadcbebead93a42808f547c52b5321d5756c317b` | `0a99875b8418469e8ea711244e47da4c9e1ba86c9ef6f9e852a74dc46ab993e1` |
| reserve | `b93161269bed57f51880687062a18a36a11d5ab1bdd7fd3ee9583e148f24741c` | `661312cca94d9a46f78857e84d2ca600adfe30abc3fd7813e7528a70a394df86` |
| choices | `286633e44694bc12537c727a7b97ab10cf3d19db7ca20676bb9f068b2c5bd87d` | `5d1f7de71bd130f799c8868b1d6ed2fa1f7b439951b441592a3f409c4c23f051` |
| moment | `65b890ddff0da154d76f5ba60b46b17460c034f3cc46126bc7c6d90fb833566d` | `9b2c45dd4f01eff969031a134447011c4c6d639349fc973d5079502f9e1db851` |
| reuse | `23e4fe3ebac3b7cb01af50f85761e5d4b416c3e9398d24630d7ab0e04eb48c13` | `798e14d65942e5c222b0b0ed3423758ebce049c44516bf974331f522b43718ef` |

**Direct reruns.** These 14 earlier scripts passed and each complete stdout digest matched the recorded historical value. The set includes the five [tranche 106 checks](#tranche-106-checks), eight [tranche 105 checks](#tranche-105-checks) and the [tranche 99 integration check](#tranche-99-checks).

```bash
set -e
for part in scan rounds delivery index paths sink input frames linked pulses layers grid join; do
  python3 -B "check_cut_bank_$part.py"
done
python3 -B check_cut_net.py
```

The unmodified [check_cut_net.py](preprints/dyadic-rank/check_cut_net.py) completed with exit status zero in 14 min 38.41 s, maximum resident set 1,579,344 KiB. Its nine independent programs cover 58,800,422 instructions and 702 derivatives. The doubled-host case completed 69,664,863 shift visits and all 29,856,343 instructions with 25 derivatives and pins, total two modulo three. Complete stdout SHA-256 `103346bcdb9a9248023604121faf6b957c478cf0c1c993923057283c55b90ca0`. This resolves the previously incomplete rerun of this one script. The cause of the earlier exits remains unknown. The records here cover only the 19 listed checks.

### Tranche 106 checks

Python 3.12.3 on nibbles ran these five new models with assertions enabled. All passed. From `preprints/dyadic-rank` run

```bash
set -e
python3 -B check_cut_bank_linked.py
python3 -B check_cut_bank_pulses.py
python3 -B check_cut_bank_layers.py
python3 -B check_cut_bank_grid.py
python3 -B check_cut_bank_join.py
```

| Script | Observation | Boundary |
|---|---|---|
| [Linked](preprints/dyadic-rank/check_cut_bank_linked.py) | 4,156 images through three vertices, 90 boundary images and 104 placements with 5,998 cells. On the eight-vertex example, 9 heads, 42 distinct cells, 71 visits, 34,890 access units and 7,120 packed writes in cost units. All 40 pins matched after 17 rounds, total $-38$. | Promised chains, including shared tails. The signed example reuses the earlier packet test. |
| [Pulses](preprints/dyadic-rank/check_cut_bank_pulses.py) | 587 shapes and boundaries. For arities zero through eight the controller matched 661,543 events with 46,234 calls, 125,664 digit writes and 488,543 reads including leaf replay. Two signed tests matched 40,676 instructions and 183 pin residues at 3, 17 and 101, with integer totals $-24,-216$. | The two signed programs use a small independent enumerator with destructive local writes. |
| [Layers](preprints/dyadic-rank/check_cut_bank_layers.py) | 30 boundary cases, five grids and four moment products. All 408,109 instructions and 95 table ends agreed. Direct arithmetic checked 35 grid and 12 moment duals. The 13 grids checked the shared interval and cumulative credit at all 53 pass ends, including 2,166 base additions. | Supplied shapes, formulas, first names and capacity. The grid credit excludes the surrounding shore and dot tables. |
| [Grid](preprints/dyadic-rank/check_cut_bank_grid.py) | Nine grids including four empty batches. The iterative generator matched 3,405,068 tags and their local operands in 47 passes. A nonempty depth-two product at $(d,z,e,q)=(5,1,1,3)$ gave 2,073,370 gates and 10,318,234 stream bits. | Normalized tensor words are supplied. The bit count covers three-bit tags and local numbers, with no physical transmission charge. |
| [Joined](preprints/dyadic-rank/check_cut_bank_join.py) | One linked five-vertex input with repeated entries, two rank-48 grids, 130,137 matching moment instructions and six collision calls. The 1,565,785-instruction caller matched eight signed inputs modulo three. All 200 derivatives and pins agreed, including eight nonzero derivatives at zero inputs. Exact totals were $-6,5,-4,0,-8,20,-4,-48$. | One prescribed two-coordinate split for a single endpoint pair. Other pairs use direct lists. This checks the interfaces together on one graph. |

SHA-256 values below cover the five scripts and complete standard outputs, including final newlines.

```text
47b098187149df67a33d9a30fec3af71572f680a3a0c17cb26db33056f8bd500  check_cut_bank_linked.py
776b7101bd8bb00273f35998bf5d0dcaadd4091db256e4b444bfa46280d7ba11  check_cut_bank_linked.py.out
0c777308e6ab54cb363499003730ab20baab2dab52d452dd20513f9eb36e977b  check_cut_bank_pulses.py
e45e9b0065bdbdca7c81952dbaf0d647d424d6cc4695940932f4f767cb14bcd5  check_cut_bank_pulses.py.out
21d5bb3a49e9950a4bb30e4b6f02df6cdb2734c8704144f5e023cb10a4915d57  check_cut_bank_layers.py
f0c9e967606b7ae9980915cca207dee3bb8afd34280f9e860ce6ae7d6eca7b2d  check_cut_bank_layers.py.out
5957132c1f9b8b0aa0276d09a5d6986bdc3f8110b4fd51c1f93cb9ae93d7c8da  check_cut_bank_grid.py
f81fbc0c355da6506ca6261b1e337261934efc7a73448bc6020af9cb4ed06f25  check_cut_bank_grid.py.out
a1c6202447e10612d00f59b1fefcac0a45310e300dab31b7bf98aabd2032d25e  check_cut_bank_join.py
8f2b02259b0f8c71482a5c5bff062ee952a26bf0834e7b1a75a09367f66a5e42  check_cut_bank_join.py.out
```

**Regression scope.** The eight [tranche 105 commands](#tranche-105-checks) reproduced all eight recorded stdout hashes. The layer and linker outputs also matched their recorded SHA-256 values. In all, the following 37 pre-existing scripts passed unchanged under `python3 -B`, listed in execution order.

```text
check_cut_bank_scan.py  check_cut_bank_rounds.py  check_cut_bank_delivery.py
check_cut_bank_index.py  check_cut_bank_paths.py  check_cut_bank_sink.py
check_cut_bank_input.py  check_cut_bank_frames.py  check_archive.py
check_bank_growth.py  check_bias.py  check_bias_readback.py
check_bitmap.py  check_capped.py  check_choice.py
check_compact.py  check_compaction.py  check_component.py
check_component_average.py  check_component_rank.py  check_component_tape.py
check_controller.py  check_crossings.py  check_cut_build.py
check_cut_chain.py  check_cut_cover.py  check_cut_dispatch.py
check_cut_fast.py  check_cut_file.py  check_cut_guard.py
check_cut_head_bank.py  check_cut_head_control.py  check_cut_hit_bank.py
check_cut_layers.py  check_cut_link.py  check_cut_load.py
check_cut_moments.py
```

**Incomplete broader sweep.** The all-script sweep exited 143 during `check_cut_net.py`, and the isolated unmodified retry also exited 143. The cause is unknown. Both printed identical results through the nine independent programs (58,800,422 instructions, 702 derivatives) and reached the doubled-host call. Neither printed a completed caller result. A first diagnostic using just a faster increment also exited 143. No full-suite pass is claimed.

**Separate diagnostic.** In private scratch, rerun only the doubled-host block of [check_cut_net.py](preprints/dyadic-rank/check_cut_net.py), starting from the assignment of $n=5,p=3,q=3$ with a fresh counter and the same tensor. In that process replace the two local `adc` bindings in `check_cut_link` and `check_cut_number` with the direct word law below. The unmodified ripple loop returns the same pair by induction on the number of low bits processed. A preliminary comparison checked both carry values at widths 0 through 32, with $0\le x<2^{\min(w,8)}$ and $y$ equal to zero, $2^w-1$ or $2^w-x-1$.

```python
def word(width, x, y, carry=0):
    assert x >> width == y >> width == 0 and carry in (0, 1)
    return x + y + carry, width
```

The diagnostic completed 69,664,863 shift visits and the 29,856,343-instruction caller. Its total was two modulo three and all 25 derivatives and weighted pins matched enumeration. Concatenating the independent-program output line from the standard retry with the two diagnostic lines gave the recorded digest `103346bcdb9a9248023604121faf6b957c478cf0c1c993923057283c55b90ca0`. The original scripts are unchanged. This diagnostic omits ripple operations in the two bindings and supplies no evidence of a fresh Lean build.

### Tranche 105 checks

Python 3.14.10 on bakkie ran all eight commands from `preprints/dyadic-rank` with assertions enabled. All passed. The first six reproduced the output hashes in the [previous record](#tranche-104-checks).

```bash
python3 -B check_cut_bank_scan.py
python3 -B check_cut_bank_rounds.py
python3 -B check_cut_bank_delivery.py
python3 -B check_cut_bank_index.py
python3 -B check_cut_bank_paths.py
python3 -B check_cut_bank_sink.py
python3 -B check_cut_bank_input.py
python3 -B check_cut_bank_frames.py
```

**Section 534.** The [input model](preprints/dyadic-rank/check_cut_bank_input.py) checks each order bit pattern through four vertices. The graph prefix is promised. A word at least $n$ acts as a stop, including in the zero-width case. Validation uses ordinary countdowns, so the reported validation fees exclude the single $\beta(n)$ seed of the Lean word implementation.

| Check | Observations |
|---|---|
| 33,093 order images | 108 accepted, including 74 stops strictly greater than $n$. Of the rest, 30,918 stopped early, 1,114 had no stop and 953 repeated a vertex at length $n$. |
| 4,416 round trips | 2,197 exact fits and 4,011 with repeated successors. Writes cost 1,765,111, order reads 612,971, validation 793,454 and raw reads 1,344,183. |
| One dirty bank of 1,270 bits | 320 input bits, then marks in the order region, 277 insertion stack bits and 2,176 packet batches. Writes cost 7,120, order read 846, validation 739 before the four-unit seed and raw read 6,682. |
| 17 prime rounds | Independent modular ranks predicted 4,773 pair tests. There were 58,665 actual source tests in 754,848 reserved filter positions. At 34-bit addresses the two access fees sum to 680,197,145, below the counter charge 12,904,368,192 and uniform reserve 51,182,940,672. |

The last two rows use the signed example with 40 pinned answers, 1,848 injections and total $-38$. The existing test emitter shares expressions and folds constants. This test checks bank reuse and the directory counts inside that example. It does not reproduce the entire Lean compiler.

**Section 535.** The [workspace model](preprints/dyadic-rank/check_cut_bank_frames.py) checks all $3^8$ small layouts, lengths around powers of two and a worked example. Across 6,628 layouts there were 17,779 empty segments and 3,314 exact fits. Copying 77,116 bits cost 2,454,372. Fresh initialization cost 1,843,794, saving 610,578. With lengths $(0,1,2,3,5,8,13,32)$ the two charges are 2,176 and 1,600.

The stack model compares explicit renaming at every edge with depth-first emission from dirty word slots. It checks the state after the stop, untouched bits, stack protection, peak depth and charges. Arithmetic counts include tag tests. The reserved amount charges even a site at the full scratch price. Transfers are separate.

| Cases | Gates | Labels | Child additions | Word transfers | Bits moved | Arithmetic | Reserved |
|---|---:|---:|---:|---:|---:|---:|---:|
| 189 shapes and boundaries | 1,307 | 2,527 | 839 | 1,364 | 4,394 | 13,523 | 13,969 |
| 12 collision products | 17,382 | 41,646 | 2,158 | 3,498 | 33,078 | 396,482 | 463,344 |

The collision products use synthetic leaves with $0\le p\le5$ and direct enumeration of injections of the middle roles. Two sums were negative, five positive and five zero. At $n=6,p=5$ the program used 8,499 gates and returned 768. These cases isolate the shift mechanism. They do not establish any unrestricted runtime bound.

SHA-256 digests of the new scripts and the eight standard outputs, including final newlines, follow.

```text
58782fca64941b6b253b2a1f374ca11028c7d51dbf1ce26cc593ab3ccfd96eae  check_cut_bank_input.py
b10c88c0232e7f4948482c9d8d9125dda4003df6c5d4a90192af4ecb365462e3  check_cut_bank_frames.py
570f092aaf9c9c4eb34be3fabbc8f38340ade0f9b54b1e0f0e7f93b61705c539  scan output
f71fda50eed54e4170aebbc71e5988372180d0b97d67c39259d0dc7196d26ba7  rounds output
ff3f9b37c1802748da80528accf54a6e7475fc270b815b1d0020c50a6b1535fe  delivery output
769baeab42077874ef20608a5a995785a34d4bbc46480c59fc643ca27fda6c67  index output
40e6e1247700497d6bde03bf906cb59143f61bd38bb9f5706c42c842f8c2b827  paths output
0f78bc19584c79c796614df19820be12e85be57ccf1ad5208d662ca1b9e8cce2  sink output
c645fb45e49be3c114efc262cc044b2f2672f7ef516bb3974ed2c71a19991498  input output
b0bc69984b76a951f654e096b3f76e68ed0858cd9d33461b14fa5f653333afd8  frames output
```

### Tranche 104 checks

On bakkie, Python 3.14.10 ran all six commands with assertions enabled from `preprints/dyadic-rank`. All passed. The first four output digests match the [tranche 102](#tranche-102-checks) and [tranche 103](#tranche-103-checks) records.

```bash
python3 -B check_cut_bank_scan.py
python3 -B check_cut_bank_rounds.py
python3 -B check_cut_bank_delivery.py
python3 -B check_cut_bank_index.py
python3 -B check_cut_bank_paths.py
python3 -B check_cut_bank_sink.py
```

The [directory check](preprints/dyadic-rank/check_cut_bank_paths.py) checks old versions in the final heap. It restores both stack pointers and protects the unused bits after each insertion. The nine stress panels repeat sources, targets and neighbors. They include 3,515 duplicate events. The model collects roots before writing and reopening them, uses the earlier larger directory capacities and stages packets separately. Lean streams roots directly and proves the stack bank can later hold packets.

| Case | Heap records | Versions | Pushed frames | Peak stack bits | Heap fee | Frame fee |
|---|---:|---:|---:|---:|---:|---:|
| 689 rectangles | 30,979 | 6,633 | 19,653 | 148 | 89,950,532 | 80,072,915 |
| 28 hosts, 56 orders | 11,228 | 2,204 | 7,548 | 293 | 77,877,067 | 64,555,236 |
| 9 stress panels | 8,204 | 1,378 | 5,643 | 406 | 283,188,485 | 70,627,261 |
| 17 signed rounds, directory built once | 1,082 | 191 | 764 | 277 | 8,910,689 | 7,431,428 |

In the signed example of Section 511, 127 accepted names use six records each and 64 source updates use five each. The root writer costs 71,400 and the 510 root reads cost 1,213,800. The run opens 2,140 rows (3,615 keys) and makes 4,773 binary probes. All 40 replies match the direct calculation over 1,848 injections with signed total −38. As in tranche 103 the emitter in this model shares expressions, folds constants and uses prime-specific numeral widths.

The [source check](preprints/dyadic-rank/check_cut_bank_sink.py) compares dirty images with exact-length writes and checks chunk boundaries before the stop. The short census tests 4,571 programs twice. The direct constructions send 535 formulas through 320 tables. The test checks the measured fee and both playbacks at 2 and 17 against forward Jacobians. It does not run the full collision producer.

| Case | Runs | Splits | Records including stops | Labels | Writer fee | Allowance |
|---|---:|---:|---:|---:|---:|---:|
| Lengths 0–2 | 9,142 | 27,234 | 27,234 | 48,492 | 6,161,968 | 21,469,925 |
| Boundary cases | 176 | 209 | 4,070 | 9,116 | 2,909,522 | 11,821,293 |
| Formula tables | 80 | 80 | 4,054 | 8,470 | 3,487,779 | 10,304,627 |
| Total | 9,398 | 27,523 | 35,358 | 66,078 | 12,559,269 | 43,595,845 |

There were 4,719 wider cursors, 4,598 full record intervals and 18,796 playbacks. The 25,960 gates saved 11,802 label calculations compared with three per gate. The separate source read fee was 20,856,968.

SHA-256 digests include the trailing newline on standard output.

```text
cfc0072e8e145120a847d97422eb4f22420194da61ffcf653232cd81fd683590  check_cut_bank_paths.py
40e6e1247700497d6bde03bf906cb59143f61bd38bb9f5706c42c842f8c2b827  paths output
9bb55b2abdfe94d99c4f783efed2f05037b7bf3618fdcb24dfdc81cff37c8e31  check_cut_bank_sink.py
0f78bc19584c79c796614df19820be12e85be57ccf1ad5208d662ca1b9e8cce2  sink output
```

### Tranche 103 checks

On bakkie with Python 3.14.10, from `preprints/dyadic-rank`, all four commands below passed with assertions enabled. The first two reproduce the [previous output hashes](#tranche-102-checks).

```bash
python3 -B check_cut_bank_scan.py
python3 -B check_cut_bank_rounds.py
python3 -B check_cut_bank_delivery.py
python3 -B check_cut_bank_index.py
```

The [signed example](preprints/dyadic-rank/check_cut_bank_delivery.py) has eight vertices, 63 occurrences, arity three and weights of magnitude at most one. The padded graph has 16 vertices and 79 occurrences. The two four-by-four directions have rational rank four and rank three modulo three. The rank change takes the comparison to equality and selects the moment body. Across 17 odd primes the caller made 236 direct and 274 moment choices. It checked 2,176 batches, 10,670 packet words, 2,140 row openings, 4,773 probes and 355 relayed terms. The packet charge of 2,943,228 fit the allowance of 4,996,571.

Literal enumeration gave 1,848 injections and signed total −38. The model checked the forward value, every unscaled derivative, all 680 reconstruction updates and all 40 shuffled signed queries. At least one zero input had a nonzero derivative. The emitter folds constants, shares equal subexpressions and uses a prime-specific width for numeral expressions. Its lengths and operations provide bounded checks of components. Lean uses the common width and proves its own program bound.

The [stored index](preprints/dyadic-rank/check_cut_bank_index.py) starts with unrelated dirty images. Standalone rectangles use twice the panel charge and two root slots. The other cases use the host bounds. The 56 orders include 14 hosts with repetitions. All source and pair calls in the first two rows below were checked exhaustively on each installed panel. In the last row the model actually uses the two stored tests in its projection filters and entry reads. It checks every reopened root against the tree and preserves both images. The embedded delivery line matched the standalone output byte for byte.

| Cases | Panels | Nodes | Root reads | Source tests | Ordered pairs |
|---|---:|---:|---:|---:|---:|
| 689 rectangles | 689 | 18,203 | 1,378 | 3,880 | 22,252 |
| 28 hosts, two orders each | 528 | 7,378 | 1,056 | 4,272 | 39,504 |
| 17 signed rounds | 30 | 718 | 1,020 | 58,665 | 4,773 |

SHA-256 including the trailing newline on standard output

```text
ad9048d4623a6d2a83e4659e3f6f71115e6b6a3733da90d7b494de7918d9e8c5  check_cut_bank_delivery.py
ff3f9b37c1802748da80528accf54a6e7475fc270b815b1d0020c50a6b1535fe  delivery output
8afcc8acbc713739f7c47c7cda51b6040fb5cc0bfb6ef1c5c6e8b69b379fffe1  check_cut_bank_index.py
769baeab42077874ef20608a5a995785a34d4bbc46480c59fc643ca27fda6c67  index output
```

### Tranche 102 checks

From `preprints/dyadic-rank`, run `python3 -B check_cut_bank_scan.py` with assertions enabled. On bakkie Python 3.14.10 covered all 689 binary rectangles with each dimension from zero through three at each of 2, 3 and 5. Another 56 cases with seed 182102 varied the dimensions between calls at 2, 7, 17 and 31, using both tight words and two padding bits. The reference field steps determine the expected final image and an independent charge. They matched the local cursor implementation, including 1,198 misses without a reload. This model checks single batches. It omits addressed head polling and the signed caller.

```text
active=5623 batches=2123 carries=226 charge=33597617 comparisons=22013 cursor_columns=21027 empty=20 empty_streams=60 head_columns=57508 hits=9403 id_columns=78535 images=6548 misses=1198 pivots=4425 reloaded_words=46439 reloads=4425 reserve=297985181 shared=3003 shorter=1051 skipped=5143 streams=2123 tests=12776
```

Output SHA-256 including the trailing newline is `570f092aaf9c9c4eb34be3fabbc8f38340ade0f9b54b1e0f0e7f93b61705c539`.

For Section 502 run `python3 -B check_cut_bank_rounds.py`. This test compares the addressed head packets to the local stream before using them in the packed scan. It shares the routed tables and dirty banks across 3, 5 and 7. On each host and prime the postorder traversal reconstructs every ordered pair of distinct vertices exactly once. It also compares the ordered strips to the field implementation. Both root directions of the fixed eight-vertex example have the four-by-four off-diagonal matrix. Their ranks are three at 3 and four at 5 and 7. The other 28 inputs include repeated, shuffled rows, empty shores and randomly permuted orders through eleven vertices. The host check compares values. The price checks apply to the components.

```text
batches=2760 drops=2 empty=465 entries=2496 hosts=29 misses=1309 packets=3081 panels=834 pivots=1772 rounds=87
```

Here `empty` counts rank-zero panels. Output SHA-256 is `f71fda50eed54e4170aebbc71e5988372180d0b97d67c39259d0dc7196d26ba7`.

Reruns of `check_cut_head_bank.py`, `check_cut_head_control.py` and `check_cut_hit_bank.py` matched the three output hashes in the [tranche 101 resume checks](#tranche-101-resume-checks).

### Tranche 101 checks

On 2026-12-28 on nibbles both new models passed under Python 3.12.3 with assertions enabled. Run from `preprints/dyadic-rank` at `e8cd1f31f2` or a successor with unchanged checks. The hashes cover the combined standard output and error of each successful run with no wrapper text.

| Command | Log SHA-256 |
|---|---|
| [`python3 -B check_cut_head_bank.py`](preprints/dyadic-rank/check_cut_head_bank.py) | `5626ab01bc54a4f603f330bccbaea9f61421e1ddd22ebf875cdfe76d84dd88ea` |
| [`python3 -B check_cut_head_control.py`](preprints/dyadic-rank/check_cut_head_control.py) | `f56cb914f1e13c094572770e96adced4332fbf3f80f1b0da0135ec9511e60fe7` |

* The 5,088 batches include every binary rectangle through three rows and four columns plus sparse boundary and shorter reuse cases through $2^{31}+1$. The model checks every guard, packet, restored pointer and final stop address. There were 2,548 exact ends, 58,585 reads, 16,753 stop reads and 17,144 packets. The row charge was 6,478,701, the pointer charge 14,469,571 and comparisons 195,989. Their sum of 21,144,261 fits 56,908,418. Synthetic cases with more rows than keys use the larger slot count. For very large orders only the accessed prefix is materialized. An early assertion required the scratch address to shrink on a shorter synthetic batch. The final run checks sufficiency and charges the retained width.
* The Section 485 signed fixture reused a 164-bit row slice with eight-bit addresses and a 90-bit pointer slice with seven-bit addresses across 1,404 batches. Of 2,106 reads, 936 reached stops. Row transfers, pointer transfers and comparisons cost $345384+654966+5304=1005654$ against 1,668,836 using just $d^2+2ad$ of each fee. This excludes the separate 829,590 arithmetic columns and 12,870 trie nodes. The 13 programs total 57,131,959 instructions. All 78 leaf calls agree with direct products. The total $-4$, 25 partials and 25 weighted pins agree with enumeration of 84 injections. The model uses individual prime widths and composes the collision leaves outside the numbered tapes.
* The selector took 10,795,336 columns on 6,688 arithmetic cases, including 141 ties and 920 at the width envelope. The eight-vertex test has two rank drops modulo three. Each reverses the corresponding root choice compared with five. The 28 decisions take 10,920 columns. On the signed fixture, a separate traversal feeds actual strip lengths to the ripple routine and compares against integer powers and dense field ranks. All 390 choices match, with 234 direct and 156 moment bodies, including 52 ties. At 510 columns per decision the total is 198,900. This traversal checks the control independently of the signed tape execution.

These are bounded tests. They establish neither Lean acceptance nor an unrestricted machine cost.

### Tranche 100 checks

On 2026-12-28 on nibbles **all 120 tracked bounded Python models passed fresh runs** under Python 3.12.3 with assertions enabled and `-B`. The 116 predecessor files are unchanged from `9fc2c9dd6fae`. Each batch log contains the ordered start and pass markers for its entire file list, with no failures. Those lists and the four individual runs below cover the tracked filenames exactly once. To reproduce the results, use the [loop from tranche 99](#tranche-99-checks) on this revision, including `--small` for `check_neighbors.py`.

The recorded batches use Git filename order at the predecessor head. The first contains the first 64 names. The next three take every third name from the remainder, starting at offsets zero, one and two respectively.

| Models | First | Last | Run log SHA-256 |
|---|---|---|---|
| 64 | `check_archive.py` | `check_moment_width.py` | `64a49d18a2ffe8b344a61a936e083e60ca2eaf1592897f689bbf09d7c1849bd7` |
| 18 | `check_neighbors.py` | `check_wire.py` | `29ffccff9e7ccc004e09ddc385f41b8e42cc1c8563f193f79ec46260a8623007` |
| 17 | `check_online_bank.py` | `check_twins.py` | `ab7758b96a01640e1bcf741f0df06c4d67fbd53115cbcd6376f61edebf97ec25` |
| 17 | `check_opening.py` | `check_walk_tail.py` | `8fd064fae85268c11187a830cf0abd39cdac9d923b3a6118f5433521c9ffd3f1` |

The four new commands run from `preprints/dyadic-rank`. The two signed tests use each prime’s own width. The Lean reserve uses a common width. The tests check finite instances only.

| Command | Source SHA-256 | Run log SHA-256 |
|---|---|---|
| `python3 -B check_cut_word_pivot.py` | `78f96d1f544f645cfab5a27c54f09731a38fbe1973895d0ba9b3c349dcbd9778` | `bda8cb5fc9039a73a515565ac9830de35f562c3491c0431b6a53c316546ea328` |
| `python3 -B check_cut_stream.py` | `705d44f0a068121ac8bae1329da1c548c55f959ba836f99d9c47c1488a648f44` | `2969f6469269e68004adcd67d63be773798386cf7258ae17e6b2e730aea3192e` |
| `python3 -B check_cut_panel_words.py` | `383274f203da489e8460890b49ff6fa8ad83e5ff3ed574a2796009be90f2f563` | `b2ccd6cd5310c13a4c7717830d4fff9ba18dc0f2909233430a5a2371950a4a4d` |
| `python3 -B check_cut_screen.py` | `f7a0a96e11fea6860a634f88db19cee2375586cf6dd21bdc9c8df99e75a1d3b2` | `8d3699b3e5c86a2a83f6a44426d2dc432d81df7c2b552bd270f6f6f1ae4c1d4b` |

* The [word model](preprints/dyadic-rank/check_cut_word_pivot.py) checks 2,067 binary rectangle and prime cases, including the empty dimensions, and 568 directed cuts on 44 host runs. The two sets use 7,717,466 and 10,633,996 arithmetic columns. The checks include rank drops, slack widths and nonbinary coefficients.
* The [indexed stream model](preprints/dyadic-rank/check_cut_stream.py) checks 5,073 streams. Comparisons and increments use 246,865 columns against 1,470,460 reserved. There are 875 terminal carries. The independent programs on three and eight vertices use 7,157,557 instructions over 29 prime runs. Signed totals $-4$ and $-15{,}104$, 1,095 partial residues, the corresponding weighted residues and all 63 signed pins agree with direct products.
* The [routed collision model](preprints/dyadic-rank/check_cut_panel_words.py) builds 30 panels once and runs 13 generated programs on 78 leaves. The 390 cuts use 12,870 trie nodes, 9,984 identifier columns and 829,590 field arithmetic columns. The programs contain 57,131,959 instructions in total. Direct enumeration of 84 injections gives total $-4$. All 25 derivatives, 25 weighted pins and reconstruction prefixes agree, including nonzero derivatives at both zero weights. The model composes leaf arguments and derivatives outside the numbered tape. The separate [full caller](preprints/dyadic-rank/check_cut_net.py) at prime three passed again with 29,856,343 instructions.
* The [projection filter model](preprints/dyadic-rank/check_cut_screen.py) checks 8,352 schedules on 4,171 hosts, including every loopless directed support through order four. The test distinguishes 12,516 present empty rows from 68,074 absent rows. It compares 207,304 entry decisions with sorted intersections. The complete inspection recurrence gives 68,069,384 path units at the respective identifier widths.

### Tranche 99 checks

On 2026-12-28 on nibbles **all 116 tracked bounded models passed fresh runs** using Python 3.12.3 with assertions enabled. The 113 models present at `e06afef1d795` are unchanged. The previous tranche's set of 29 and the remaining 84 ran in two serial batches. Each log contains exactly one ordered start/pass pair for each file in its set and zero failures. Together with the three individual runs below, the filenames match the tracked set exactly. The first log has SHA-256 `e0575e436a717dd8b623915dadf0cb060c7beee33560787ff6e71b8a9852c844` and the second `23f02be48d45dfde4c0beaced5d6036cd8464b714b72ea7ab68a752c09565b8b`.

Reproduce from the repository root. The neighbor model uses its usual small case set. The full caller test in `check_cut_net.py` replays more than 69 million instruction visits to check nested shifts.

```bash
set -euo pipefail
cd preprints/dyadic-rank
python3 -B -c 'import sys; sys.exit(0 if __debug__ else 1)'
for model in check_*.py; do
  if [ "$model" = check_neighbors.py ]; then
    python3 -B "$model" --small
  else
    python3 -B "$model"
  fi
done
```

The three new programs at `7a6889c702` passed with assertions enabled. The layer and linker logs matched their pre-integration runs byte for byte. The new log digests below are SHA-256 values.

| File | Log digest |
|---|---|
| `check_cut_layers.py` | `85f25ce356731fa77874a42d6ee13bc8260a5d98ce4f5fafd8ff8f881385075a` |
| `check_cut_link.py` | `c55d0cb73aebed8420a0e13764dd8470889d292ac99653c46c28a437f1d3a202` |
| `check_cut_net.py` | `103346bcdb9a9248023604121faf6b957c478cf0c1c993923057283c55b90ca0` |

| New model | Bounded observations |
|---|---|
| [Numbered layers](preprints/dyadic-rank/check_cut_layers.py) | 16 tapes, 25,111 formulas, 128 layers, 5,262,759 instructions, 40 dual runs and 344 prefix checks. The 242 grid entries and 24 moment contractions agree in both components. Four moment results have a nonzero tangent at scalar zero. There are 54 tiles including two at two recursive levels, six empty batches, a rank drop modulo three and 6,565 recurrence tests. The arity 12 and 16 cases use width one. |
| [Private file and recursive shifts](preprints/dyadic-rank/check_cut_link.py) | 20,523 addresses in 213 layouts, 76 full ranges and four zero-width cases. At arities three and four all loopless directed supports through order three give 140 sweeps, 2,211 partials and 2,070 calls of 138 relocated suffixes. The independent fixture overwrites a private input and expects zero scratch. The two signed cases below check every reconstruction prefix and all 61 output pins. |
| [Integrated cut programs](preprints/dyadic-rank/check_cut_net.py) | Nine independent programs, 58,800,422 instructions, 90 directed cuts, two rank drops, 702 derivatives and 18 sweeps. The separate doubled-host program has 2,487,981 instructions. At prime three the full recursive caller uses 29,856,343 instructions, matches the integer total two modulo three and agrees on all 25 derivatives and weighted pins. |

| Arity | Vertices | Odd primes | Calls | Partial comparisons | Live at zero | Largest shift depth | Signed total |
|---|---|---|---|---|---|---|---|
| 3 | 5 | 13 | 78 | 325 | 12 | 5 | −24 |
| 4 | 6 | 17 | 408 | 612 | 16 | 7 | −216 |

Tests cover the specified finite inputs. They cannot certify Lean acceptance or unrestricted preparation time.

### Tranche 98 checks

On 2026-12-28 on nibbles, 29 distinct bounded Python models passed fresh runs using Python 3.12.3 with assertions enabled. A serial run recorded 28 starts, 28 passes and no failures, SHA-256 `75177e737351955a75857eb7695f02fb6ada7fd069eb25273fec847be4e8929f`. The moment generator passed separately. Reproduce the same set from `preprints/dyadic-rank` with the following commands.

```bash
set -e
for model in check_cut_*.py check_islands.py check_linked.py check_segments.py \
    check_trace.py check_twins.py check_twin_prices.py check_bank_growth.py; do
  if [ "$model" != check_cut_moments.py ]; then python3 -B "$model"; fi
done
python3 -B check_cut_moments.py
```

The 111 models present at `8bcdf89671e6` are unchanged. The [previous run](#tranche-97-checks) was cross-checked against the 108 ordered start/pass pairs and three individual log digests. Of 113 tracked models, 27 old and two new ran here. The other 84 have predecessor evidence only.

| Model and source | Fresh bounded evidence |
|---|---|
| [Doubled hosts and private calls](preprints/dyadic-rank/check_cut_padding.py) · `2531199f82` | 81 host and arity cases including all 70 loopless digraphs through order three. The model compared 1,476 directed cuts, 77 full sieves with 594 calls through arity five and 371 individual leaves including all survivor counts at 12 and 16. It deliberately overwrites an endpoint inside the call. At two and 17, 1,792 sweeps agreed on values and 75,528 unscaled partials, including 1,303 nonzero at zero input. The separate log has SHA-256 `177d26ca313d382ce5ffe007d4317d8efbfa4782c5ad5452fbdac7a5a9d494f4`. |
| [Independent moments](preprints/dyadic-rank/check_cut_moments.py) · `283123b861` | At three and 17 the generator emitted 16 independent tapes, 12 above rank one. Two directed cuts dropped rank at three. The 33,522,348 instructions included 32,685,956 in 88 tiles with 56 recursing beyond one level. All 32 sweeps and 2,116 unscaled partials agreed, including 128 nonzero at zero input. This includes independent products at arities 12 and 16. |
| Same model, signed test | On a shuffled five-vertex complete directed host with two duplicate entries at arity three, 120 injections gave total two. At 13 primes, 4,052,491 independent instructions for ten vertices became 48,635,677 instructions after wrapping. All 325 partials and all shifted CRT prefixes agreed. The 325 bits at offset 19 returned 25 signed pins with seven negatives and five cancellations. The two moment runs share log SHA-256 `9f16ab94906831919c3e6e865548b3feccc7b378cf75e130df0cb9e8b5f2b260`. |

The checks compare generated arithmetic with independent products or enumerated injections and their derivatives. They leave Python setup, rational rank cross-checks and physical storage costs outside the instruction count. No full collision tree was executed at arity 12 or 16.

### Tranche 97 checks

On 2026-12-28 all 111 tracked `check_*.py` models passed on nibbles with Python 3.12.3 and assertions enabled. The previously tracked files are byte-identical to `8d6039021659`. A fresh serial run logged 108 starts, 108 passes and zero failures, covering that exact set once each. Its log has SHA-256 `2003e85d0f5c73f8fddbdbdb5e762bf3affc3c025240e8e6f11b2dd60c39e45f`. Use `python3 -B` on each file, adding `--small` only to `check_neighbors.py` as in earlier batches.

The three new models passed separately on their final sources at `045e567302`. Run from `preprints/dyadic-rank` using `python3 -B check_cut_build.py`, `python3 -B check_cut_schedule.py` and `python3 -B check_cut_reverse.py`. These Python programs are independent of Lean. The compiled tapes in these tests come from the Python model.

| Model | Cases | Result |
|---|---|---|
| [Body selection and reverse sweeps](preprints/dyadic-rank/check_cut_build.py) | 169 instances for each of a fixed-width expansion control and the local constructor comparison. The permutation portion has 156 programs, 143 with repeats, four at arity zero. It includes all 70 loopless directed relations through order three. | Per variant, 312 modular sweeps and 2,940 site checks agree on unscaled adjoints and pins. The control emits 9,892,399 instructions overall. The local choice emits 1,304,878, with 345 expansions including 23 ties and 2,263 direct bodies. Comparing gate counts saves 248,079 instructions against the local volume test. |
| [CRT and the reverse arc](preprints/dyadic-rank/check_cut_build.py) | Two eight-vertex runs per variant, each using six odd primes with product 255255. Both root ranks drop at three in the rank-four run. A separate $n=42,p=3$ reverse-arc case uses prime 17 and unit weights. | All 32 and 40 signed pins agree with permutations. At 42 the three guards refuse at $Q_1=905$. The local tape uses 590,668 gates, 117 expansions and 639 direct bodies. Its value and all 210 pins agree modulo 17 with a falling-factorial oracle giving integer total 5,158,842. This test uses a larger tape than 905. The same-limit comparison concerns Section 457. |
| [Independent leaf and correction](preprints/dyadic-rank/check_cut_build.py) | Seven split tapes through arity five, 14 value checks and 350 derivatives. Permutations and independent products supply both references. Correction lengths through eleven use multiplicities and a representative emission per surviving length. | All comparisons agree, including 21 nonzero derivatives at zero inputs. The joined tapes have 2,045,544 gates across seven instances. The arity-eleven rank-two case counts 5,070,449,683,572 correction instructions without materializing the full tape. |
| [Scatter and complete list inspections](preprints/dyadic-rank/check_cut_schedule.py) | 531 binary relations through order three including loops for the scan test, 65 permuted raw lists and six full odd-prime schedules. | 1,912 field runs give 21,645,376 reserved visits including 1,407,731 failed shore tests. The recursive and explicit counts agree. Two odd-prime schedules vary by field. |
| [Integer comparisons](preprints/dyadic-rank/check_cut_schedule.py) | $64\le k\le575$ at five weight bounds per exponent including $1$ and $2^k$. Additional integer fifth-root checks for 41,442 rank and threshold cases. | The 2,560 large-host comparisons give widths 15–20 and pass both polynomial recurrences. These checks use formulas for the large graphs. In 12,306 threshold cases $B_r>Q_r$. These are comparisons of upper bounds. |
| [Full signed reverse arc](preprints/dyadic-rank/check_cut_reverse.py) | $n=42,p=3,M=1$, 5,158,842 enumerated injections, weights in $\{-1,0,1\}$. All 28 requested primes, width 11, with 26,259,184 instructions across the tapes. | The total is 435. All 5,880 derivatives and 5,880 shifted CRT slot comparisons agree. Reading 210 fields of 28 bits at offset 37 gives every signed pin including 48 negatives, with the exterior unchanged. The longest program takes 937,828 gates. |

The final local output hashes are `a2b9bb7fb4826ac55e9a391a6fcb3bfa7b7e14c441962aa1ffdb27e4bda7cd9f` for `check_cut_build.py`, `682c656d01a838a35af3b67cbccd4348eea5717498a69be5435fafb6518acee5` for `check_cut_schedule.py` and `47651c54a96d4feeb9b20e436aff7305b88c5b3e5a39dd6f99810e768c3de180` for `check_cut_reverse.py`. The first run with the constructor comparison lacked a tie in the initial permutation group and failed the coverage assertion. Adding an empty two-vertex instance at arity two exercises equality at 29 gates in each orientation. The full model then passed.

### Tranche 96 checks

On 2026-12-28 all 108 tracked `check_*.py` models passed on nibbles under Python 3.12.3 with assertions enabled. The predecessor batch logged 105 starts, 105 passes and no failures, matching the entire set at `c6d944a57be1`. Those files are byte-identical at `335a2bf47c`. The three additions passed together at that revision. The predecessor batch log has SHA-256 `26af04f745ee14abf2e3553e01c0bddc22578e5f2ddab6ceb195ae8de6465866`. Run each from `preprints/dyadic-rank` with `python3 -B`. The full batch uses `--small` only for `check_neighbors.py` as in the [tranche 86 loop](#tranche-86-checks). These finite tests are independent of Lean.

| Model | Cases | Result |
|---|---|---|
| [Chain](preprints/dyadic-rank/check_cut_chain.py) | All 66,067 relations through order four, 146 accepted. The full scan includes 3,155,074 ripple columns and 334 degree increments with a carry. 166 tapes with 138,549 gates, 332 integer cases, 996 modular comparisons. | All 4,482 pins agree, including 314 negatives and 49 cancellations. Three packed cases recover 55 pins. At $n=42,p=3$ the integer reverse tape gives 5,104,008 injections and all 210 pins. Adding the reverse arc defeats all three guards at $m=13c+1$ for $c=1,2,4,8$. |
| [Numbering](preprints/dyadic-rank/check_cut_number.py) | 918 layouts, 32,346 registers, 5,508 fee comparisons. All 3,969 two-gate tapes on three registers with all binary inputs, answers and permutations modulo three. | 571,536 comparisons with forward tangents agree. 720 tapes have a triple alias. Across 31 packed programs and 92 rounds, numbering costs 110,664 against 146,996 allowed. |
| [Input, numbered registers and CRT](preprints/dyadic-rank/check_cut_traffic.py) | 12,969 conversions. Four chain runs followed by one run per quotient route and a fitting rank-one walk fallback. | All 125 signed queries agree over 69 prime rounds across the seven runs. There are 3,434 input reads and 1,717 slot updates. Numbering, input and CRT changes balance against the reference charges at every tested host. The replay on both sides includes the Python model’s extra reads on literals. These examples do not run exponential search. |

The local SHA-256 hashes of the final model logs in table order are `044daebc9f3fce56b44515250122b954ef29c7566665d45a1ac9d5973004c41f`, `268740171de9318dd518f744fa9be3f7a944663e0f3a7847df06e2dd61490f9e` and `3cb0324890bf1924bed0091d253bd24e46dfd4b14ee52f7063f998a51ee11f7c`.

### Tranche 95 checks

On 2026-12-28 all 105 tracked `check_*.py` models passed under Python 3.12.3 on nibbles with assertions enabled. The 100 predecessor scripts are byte-identical to `d2d8a525d8a4`. The first batch included those 100 plus the new original-neighborhood model. The five additions were rerun together at `97d49d1e6a`. Matching starts and passes cover the tracked set with one repeated model across those batches. Reproduce from `preprints/dyadic-rank` with `python3 -B` for each file and `--small` only for `check_neighbors.py`, as in the [tranche 86 loop](#tranche-86-checks). These checks are independent of Lean.

| Model | Cases | Result |
|---|---|---|
| [Original grouping](preprints/dyadic-rank/check_cut_quotient.py) | 423 tapes with 7,540 buckets, including 1,369 equal labels, and 3,542 returns. 846 integer runs and 2,538 modular comparisons. | Values and adjoints agree with enumeration of 74,740 injections. Of 15,310 pins, 3,155 are negative and 646 cancel. At 744 zero inputs the partial is nonzero. A further 65 packed runs give 95 signed replies. |
| [Loop completion](preprints/dyadic-rank/check_cut_cover.py) | 80 tapes, 335 direct and 58 indirect cells, 160 integer and 320 modular runs. | All 1,800 pins agree, including 293 negative results. At $p=3$ the complete 64-vertex graph and six cliques together on 64 vertices each give 64 events after completion, down from 254,016 and 33,786 respectively. |
| [Source bank](preprints/dyadic-rank/check_cut_source.py) | All 4,572 programs through three registers and two gates, 13,716 replays, 13,713 dual sweeps. A walk tape and empty tape on one dirty bank give seven additional replays. | Direct staging, saved bits and dual references agree. The source charges fall from 13,835,994 to 9,169,528 and from 62,050,524 to 37,091,679 with reuse. |
| [Word guard](preprints/dyadic-rank/check_cut_guard.py) | 531 comparisons, 237 refusals, 156 equalities, two width-zero cases. Four separate integrated successes. | All comparisons agree with the degree products at 1,846,244 columns. One source per admitted host gives 71,796 reads across 46 prime rounds and all 100 signed queries agree. |
| [Both tests](preprints/dyadic-rank/check_cut_select.py) | Four increasing tournaments at $m=13c+1$ with $c=1,2,4,8$ stop at the double miss. Three admitted hosts use the first route once and the second twice. | Eight refusals generate no quotient tapes. The successes store 44,329 gates and three stops, execute 677,636 gates across 43 prime calls and recover all 90 pins, including 20 negatives and 25 cancellations. |

The local batch logs have SHA-256 `e52e3aa16efd05ea4beb0cb0cab7103c0d2acdd4de380dc3beada78c7c801f17` for the 101 runs and `6db76b99480a420ccb2fc66c98b9a666cd2710c7e0b00505fa83536b534ce6a2` for the five-file rerun. They record Python results only.

### Tranche 94 checks

All 100 bounded Python models passed on nibbles under Python 3.12.3 with assertions enabled on 2026-12-28. The 95 predecessor files are byte-identical to `b144f1a26a6a`. All five new files were rerun together at `ff57dc3a51`. The two final logs have matching starts and passes and cover each tracked script exactly once. Run from `preprints/dyadic-rank` with `python3 -B` on each file. The [tranche 86 loop](#tranche-86-checks) covers the full suite, with `--small` only on `check_neighbors.py`. These are finite models independent of Lean.

| Check | Coverage | Result |
|---|---|---|
| [Sparse pivots](preprints/dyadic-rank/check_cut_pivot.py) | 2,067 binary rectangles through three by three at 2, 3 and 5, plus 290 directed host runs with loops and repeated entries. | All 16,518 rectangle entries and 26,300 host entries agreed. The two batches encountered six and seven rank drops. Their scheduled charges were 539,685 and 591,692 units. |
| [Finite synthesis](preprints/dyadic-rank/check_cut_synth.py) | 4,478 two-instruction tapes, 17,353 ordinary samples and 67,885 dual evaluations. Separate graph checks used 160 emitted programs and 47,904 instructions. | The 39 classes agreed. Four examples hide a derivative at zero from scaled pins. At two and three the first hit for $xy$ took 371 tests. For $xy+1$ the first 3,969 candidates failed and the search succeeded after 401,084 tests. Tight and extended limits gave identical tapes and counters. With reference rows the latter search visited 414,279 rows at two and 408,365 at three. All 640 graph evaluations matched 2,792 enumerated injections. |
| [Packed files and staging](preprints/dyadic-rank/check_cut_file.py) | 1,890 port accesses, 4,486 synthetic runs with 486 full aliases and a 19-prime signed profile. | The forward Jacobians agreed. The profile used 57,712 gates, 6,354,020 register probes and 57,731 staged records. Direct staging saved 8,948,552 units. All 30 signed pins matched 144 injections. |
| [Bias and addressing](preprints/dyadic-rank/check_bias_readback.py) | 65,536 exhaustive small words, 264 wider words and 432 profiles including 24 empty cases. | All 27,540 sites matched. The short final adder saved 6,281,015 columns before 6,013 complement steps. Inverse indexing used 1,076,460 columns. |
| [Combined walk branch](preprints/dyadic-rank/check_cut_dispatch.py) | Empty and singleton hosts, a directed four-middle example and a complete loopless digraph of order five with duplicate entries. | Across 48 prime runs and 113,844 gates all 66 shuffled signed queries matched direct enumeration. On the last host $W=80>Q_1=31$ yet all 4,621 instructions fit at each of the 18 primes. The models allocate only the touched bank prefixes and guards. |

### Tranche 93 checks

All 95 bounded Python models passed on nibbles under Python 3.12.3 with assertions enabled. The 90 predecessor scripts and the five new scripts each ran sequentially in separate batches. The final logs cover every `check_*.py` script exactly once across the two batches. The [tranche 86 loop](#tranche-86-checks) reproduces the suite, with `--small` only on `check_neighbors.py`. The results in Sections 406–407 are finite checks independent of Lean.

| Check | Coverage | Result |
|---|---|---|
| [Directed cuts](preprints/dyadic-rank/check_cut_program.py) at `85d18db41c` | 91 hosts, 1,101 programs, 2,946 collision leaves and 864,748 instructions. Basis inputs tested 16,884 walk entries. | 734 profiles matched 37,878 enumerated injections. On ordered $K_{3,640}$ the expanded code used 286,282 instructions against the old 408,960-key floor. |
| [Screened hybrid](preprints/dyadic-rank/check_cut_load.py) at `4a7e87ece5` | 92 hosts with three fractional coordinates, 47 excluded host and prime combinations, 1,657 programs and 736 profiles. | All signed entries agreed. There were 13,174 expansions and 64,178 direct rectangles. All 184 local tests passed. In a separate size stress test with $p=3$, $r=2^{5j}$, $n=2^{10j+3}$ and a padded matching, the root alone exceeded the sufficient bound for 90 of 120 values, first at $j=31$. |
| [Bit records](preprints/dyadic-rank/check_cut_records.py) at `bf827b543e` | 6,743 synthetic runs including 630 full aliases. 36 more prime sweeps shared dirty records across 12 signed profiles. | Encodings, bounds, image updates, guard bits, Jacobians and signed reconstruction agreed. Each successful extra charge left three guarded accesses unused. |
| [Blocked moments](preprints/dyadic-rank/check_cut_fast.py) at `62fa4a9648` | Modulo 3, 5, 17 and 257, 636 rectangles and 1,272 grids with 7,640 entries. Of 1,384 tiles, 1,208 touched a partial boundary. | All entries and the 12 sieves agreed with the direct checks. Of 600 leaves, 120 had fewer rows than the split index. Integer checks covered 296 recurrence steps, 3,264 short and 4,992 paired cases. |
| [All odd primes through output](preprints/dyadic-rank/check_cut_odd.py) at `89b85b1c27` | $p=3$, $M=2$, two complete halves of order four with a matching deleted across them. Both root ranks drop from four to three modulo three. | All 22 primes through 83 ran 142,232 gates and 35,845,236 bit probes. All 40 entries matched 2,112 injections. Width 22 at offset 13 cost 25,720 to copy. |
| [Moment program through output](preprints/dyadic-rank/check_cut_odd.py) | Complete digraph of order five, 18 odd primes through 67. The model uses 24 padded squares of side sixteen at three and trims unused blocks for 408 squares of side four at the other primes. | 79,652 gates and 19,457,390 record bit probes. All 25 entries matched 120 injections. Width 18 at offset 13 cost 12,075 to copy. Both output examples checked guard bits, the exact affine identities at the full price widths and the direct search allowance. Only touched record prefixes and guards were allocated. |

### Tranche 92 checks

All 90 bounded Python models passed on nibbles with Python 3.12.3 and assertions enabled. The 87 predecessor scripts ran sequentially. The three new scripts ran separately. The [tranche 86 shell loop](#tranche-86-checks) runs the complete set, with `--small` only for `check_neighbors.py`. These are finite models independent of Lean. The new tests are summarized in Section 389.

| Check | Coverage | Result |
|---|---|---|
| [Stream stamps](preprints/dyadic-rank/check_stream_stamps.py) | 5,837 inputs including 474 with loops. Across 24,103 rows, 56,811 of 100,927 targets repeated. There were 167 positive power-of-two lengths. | The cursor, degree counts, bitmap, first hit, multiplicity and charge agreed, with 43,592,201 units. The loopless subset had 5,266 inputs. Controls cover a malformed terminator, a false universal row with a loop and 15 final-increment overflows at reduced width. |
| [Dual program](preprints/dyadic-rank/check_stored_jet.py) | 135 hosts and 566 programs with 1,974 leaves, 470,856 binary operations and 423,268 reuses. Two weight choices over integers and modulo 2, 3 and 17. | 4,528 reverse sweeps and 73,056 single-site marks agreed with enumeration. The integer answers included 3,956 negatives and 916 cancellations. The model uses equal binary columns and tests both direct and moment evaluation. It does not implement the general host factorization. |
| [Shared pair code](preprints/dyadic-rank/check_stored_dag.py) | 540 programs with 64,177 instructions. There were 6,652 eligible pairs and 4,079 distinct sets summed over instances. | 1,620 single-prime runs checked 192,531 frames. Separate CRT runs used 6,520 sweeps to reconstruct 8,274 signed outputs including 1,860 negative values and 332 cancellations. Four empty profiles used no primes. |
| [Charges and conditions](preprints/dyadic-rank/check_stored_dag.py) | At `b3be7e1a82` all 540 affine expansions checked at the declared widths with the identical screening term omitted. At $p=3$, 270 incidence comparisons used $r=1,2$. | Total bus slack was 1,072,712. The strict aggregate and raw excess tests each passed 253 cases. The stronger pointwise condition $u_x+v_x\le T_r$ passed 200. |
| [Rank-two obstruction](preprints/dyadic-rank/check_stored_dag.py) | Code length only, $p=3$ and $m=28,54,80$. | Lengths 2,749, 9,405 and 20,117 exceed 1, 2 and 3 times the respective quotas 560, 1,054 and 1,548. |

Checkpoints `1ae736cd08`, `b398de9401` and `6da1c9ea77` add the readers and program models. `b68e6a9545` adds the shared signed reconstruction and aggregate comparisons. `b3be7e1a82` tests the expansion of Section 387 and uses the unit-divisor residue width throughout the CRT sweeps.

### Tranche 91 checks

All 87 bounded models passed on nibbles with Python 3.12.3 and assertions enabled. The 84 earlier scripts ran sequentially. The three new scripts ran separately, with the overlap and mark checks repeated after their final changes. The [tranche 86 shell loop](#tranche-86-checks) reproduces the complete set with `--small` only for `check_neighbors.py`. These tests are independent of Lean. Sections 372–373 and 375 give the results and limitations.

| Check | Coverage | Result |
|---|---|---|
| [Field addresses](preprints/dyadic-rank/check_packed_address.py) | 26,256 address cases with 21,970 overflows. The 5,307 inputs of Section 358 gave 21,244 threshold tests. | 964,392 fields and 5,382,108 bit probes used 141,855,380 address-adder columns against an allowance of 237,027,224. |
| [Signed pins](preprints/dyadic-rank/check_separator.py) | At $p=2$, 4,166 directed and 1,100 symmetric supports with 587,798 ternary labellings. Of 248,258 closed choices, 178,366 had at least $p$ shared vertices and 53,656 had both ordinary sides nonempty. | 1,737,806 calls and 4,359,160 pins, including 261,730 negatives, 1,068 cancellations and 15,688 pins with a nonzero opposite-side term. The incidence graph used at most two mixed labels on all 1,100 symmetric inputs and attained two in 280 cases. |
| [Repeated entries](preprints/dyadic-rank/check_separator.py) | Another 100 repeated inputs at order eight and $p=0$ through $4$, including 50 asymmetric supports. The zero case tests only the identity. Both sets of signed cases check the raw multiplicities. | 700 calls and 3,200 pins with 422 negatives, 24 cancellations and 464 pins with a nonzero opposite-side term. Violating closure and omitting a required call each lose six assignments in the negative controls. |
| [Choice of writer](preprints/dyadic-rank/check_separator.py) | Six two-row staircases and 15 unions of a matching and a ten-partite graph under two to four universal vertices. Another 50 numerical tests cover powers of two from $2^{40}$ through $2^{64}$. | Four intended staircase splits recovered, none cheaper. Coefficients total 601,314 originally and 856,178 for seven calls. All 15 other splits recovered, 12 cheaper. Totals 1,868,555 originally, 837,360 for seven and 831,847 after selection. |
| [Price arithmetic](preprints/dyadic-rank/check_separator_meter.py) | 10,678 synthetic comparisons including 2,502 strict wins and 2,509 ties. | 1,161,674 raw occurrences and 34,680,646 adder and comparison columns. This isolates arithmetic from the survey implementation. |
| [Workspace](preprints/dyadic-rank/check_separator_meter.py) | 20,066 lengths with one synthetic signed field per leaf and deliberate writes throughout the allowed prefix. | 1,600 successes and 13,044 late refusals. All seven first-failure positions occurred. Length, suffix and successful sums agreed. |
| [Ranks](preprints/dyadic-rank/check_separator_meter.py) | 4,880 closed colourings with shared vertices chosen among universal ones on symmetric supports through order five. | 129,448 sibling comparisons with 136 increases of exactly two. |
| [Degree scan](preprints/dyadic-rank/check_separator_meter.py) | 5,267 hosts and 21,999 rows including two empty inputs and one order-nine case with 22,544 raw entries. | 90,213 occurrences, 54,767 repeats, 292,638 probes and 424,294 arithmetic columns. The ordered hits gave 3,245 empty, 1,627 singleton and 395 multiple cases. |

### Tranche 90 checks

All 84 bounded Python scripts passed on xanthe with Python 3.14.4 and assertions enabled. The [tranche 86 shell loop](#tranche-86-checks) includes `--small` for `check_neighbors.py`. The three new [documented commands](preprints/dyadic-rank/README.md) also passed together after the final model changes. Sections 358–359 summarize these checks. They are independent of Lean.

| Check | Coverage | Result |
|---|---|---|
| [Indexed scan](preprints/dyadic-rank/check_packed_components.py) | 4,166 directed and 1,100 symmetric inputs, eight balanced schedules and 33 mixed examples | 79,909 visits, 17,708 joins and 19,588 moves. The scan used 1,602,052 probes and 118,220 arithmetic columns. |
| [Live columns](preprints/dyadic-rank/check_packed_components.py) | Dirty initial bits, two sums, 21,244 overwrites of the survey interval followed by threshold tests, 32 live splits | The sums used 1,457,236 probes and 434,188 columns. The tests used 2,322,820 probes and 16,302,924 columns. Tags, totals and the unused suffix survived the overwrites. |
| [Common incidence](preprints/dyadic-rank/check_component_average.py) | 17,790 binary rectangles through four by four and 19,804 choices of a common one | 24,470 valid deletions. The common column was outside the chosen basis in 7,650 cases. |
| [Averages](preprints/dyadic-rank/check_component_average.py) | 1,100 symmetric inputs, 3,261 closed colourings, 19,566 quota tests and 22 examples with private paths | 75 cutoffs below a retained local rank. Excess improved the square-degree allowance in 1,828 cases. Integer tests checked 4,360 thresholds and 17,440 quotas. |
| [Signed sums](preprints/dyadic-rank/check_joint_split.py) | 65,535 word pairs with representable sum, 431,860 vertex and colouring choices at two paths, 25 repeated-list cases at three paths | 494 word cancellations. At two paths 115,332 closed choices gave 1,978,704 pins, 97,292 negative. At three paths 1,125 pins included 18 with two nonzero contributions and five cancellations. Both missing-hypothesis examples failed as predicted. |
| [Discovery](preprints/dyadic-rank/check_joint_split.py) | Six scaled connected examples on 1,344 vertices in total, plus 114 two-row trials | Coefficients summed to 440,256 originally, 353,348 with the intended split supplied and 358,066 with automatic discovery. Four splits won and both at $t=2$ retained the original. Two universal rows blocked every trial. Integer arithmetic checked 45 large scales, 32 gap comparisons and 25 two-row comparisons. |

### Tranche 89 checks

All 81 bounded Python models passed independently of Lean on xanthe with Python 3.14.4 and assertions enabled. The sequential loop covered 78 earlier scripts and `check_component.py`. The tape and rank scripts passed separately. A repeat of all three new scripts together also passed. The [tranche 86 shell loop](#tranche-86-checks) includes the `--small` option for `check_neighbors.py` and now runs all 81 [documented commands](preprints/dyadic-rank/README.md).

| Check | Coverage | Result |
|---|---|---|
| [Component names](preprints/dyadic-rank/check_component.py) | All 4,166 directed loopless supports through order four and 1,100 symmetric supports through order five. Compared names with undirected flood fill. | 67,669 raw occurrences, 16,018 joins and 16,623 changes of name. Among 99,934 colourings, 12,226 were closed. Of 44,708 comparisons, 11,636 strictly reduced the residual score. |
| [Bidding](preprints/dyadic-rank/check_component.py) | 160 larger directed mixtures, 956 threshold trials, 283 live splits and 5,903 eligible comparisons. Also tested a clique and path, ten added isolates and twelve swapped hosts. | 104 wins including 35 at positive indices. The clique and path saved 15 before the isolates and tied afterwards. At order 256 the two-part and three-part savings were 1,638 and 8,142. |
| [Linked banks and surveys](preprints/dyadic-rank/check_component_tape.py) | 5,274 bank images, 68,171 arcs, 18,404 name changes, 103,948 size columns, 509,004 grouped addition columns and 4,730,040 panel operations. | 66 selections, 398 trials and 603 surveys gave 60 splits, 28 at positive indices. Counted 13,852,644 tape operations excluding probes. |
| [Delivery](preprints/dyadic-rank/check_component_tape.py) | 32 attempts and 196 prime sweeps. The keyed route was covered at selection only. | 12 early, two first and four second refusals. Of 14 answers, seven fit exactly and four used the merge. All 204 signed pins matched, including 124 negative. |
| [Rank certificates](preprints/dyadic-rank/check_component_rank.py) | 1,100 symmetric inputs with 5,325 local VC cases and 80 exclusions. | 3,261 covers including 1,686 unchanged residuals and 9,783 quota checks. |
| [Connected limitation](preprints/dyadic-rank/check_component_rank.py) | Six universal-vertex examples, 1,344 vertices, 2,340 extra directed arcs and 57 thresholds. Large parameters used integer arithmetic only. | Each maximum sibling rank rose by one. All six kept the original writer. The arithmetic grid covered 2,036 threshold tests, 1,079 scale estimates and 32 strict gap comparisons. |

### Tranche 88 checks

All 78 bounded Python models passed on xanthe with Python 3.14.4 and assertions enabled. The sequential loop covered the 75 older scripts and `check_peel.py`. All three new scripts also passed together after the repeated-extraction test was added. The [tranche 86 shell loop](#tranche-86-checks) now runs all 78. See the [command table](preprints/dyadic-rank/README.md). These are independent checks of finite models.

| Check | Coverage | Result |
|---|---|---|
| [Maximality and rank](preprints/dyadic-rank/check_peel.py) | All 1,100 symmetric loopless supports through order five, 33,867 colourings and 2,138 eligible witnesses | All gave the same final residual after earlier removals. Of 28,186 directed rank comparisons 1,676 were strict. The maximum decreased 545 times and the residual minimum 500 times. |
| [Directed pins and orders](preprints/dyadic-rank/check_peel.py) | 4,166 directed inputs through order four and six small mixed hosts in two orders | 1,812 closed cases compared 21,579 pins including 4,637 negative. The 2,354 crossings compared 28,176 entries after filtering. At $p=3$ four mixed cases gave 1,920 pins including 960 negative. Two separate short deliveries ran 44 prime sweeps. |
| [Three columns](preprints/dyadic-rank/check_peel_tape.py) | 21,058 probes on 5,266 host cases, 11,308 overlay and 52,398 synthetic length tests | 10,526 early declines and 10,532 successful scans. The columns transferred 219,436 bits for 1,316,616 operations excluding probes. There were 20 live pairs, 5,804 idle cases and 4,708 crossings. |
| [Delivery](preprints/dyadic-rank/check_peel_tape.py) | 41 dirty-tape attempts, 234 prime sweeps on the short routes | 11 early, 12 first and four second refusals. 14 answers included seven exact fits and four merges. Readback gave 176 entries including 60 negative. |
| [Residual covers](preprints/dyadic-rank/check_peel_cover.py) | 1,654 witnesses including 500 different from the computed colouring. 2,110 covers including 456 using unchanged filtering. | 378 equalities with the measured mass. Splitting at blanks improved 511 subtree rank estimates. The nonempty trace version improved 1,484 tiled estimates. |
| [Quarter swap and obstruction](preprints/dyadic-rank/check_peel_cover.py) | 12 small reordered hosts with selector replays, six with tripartite blocks. Large counts used integer arithmetic only. | 12 quarter estimates, 2,114 scale inequalities, 1,586 threshold checks and 56 gap comparisons. |

### Tranche 87 checks

All 75 bounded models passed on xanthe with Python 3.14.4 and assertions enabled. The 73 earlier checks ran sequentially. The two new models also passed individually and on repeat. The [tranche 86 shell loop](#tranche-86-checks) picks up both new files. The [command list](preprints/dyadic-rank/README.md) includes the `--small` argument for `check_neighbors.py`. These tests are independent of Lean.

| Check | Coverage | Result |
|---|---|---|
| [Separation](preprints/dyadic-rank/check_islands.py) | All 4,166 loopless directed supports through order four, repeated raw entries and every colouring | 66,067 tests, 57,102 crossings and 8,965 closed cases. In 54 both sides had arcs. Compared 107,034 pins, including 18,554 negative entries. |
| [Signed delivery](preprints/dyadic-rank/check_islands.py) | All four short routes, 552 prime sweeps, both refusal positions and crossing fallback | 16 first and 14 second refusals. 18 answers including nine exact fits, 16 merges and two fallbacks. Of 302 final entries 138 were negative. Eight totals cancelled with nonzero pins. Merging 4,022 bits under 266 controls took 52,552 steps including readback. Keyed tests cover selection only. |
| [Tape](preprints/dyadic-rank/check_islands.py) | Every switch pattern through eight words at nine widths from two to 64, plus 11,323 synthetic interval tests | 4,599 panel merges, 274 exact fits, 32,274 words, 516,384 bits and 6,745,266 operations. Of 4,802 interval fits, 2,058 reused first-call workspace. |
| [Orders](preprints/dyadic-rank/check_islands.py) | 12 small mixed hosts built, eight also reordered. Large cases use integer formulas only. | 30 of 32 original arithmetic cases within quota, starting at $r=32$. All 12 large reordered calculations satisfied the stated numerical gap. |
| [Five counts](preprints/dyadic-rank/check_sides.py) | 4,375 root-closed directed supports through order six at one permuted order per size, 264 random cases and three examples | 4,642 hosts, including 4,606 with repeats, 4,550 asymmetric, 2,485 partially pruned and 2,636 with marks. All 46,420 individual comparisons passed. Equality $Z+e=2Z_5$ occurred 2,517 times. |
| [Alphabets and prices](preprints/dyadic-rank/check_sides.py) | 69,380 directed cuts and 4,640 padded right bounds including 766 unchanged right calls | Of 25,728 nonblank cuts, 24,580 met the nonblank cap with equality. 42 alphabets grew, one to seven. The order 128 staircase attained $64(1+3^{14})$. Of 6,336 arithmetic tests, 2,772 met the base-three threshold and 2,376 the base-seven threshold. |

### Tranche 86 checks

All 73 bounded models passed on xanthe with Python 3.14.4 and assertions enabled. The 70 earlier scripts ran sequentially. The three new scripts also passed individually, including a repeat of the record checks after adding the upper estimates for the staircase and of the tape checks after integrating the slot. To repeat the [documented cases](preprints/dyadic-rank/README.md) from the repository root, run

```bash
set -e
cd preprints/dyadic-rank
for model in check_*.py; do
  case "$model" in
    check_neighbors.py) python3 -B "$model" --small ;;
    *) python3 -B "$model" ;;
  esac
done
```

| Check | Coverage | Result |
|---|---|---|
| [Local formulas](preprints/dyadic-rank/check_tickets.py) | Each of open and mixed used 4,299 hosts including all 4,166 loopless directed supports through order four | Each checked 8,465 profiles and 119,934 entries, with 13,765 negatives and 67 cancelling totals with nonzero pins |
| [Grouped records](preprints/dyadic-rank/check_tickets.py) | 148,954 open and 134,713 mixed records | Mixed gave 88,372 distinct records at 26,939 keys. Five compiled examples used 55,282 instructions and 15 sweeps with 165,846 pushes and as many pops. |
| [Families](preprints/dyadic-rank/check_tickets.py) | 32 arithmetic checks each for Sections 309 and 310–311 | Constructed the order 512 block example, 15 complete hosts and six staircase components of orders 8 through 256 |
| [Rows and slot](preprints/dyadic-rank/check_resident.py) | 330 trees, 6,270 fork visits, 45,012 width checks and 4,166 slot batches | 660 successful scans, 330 exact fits and 599 short probes. The 94,016 records included 25,787 repeats and cost 5,068,440 moves. |
| [Five choices](preprints/dyadic-rank/check_resident.py) | 4,177 selections | 111 record wins including 108 ties, 1 open rectangle, 16 mixed rectangles, 4,048 walks and 1 keyed winner. The keyed and large block cases tested selection only. |
| [Short ports](preprints/dyadic-rank/check_resident.py) | 18 signed admissions, 9 exact fits, 14 early and 16 later refusals | 14 later refusals left changed tapes. The 196 prime sweeps gave 284 entries, 204 negative. Ten admissions used the record slot, including two with diagonal marks. |
| [Sibling paths](preprints/dyadic-rank/check_extension.py) | 1,146 orders including all 1,100 simple undirected supports through order five | 16,656 directed cuts and 20,004 comparisons across a cut. In 6,399 cuts the blank had more extensions than any nonempty trace. Six rank-one staircases had maximum nonempty multiplicities from 1 through 32 by powers of two. |

These are finite comparisons independent of Lean. They do not supply build or axiom evidence.

### Tranche 85 checks

All 35 bounded scripts passed on xanthe with Python 3.14.4 and assertions enabled. The run covered the [32 tranche 84 checks](#tranche-84-checks) and these three new scripts. The class model passed again after adding the full grid of small trace covers and identity minors. The models are independent of Lean.

```bash
set -e
cd preprints/dyadic-rank
python3 -B check_postorder.py
python3 -B check_rediscover.py
python3 -B check_selector_tape.py
```

| Check | Coverage | Result |
|---|---|---|
| [Saving rows](preprints/dyadic-rank/check_postorder.py) | 4,500 cases including 135 zero-width rows and 57 leaves | 9,000 admissions, 4,500 at exact fit, 12,939 short probes, 32,510 fork visits and 36,154 field comparisons |
| [Class selection](preprints/dyadic-rank/check_rediscover.py) | 4,352 choices and 66,299 signed coordinates including 3,134 negative values | 4 filtered rectangles, 36 mixed rectangles, 4,311 walk routes and 1 keyed route |
| [Cut certificates](preprints/dyadic-rank/check_rediscover.py) | 180 masked cuts and 4,096 pools of four rectangles | 165 asymmetric supports, 62 unequal class counts, 30 sides attaining $6r+1$ and 9,124 identity minors |
| [Host counts](preprints/dyadic-rank/check_rediscover.py) | 384 parameter pairs for Section 298 and 32 powers of two for Section 299 | Constructed the smallest hosts at orders 216 and 512 and checked counts and route only. Larger cases used arithmetic. |
| [Selector and signed tape](preprints/dyadic-rank/check_selector_tape.py) | 45,012 width checks, 38,400 exponent comparisons and 220 prime sweeps | 24 admissions, 16 early refusals and 20 later refusals. Of 352 entries, 264 were negative. The suffix survived on every admission. |

### Tranche 84 checks

All 32 bounded scripts passed on xanthe with Python 3.14.4 and assertions enabled. The run included the [28 tranche 83 checks](#tranche-83-checks) and the four new scripts below. The filtering script passed again after adding directed rank checks by exact elimination and strengthening the sharp example. These Python models do not run Lean.

```bash
set -e
cd preprints/dyadic-rank
python3 -B check_reuse.py
python3 -B check_transfer.py
python3 -B check_choice.py
python3 -B check_fusion.py
```

| Check | Coverage | Result |
|---|---|---|
| [One tape](preprints/dyadic-rank/check_reuse.py) | 6,637 fitting and 1,238 short prefixes. Six programs, 12 admissions and 12 refusals. | 178 sweeps, 1,256 residue entries, 86 signed coordinates including 38 negative and 44 role sums. The probe credit was 3,828 on 682,879,008 tape operations. Eight tails changed after the output, all within the work area. |
| [Recurrence and filtering](preprints/dyadic-rank/check_transfer.py) | 4,166 small hosts, 33,033 exhaustive and 4,096 sampled support and mask combinations, 35 sharp examples. | 600,550 nonempty arity bounds, 666,076 emitted instructions, 2,408,025 recurrence comparisons. Of 115,605 cuts, 60 grew in alphabet size. Of 231,210 directed ranks, 70 positive ranks tripled. Sharp examples had 1,560,240 injections in total. |
| [Capped comparison](preprints/dyadic-rank/check_choice.py) | 4,246 jobs, 25,626 root entries and 95,610 products. | 4,244 template choices including one tie and 3,419 zero counts. Two keyed choices. All 76 dense obstructions bypassed sizing. With $n=128,p=4$ and a crossing block of part size 36 the counts tied at 93,312. |
| [Three choices](preprints/dyadic-rank/check_fusion.py) | 16 rectangle, 4,154 walk and one keyed choice. Compared 83,075 signed coordinates, including 150 negative. | The numerical gap held for 384 parameter pairs. The single materialized gap host had $n=216,r=1,p=3$, with 851,868,576 injections by the block formula. Its filtered class volume fell below $Q$. |

### Tranche 83 checks

All 28 bounded Python checks passed with assertions enabled on xanthe. The [25 tranche 82 checks](#tranche-82-checks) were repeated. The three new scripts below model finite cases independently of Lean. Section 283 records their scope.

```bash
set -e
cd preprints/dyadic-rank
python3 -B check_wire.py
python3 -B check_local.py
python3 -B check_crossings.py
```

| Check | Coverage | Result |
|---|---|---|
| [Consecutive tapes](preprints/dyadic-rank/check_wire.py) | 1,143 probes, 10,795 word round trips, ten programs | 26 refusals and 20 admissions. In 94 sweeps the model read 2,019,714 frame records and returned 810 residue entries. The admitted runs charged 655,218,964 extra operations and moves. All 110 signed entries including 18 negative values and 56 role sums matched enumeration. |
| [Local recurrence](preprints/dyadic-rank/check_local.py) | All 4,166 loopless directed supports through four vertices at five arities, plus 140 emitted programs with 666,076 instructions | The local estimate improved 20,071 of 20,830 comparisons. There were 1,480 cases with incomparable nonblank cuts. Other checks included 224 matchings, 2,160 price comparisons and 15 padded blocks, one materialized. |
| [Crossing pairs](preprints/dyadic-rank/check_crossings.py) | 145 matching and complement pairs, plus 144 signed jobs | Each matching lost every arc. Each complement retained all arcs and failed the sufficient test in both orders, though adjacent partners reduced the recurrence in all 145 cases. Unit weights gave 2,256 injections in the two small examples. Filtering shortened 114 signed inputs and preserved all 5,208 entries and 816 sums. |

### Tranche 82 checks

All 25 bounded Python checks passed with assertions enabled on xanthe. The four new checks exercise finite models. The remaining 21 repeat the [tranche 81 checks](#tranche-81-checks). They do not run Lean or check the proofs.

```bash
set -e
cd preprints/dyadic-rank
for check in check_{survey,trace,emit,keys,gauge,shores,single,levels,capped,bias,prune,twins,mixed,twin_prices,spool,walk_tail,inplace,pin_orbits,online_bank,pin_filter,moment_width,relocate,bank_growth,flat,fast_rank}.py; do
  python3 -B "$check"
done
```

| Check | Coverage | Result |
|---|---|---|
| [Shared tape](preprints/dyadic-rank/check_survey.py) | 2,084 tape sizes, 30,546 candidate ports, 41,656 guards | Exact setup costs including 16 failed carries. Among 8,856 histories there were 4,157 completions, 1,728 initial refusals and 2,971 later refusals. |
| [Signed pages](preprints/dyadic-rank/check_survey.py) | 20 runs including 10 later refusals | 162 signed entries and 48 sums for decoded jobs matched enumeration. |
| [Row families](preprints/dyadic-rank/check_trace.py) | All 65,814 families on zero through four columns, 656,843 shattered sets | $Q<2^r$ in 65,734 cases, with 1,594 cases attaining $Q$. Separate examples attained the chain and mixed bounds on 33 and 36 rectangles. |
| [Growth and prices](preprints/dyadic-rank/check_trace.py) | 19,250 branches, 3,850 full steps, 4,200 coefficient choices | 12,600 price substitutions passed. |
| [Syntax and registers](preprints/dyadic-rank/check_emit.py) | 148 unpruned programs, 1,647,932 instructions, 1,628,340 records, 2,298,033 sizing columns | Exact peaks matched in every case. Residues modulo 2 and 7 matched 296 totals and 2,522 entries. Of 296 layouts, 288 had smaller files and narrower addresses. |
| [Active report IDs](preprints/dyadic-rank/check_keys.py) | 147 programs, 283 level tables, 433 mark resets, 293,650 updates, 118,964 reports | All 929,667 instructions counted by the reference, all 147 peaks and 441 price comparisons matched. Counts included 447,576 reserved frame tests among 1,084,187 events. Direct enumeration matched 1,099 signed entries and 367 role sums. |

### Tranche 81 checks

All 21 scripts below passed with assertions enabled on xanthe. These bounded Python checks exercise integer models and explicit examples. They do not execute Lean, check proofs or establish asymptotic bounds.

```bash
set -e
cd preprints/dyadic-rank
for check in check_{gauge,shores,single,levels,capped,bias,prune,twins,mixed,twin_prices,spool,walk_tail,inplace,pin_orbits,online_bank,pin_filter,moment_width,relocate,bank_growth,flat,fast_rank}.py; do
  python3 -B "$check"
done
```

| Check | Coverage | Result |
|---|---|---|
| [Counter and pool](preprints/dyadic-rank/check_gauge.py) | 1,013 carries, 5,688 pairs of tapes, 4,800 protected histories | Early turnaround saved 3,046,524 of 9,448,184 setup operations. Of the histories, 1,536 lacked scratch, 704 refused the first put, 1,456 refused later and 1,104 finished. |
| [Usable prefix and pages](preprints/dyadic-rank/check_gauge.py) | 6,016 overflow histories and 75 page cases across both policies | 4,352 first refusals, 1,339 protected recoveries after later refusal and 325 completions in the overflow histories. For admitted pages 448 entries and 136 sums matched enumeration of the decoded jobs, bypassing the modular solver. |
| [Sibling signatures](preprints/dyadic-rank/check_shores.py) | All 74,963 binary rectangles of dimensions zero through four | The rank histogram was 25, 676, 10,368, 41,334 and 22,560 at ranks zero through four. Selected columns distinguished the supports. |
| [Signed injections](preprints/dyadic-rank/check_shores.py) | 143 cases with both full and pruned expressions and another 70 using pruning | The full lengths matched 749,987 instructions. Integer reverse accumulation matched 2,974 direct entries and 659 sums. Section 254 at eight vertices and three middle roles gave 2,112 with unit weights and 426 with signed weights. |
| [Program prices](preprints/dyadic-rank/check_single.py) | 1,140 screen sizes and 330 screening and recovery cases | 8,580 comparisons of the single-program price passed. |
| [Level directory](preprints/dyadic-rank/check_levels.py) | 4,938 ordered inputs, 10,686 levels, 18,360 splits including 1,696 with an empty side | Of 78,510 raw occurrences, exactly the 74,806 non-loops were retained once each, representing 41,417 distinct arcs. All 86,896 label comparisons, 83,600 incoming tests and the address and directory bounds passed. |
| [Rank charges](preprints/dyadic-rank/check_levels.py) | 1,260 exact-rank and 2,520 small-rank comparisons | The measured price fit the row allowance. All 11,340 combined directory and program price identities held. |

The other 17 scripts repeat the [tranche 80 checks](#tranche-80-checks) for Sections 207–254.

### Tranche 80 checks

All seventeen commands passed with assertions enabled on xanthe. The checker sources match `3aacc7ead`. From [preprints/dyadic-rank](preprints/dyadic-rank/README.md) run the following six commands and the [eleven tranche 79 commands](#tranche-79-checks).

```bash
python3 -B check_capped.py
python3 -B check_bias.py
python3 -B check_prune.py
python3 -B check_twins.py
python3 -B check_mixed.py
python3 -B check_twin_prices.py
```

| Check | Cases | Results |
|---|---:|---|
| [First refusal](preprints/dyadic-rank/check_capped.py) | 18,144 protected words | 4,836 completions, 8,640 first refusals and 4,668 later refusals. In the 15-cell example the first word returned after 1,269 units through refusal and 347 for checkout. |
| Signed page at a full port | 126 runs | 42 each of completion, first refusal and later refusal. Enumeration agreed on 660 entries and 300 sums after decoding. |
| [Arbitrary usable length](preprints/dyadic-rank/check_bias.py) | 13,208 guards and 10,752 protected runs | 274 exact fits and 231 short by one among the guards. At widths $d_B$ and $d_B+3$ the runs gave 5,370 completions, 1,792 initial and 3,590 later refusals. Every charge difference matched the attempted adder count. |
| Signed page at an arbitrary cap | 32 runs | 8 completions, 8 initial and 16 later refusals. Comparing each pair of equal recovered words once gave 150 entries and 42 sums. Both page checks bypass the modular solver. |
| [Support pruning](preprints/dyadic-rank/check_prune.py) | 33,033 comparisons, 585 mask triples | The complete loopless host attained each mask bound. On 54 weighted cases, 753 raw occurrences fell to 507 and 2,094 walks to 1,200. All 1,044 entries and 279 sums agreed over 216 prime sweeps. |
| [Directed labels](preprints/dyadic-rank/check_twins.py) | 373,507 trials on 531 augmented inputs | 5,095 accepted. Degrees alone gave 13,122 false positives and arc containment alone 17,842. Another 23 inputs tested sparse lists around powers of two. |
| Rectangle and selection sweeps | 38 rectangle jobs, 19 selection cases, 17 automatic cases | The jobs emitted 238,027 instructions and matched 229 signed entries. Selection matched 480 entries including three invalid proposals. Automatic selection used seven closed, two open and eight walk runs and matched 445 entries. |
| [Mixed diagonal](preprints/dyadic-rank/check_mixed.py) | 1,100 undirected supports and 33,867 diagonal choices | All 10,650 attainable pair equalities survived. The mixed diagonal beat both constant choices on 172 hosts. Three signed examples matched 100 entries and 15 sums. At order eight the paired example gave excess 40. |
| [Price split](preprints/dyadic-rank/check_twin_prices.py) | 1,280 affine splits, 5,120 rank comparisons | 608 rectangle and 672 walk choices. The inequality including the residual held in all cases, with 744 positive residuals. |

The earlier checks again covered 9,072 capped runs, 4,166 loopless hosts, 11,876 single-bank runs, 5,914 permutation tables, 2,401 short online histories, 4,194 directed filters, 17,380 profile prices, 22,920 relocations, 5,487 bank transitions, 51,597 reservations and the 72-host archive sample. These bounded comparisons do not establish Lean elaboration, axiom dependencies or kernel replay.

### Tranche 79 checks

All eleven checks passed with assertions enabled on xanthe. The scripts match `0d59b2b84`. From [preprints/dyadic-rank](preprints/dyadic-rank/README.md) run the following two commands and the [nine tranche 78 commands](#tranche-78-checks). No Lean, builds, installs or typesetting ran here.

```bash
python3 -B check_spool.py
python3 -B check_walk_tail.py
```

| Check | Cases | Result |
|---|---:|---|
| [Tape primitives](preprints/dyadic-rank/check_spool.py) | 1,270 reads, 2,540 writes and 1,143 growth scans | 1,884 missed accesses. Checked contents and exact costs at and beyond the first blank. |
| Extending runs | 2,408 histories and 9,688 prefixes | 184,126 probes, 171,841 growth units and 2,949,046 total units against a summed allowance of 42,201,486. The Section 229 example used 2,109 units including 119 for growth. |
| Finite runs | 9,072 runs at widths 0–6 | 3,913 completions and 5,159 refusals, with 230,136 reservation columns. Every refusal preserved the preceding state. |
| Signed readback | 40 protected pages | Checked the saved words, 280 signed entries and 140 row sums. This check enumerates the decoded jobs and bypasses the modular solver. |
| [Walk excess](preprints/dyadic-rank/check_walk_tail.py) | 4,166 loopless digraphs through order four | 199,968 comparisons, 11,117 with positive excess. The maximum agreed with the complete host for all 240 choices of order, $r$ and $T$. Arithmetic checks include $r=0$ and independently chosen $T$ outside the schedule hypotheses. |
| Width and charge | 760 screen sizes, 220 screen and recovery tests | 2,640 price comparisons at arities 3, 4, 5 and 8. |
| Signed profiles | 18 cases and 252 prime sweeps | 348 entries and 93 row sums agreed with literal injections. Four inputs exceeded the walk allowance and fourteen passed at $r=1$. |

The finite computations test the models and examples. Lean elaboration, axiom reports and kernel replay remain pending.

### Tranche 78 checks

All nine commands completed with assertions enabled on xanthe in [preprints/dyadic-rank](preprints/dyadic-rank/README.md). The files match `4b22f5e96`. No Lean, builds, installs or typesetting ran here.

```bash
python3 -B check_inplace.py
python3 -B check_pin_orbits.py
python3 -B check_online_bank.py
python3 -B check_pin_filter.py
python3 -B check_moment_width.py
python3 -B check_relocate.py
python3 -B check_bank_growth.py
python3 -B check_flat.py
python3 -B check_fast_rank.py
```

| Check | Cases | Result |
|---|---:|---|
| [One bank](preprints/dyadic-rank/check_inplace.py) | 11,876 runs of 2,408 histories | 9,550 completions and 2,326 refusals preserving the previous state. Checked 43,577 successful prefixes and 1,527,958 guarded reads. |
| Overlap | 24,029 moves | 3,471 strictly overlapping payload moves and 2,882 widening passes overlapping other old fields. The four-command example used 17 pushes and 134 probes. |
| Carry guard | 21,609 runs | At widths 0–8 there were 8,733 completions and 12,876 refusals. The adders took 817,448 columns. Charging 1,273,820 probes with their addresses gave 12,223,040 total units including the columns. |
| Saved pages | 70 calls | 560 prefixes, 350 moves and 2,346,370 guarded reads. After release the other two words remained live. The decoded jobs gave 840 entries and 280 row sums by enumeration, bypassing the modular solver. |
| [Orbits](preprints/dyadic-rank/check_pin_orbits.py) | 5,914 permutations | Doubling agreed with literal cycles for every permutation of orders 0–7. Sixteen extra fee cases at powers of two distinguished trie height from counter width. |
| Degree and orbit filters | 1,557 inputs | 593 degree rejections. On 964 accepts, 16,990 keys fell to 5,259. The two identity fallbacks came from a weight mismatch and an arc mismatch. The 98 accepted single-cycle cases retained three keys each. |
| General output | 49,076 entries and 8,009 row sums | Agreement with enumeration, including 7,452 negative entries. Two examples used 143 modular queries at 26 openings. All 1,928 budget checks passed. The reduced affine charge including extra work was smaller in 1,924. |
| Checked one-pin output | 1,556 nonempty inputs | 272 accepts including 174 cases already zero by the degree guard. All 10,576 reconstructed entries and 544 budget comparisons agreed. One example used 13 modular queries and 13 openings. An additional eight-vertex example was transitive but the supplied translation had four cycles, so the gate declined. |

The seven earlier checks repeated the [tranche 77](#tranche-77-checks) coverage, including 9,688 online prefixes, 4,194 directed filters, 17,380 profile budgets, 22,920 relocation trials, 5,487 bank transitions, 51,597 reservation trials and the 72-host archive sample.

### Tranche 77 checks

All seven commands passed with assertions enabled in [preprints/dyadic-rank](preprints/dyadic-rank/README.md) at `8c855781d`. They use standard-library Python. No Lean toolchain or typesetter ran on xanthe.

```bash
python3 -B check_bank_growth.py
python3 -B check_relocate.py
python3 -B check_online_bank.py
python3 -B check_pin_filter.py
python3 -B check_moment_width.py
python3 -B check_flat.py
python3 -B check_fast_rank.py
```

| Check | Cases | Result |
|---|---:|---|
| [Bank growth](preprints/dyadic-rank/check_bank_growth.py) | 5,487 capacity transitions | Address widths 0–7. The growth and nested tests together made 31,860 expansions, 1,454 partial wipes and 504 returns. |
| Planned histories | 4,802 | 19,208 edits, 109,328 guarded reads and 4,546 refusals at one less bit. The sizing pass includes the candidate handle even on a zero-width request. |
| Bank switching | 70 graph pages | Each tried a short destination first. The old bank survived both trials and the page survived the successful move. |
| [Relocation](preprints/dyadic-rank/check_relocate.py) | 22,920 layout pairs | 764 source images. The guard rejected 11,772 short directories and 5,592 short payloads. The 5,556 moves included 774 narrower and 1,414 wider length fields. |
| Reads and retries | 223,003 reads | 3,329 successful retries. In 2,227 cases a refused insertion left the destination unchanged. |
| [Online sizing](preprints/dyadic-rank/check_online_bank.py) | 9,688 prefixes | 2,401 short and six longer histories. The model checked complete images, 335,732 guarded reads, 5,271 moves, charge and peak space against the reference. |
| Suspended graph pages | 70 runs each | One test moved a page twice. The online test performed 350 moves across 560 prefixes and checked 2,346,370 guarded reads. Each test matched 840 entries and 280 sums after decoding the page and evaluating the jobs by enumeration. Both bypass the modular solver. |
| [Directed filter](preprints/dyadic-rank/check_pin_filter.py) | 4,194 inputs | 3,954 rejections, including 3,882 that passed the previous guard. On 240 accepts, 4,443 representative pins reduced to 2,772. All 104,466 entries and 21,066 sums matched enumeration. |
| Filter costs | 20 price comparisons | The filtered allowance was lower in 18 cases. The recovery arithmetic passed 475 comparisons. |
| [Digit estimates](preprints/dyadic-rank/check_moment_width.py) | 15,840 each | The host, opening and path comparisons passed, as did 5,220 screen sizes, 1,440 screen and recovery comparisons, 3,936 leaf allowances, 4,224 injections, 1,056 normalizations and 17,380 profile budgets. |
| [Previous memory check](preprints/dyadic-rank/check_flat.py) | 75,536 edits | 518,896 guarded reads and 840 signed entries. |
| [Previous rank check](preprints/dyadic-rank/check_fast_rank.py) | 12,168 host budgets | 216 signed answers on 72 small hosts. |

The filter cases include all 4,096 subsets of both orientations of the six edges of $K_{2,3}$, 96 seeded samples and two modular examples. Only the last two use modular evaluation for the filter, with 221 residues across 26 openings. The other comparisons use pinned enumeration or the zero rule.

The digit checker compares numerical formulas. It uses integer intervals for fractional powers and does not allocate the large tables. For $n=5$, $e=20$, $M=3$, $p=3$, $r=2$, $A=12$ and $\alpha=16$ the injection estimate rises from 61,282,120,622,443,177 to 56,750,836,636,060,244,284. The point of this relaxation is explicit dependence on binary lengths. It can give a much larger numerical allowance.

### Tranche 76 checks

The four commands ran with assertions enabled from [preprints/dyadic-rank](preprints/dyadic-rank/README.md). They use Python's standard library and do not invoke Lean. The files match `637448964`.

```bash
python3 -B check_flat.py
python3 -B check_fast_rank.py
python3 -B check_compaction.py
python3 -B check_rank_scale.py
```

| Check | Cases | Result |
|---|---:|---|
| Reservation arithmetic | 51,597 | 47,388 refusals including 33,429 overflows with individually fitting inputs. 337 exact fits. |
| Dirty starts | 33,316 | All initial images through seven bits, $m\le3$ and $k,C$ in range. Only the reserved region changed. |
| Return | 473 | 151 successful returns, 82 busy refusals and 240 frontier misses. No writes. |
| Preflight | 25,185 | All 2,001 fitting length vectors for $m\le4$, $C\le8$. 2,538 accepts and 22,647 rejects including 4,002 oversized requests. |
| Four-command histories | 2,401 | 27,326 history and layout pairs. 5,184 successful launches. 75,536 edits and 518,896 guarded reads matched the reference. |
| Mixed storage and signed recovery | 70 | 140 nested placements, 70 fresh calls, 840 entries and 280 role sums. |
| Host and signed path budgets | 12,168 each | Factored bounds held. |
| Screening sizes and leaf rows | 43,056 and 31,941 | Public size bounds and rounded leaf comparisons held. |
| Injection and joint budgets | 3,042 and 11,466 | Common recovery and delivery terms cancel in the joint comparisons. |
| Archive sample | 72 hosts | 216 signed results including 52 negative values and 36 normalized counts matched enumeration. |

The [memory checker](preprints/dyadic-rank/check_flat.py), SHA-256 `8e0138ca804eeb6a4f7969f3f23d4d93b045b419188040fb8d7c615910787b2b`, tests $A=0$ through $5$ with each of $k,m,C$ in $\{0,\ldots,2^A+1,2^{64}+1\}$. It checks the two fill loops, the old contents outside the region, every stale tail, exact probe prices, both overlap directions and the per-edit bound. For $A=5,k=10,m=3,C=9$ reservation uses 30 columns. The two loops use 21 writes and 105 columns. Starting at 11 fails without a probe. Signed checks use the earlier packing, decoding and enumeration routines, bypassing the modular solver.

The [rank checker](preprints/dyadic-rank/check_fast_rank.py), SHA-256 `cdecf36930d97114c66294be7c326773bcbf55cca384f325298a5f7e654f2d4e`, compares formulas at 13 orders from 0 through 65,537, 13 ranks from 1 through 257, arities 3–8, internal role counts $0,p,2p+1$ and four input and width settings. It tests synthetic divisors by bit length. At $n=5,e=20,p=3,M=3,r=2,\alpha=16,A=12$ the injection formula using the framed screen allowance gave 3,820,227,459,652,000 against 61,282,120,622,443,177 after factoring. The separate sample with seed 76182 uses actual board divisors on directed and symmetric inputs of orders 0–8. The signed values come from the earlier archive reconstruction. No test runs the new Lean solver.

Both [tranche 75 checks](#tranche-75-checks) reproduced their recorded counts, including 124,018 storage transitions, 113,713 capacity comparisons, 2,520 signed entries and 28,899 leaf comparisons.

### Tranche 75 checks

Both scripts match `7aba633be` and ran from the repository root with assertions enabled. Each exited zero under its own limits. The [tranche 74 checker](#tranche-74-checks) also reproduced all its recorded counts.

```bash
(ulimit -v 32768 && ulimit -t 4 && timeout 5s python3 -B preprints/dyadic-rank/check_compaction.py)
(ulimit -v 32768 && ulimit -t 4 && timeout 5s python3 -B preprints/dyadic-rank/check_rank_scale.py)
```

The [compaction checker](preprints/dyadic-rank/check_compaction.py), SHA-256 `d444b6177c54df799679d84ae589cde34876bd248d580c2332466dd31f233307`, compared both arrays including stale tails to a separate tuple model.

| Exercise | Result |
|---|---|
| Reachable states from zero for $C=0$–6, $m=0$–3, words of all values at widths 0–3 and releases at indices 0–$m$ | 6,634 states and 124,018 transitions |
| Puts, with rejection categories counted in the given order | 35,748 accepted including 12,396 exact fits. 6,634 zero-width, 35,686 full-table and 21,442 short-payload refusals |
| Releases and reads at widths 0–4 | 12,500 successful releases, 5,374 idle and 6,634 outside. 12,500 successful reads and 110,040 guarded misses |
| Probe accounting on transitions | 48,726 moved bits at two probes each and 1,901,840 other probes. 4,548 overlapping right shifts and 2,684 overlapping left shifts |
| All length-four streams with widths 1, 2, 5 or releases at 0, 1, 3 | 1,296 streams. Exact and enlarged capacities passed 2,592 times. Reducing one positive capacity by one failed 2,430 times |
| Every capacity 0–63, valid old total and representable request | 113,713 comparisons. Discarding the carry would have falsely accepted 43,680 sums |
| Graph pages of orders 0–6 with duplicated arcs and arities 0–4 | 210 calls, 120 empty job lists, 70 held through moves in both directions and 66,840 relocated bits. Direct enumeration matched 2,520 signed entries including 1,014 nonzero, and 840 role sums |

The graph cases use [page packing](preprints/dyadic-rank/check_supply.py), [decoding](preprints/dyadic-rank/check_pages.py) and the [signed enumeration comparison](preprints/dyadic-rank/check_pool.py). They bypass the modular solver.

The [rank checker](preprints/dyadic-rank/check_rank_scale.py), SHA-256 `ee64bd4e5126eb8f1ef71c95fd4beab36af506c1c9a9cfd01823733a05805206`, tested 13 host sizes from 0 through 65,537, 13 ranks from 1 through 257, arities 3–8 and three weight and address settings. It bracketed fifth roots at denominator $2^{256}$ and required agreement of both endpoints after rounding the walk. It compared the survivor multiplicities to permutation cycle counts. All 28,899 leaf pairs, 9,126 path budgets, 3,042 injection budgets and 8,658 joint repeated terms passed. For $n=5$, $p=3$, three internal roles, $M=3$, $\alpha=16$ and $r=2$, the injection budget was 28,857,472,476,620 against $7\times5{,}314{,}170{,}311{,}232$. These are comparisons of formulas, with common host and reconstruction terms omitted. Neither checker executes Lean.

### Tranche 74 checks

The [supply and growth checker](preprints/dyadic-rank/check_supply.py) at `b633fe3a5`, SHA-256 `0917b3c4b7060ce9e444a127ddbadfef52a0707bb40406ecacd51cb16315dfc4`, passed under the following limits from the repository root.

```bash
(ulimit -v 32768 && ulimit -t 4 && timeout 5s python3 -B preprints/dyadic-rank/check_supply.py)
```

| Exercise | Result |
|---|---|
| Fixed zero fill, fee, placement and immediate return for orders 0–5 and page counts 0–9 | 60 exact banks |
| All five-step streams of two inserts and three release choices at orders 0–2, plus a 50-step stream reaching 17 slots at order 5 | 9,376 traces, 11,765 array comparisons counting shared prefixes once |
| Insertion and flag scan | 3,479 extensions, 1,232 reuses, 6,392 flag probes |
| Release and guarded reads | 2,353 successful drops, 636 idle and 4,065 out-of-range refusals, 16,159 live and 16,266 missing reads |
| Mixed graph orders and projected histories | 1,297 traces, 5,198 steps, 1,042 drops at absent orders, 1,195 extensions with another order live |
| Held reads at other orders | 2,358 reads, including 1,330 with a shared local index |
| Packed graph jobs with duplicated arcs, orders 0–6 and arities 0–4 | 70 calls including 40 empty directories of jobs, 840 signed entries with 338 nonzero values and 280 role sums matched enumeration |

The synthetic cases compare whole arrays, including released payloads, to a separate integer model. The graph cases use the [reservation sweep](preprints/dyadic-rank/check_reservation.py) and [page codec](preprints/dyadic-rank/check_pages.py), then reconstruct the jobs from stored header ends and reversed image ranges. The [signed comparison](preprints/dyadic-rank/check_pool.py) enumerates assignments directly. These checks do not run Lean, the modular solver or the earlier checker suites.

### Tranche 73 checks

The [bit-array checker](preprints/dyadic-rank/check_slab.py) at `e8d1b38f1`, SHA-256 `12854a25262bd94cb566382928426cfc25729b1b1bf6443951f4582d767692f7`, passed with assertions enabled. Reproduce from the repository root with

```bash
(ulimit -v 32768 && ulimit -t 4 && timeout 5s python3 -B preprints/dyadic-rank/check_slab.py)
```

| Exercise | Result |
|---|---|
| All page return orders for $0\le n\le2$, $0\le m\le3$ at three base and tail pairs, plus a five-page example | 91 traces, 1,970 whole-bank comparisons and 2,390 suspended page reads |
| Claim, release and retry | 636 accepted claims, 636 returns, 182 full refusals and 212 idle releases |
| Capacity and region return | 82 one-bit-short refusals, 1,320 busy refusals and 31 wrong-frontier refusals |
| Nested use with a live lower page and independently varied upper dimensions | 108 cases preserved the lower image and the outer sentinels |
| Five vertices and five pages | 4,763 persistent bits, 1,907 probes per successful edit and 4,763 probes per claim, read and release |

The test compares a bit array against separately assembled integer words and a free stack. It uses synthetic requests and the [tranche 72 codec](preprints/dyadic-rank/check_pages.py). It does not run the signed solver, Lean or any earlier checker suite.

### Tranche 72 checks

The [bounded model](preprints/dyadic-rank/check_pages.py) at `e4d33ef89`, SHA-256 `c1781fa680dbb6fc69b4b0aa7d917c27343c64547cf3a1139c32db2a67a88322`, passed with assertions enabled. Reproduce from the repository root with

```bash
(ulimit -v 32768 && ulimit -t 4 && timeout 5s python3 -B preprints/dyadic-rank/check_pages.py)
```

| Exercise | Result |
|---|---|
| Header with unequal endpoints and an independently specified word | The first endpoint occupies the high field and header zero is the low header. |
| Orders 0 through 5, all pairs of lengths within a page, deterministic payloads and flag intervals ending at capacity | 4,711 round trips matched. |
| Orders 0 through 2 with 0 through 3 pages, live empty requests, full header prefixes without images, and full pages | 20,435 reachable states including dirty payloads and stale stack prefixes. The model checked 27,304 claims, 33,819 full refusals, 48,424 returns and 12,380 empty releases. |
| Five vertices and five pages | 949 bits per page, 4,763 persistent bits, 14,243 setup units and 4,792 additional units per complete call. |

The state search uses synthetic requests, deduplicated at zero vertices. It enumerates every page number for release and checks the suffix against decoded vacancies. The model exercises the storage schedule only. It does not run Lean or the signed solver.

### Tranche 71 checks

The [independent checker](preprints/dyadic-rank/check_provision.py) at `cdbc5d1ce`, SHA-256 `557be0a7c8150e0eaa3b059917b263797bd59c4e2e232eb44de1ca1cbfa52689`, passed with assertions enabled. Reproduce the bounded run from the repository root with

```bash
(ulimit -v 32768 && ulimit -t 4 && timeout 5s python3 -B preprints/dyadic-rank/check_provision.py)
```

| Exercise | Result |
|---|---|
| Vertex counts 0–8, slot counts and both limits 0–4 | 931 plans fit and 194 overflowed. The one-slot order bounds also fit at every order 0–16. |
| All ordered disjoint positive runs in capacities 0–7, including touching runs, with requests 0–8 | 8,883 cases, 2,465 successes and 6,418 failures. First fit matched enumeration. Both read bounds held. |
| Up to three live runs of length 1–4, with requests 1–4 and gaps of one less than the request | 340 pairs succeeded at the last possible start and failed with one fewer cell. |
| Reachable tables for the plans below | 5,044 states, 5,734 acquisitions, 10,702 releases and 39,068 full-table rejections. No request within the limits failed with a free slot. |

The state search uses zero, one and two slots with length limits $(0,0),(0,2),(1,1),(1,2),(2,3)$ and three slots with $(1,1)$. It explores every release of a live slot and every pair of request lengths through the two limits. A preliminary attempt at larger three-slot grids reached a self-imposed 64 MiB limit. Those grids are excluded from the counts. Full-table cases count each request pair once per full state. These tests concern the allocator and its charges. They do not evaluate signed queries or Lean.

For five vertices, three slots and length limits $(2,3)$, the capacities are $(8,13)$ and the five arrays use 327 logical bits. The checked fills and host-size test cost 1,567 schedule units. Scanning past a live record to index one costs 122. Finding all three records occupied costs 185.

### Tranche 70 checks

The [bounded checker](preprints/dyadic-rank/check_bitmap.py) at `30a5a37e9`, SHA-256 `462474df445ad9bf6def6296a685775365a3bdfc6e112ea2544cd138dc9ae08d`, passed with assertions enabled. From the repository root run

```bash
(ulimit -v 65536 && ulimit -t 5 && timeout 6s python3 -B preprints/dyadic-rank/check_bitmap.py)
```

| Exercise | Result |
|---|---|
| Every bitmap of capacity 0 through 9 and every request at that capacity’s minimum port width | 14,261 cases, 33,546 probes, 3,572 successes, 1,548 failures with enough free cells in total |
| Two directed examples plus 1,200 seeded attempts and final cleanup | 255 acquisitions, 485 rejected requests, 255 releases including 175 out of order, 242 rejected releases |
| Ordered live readbacks from the current arrays | 3,284 readbacks, 561 with a nonzero base |
| Signed comparisons on a subset of readbacks | 298 comparisons, 3,878 entries including 576 nonzero, 1,259 role sums |
| Successful schedules | 44 charges strictly below the occupancy bound, all charges within that bound and the capacity bound |

The bit scan was compared with direct enumeration of possible starts. After interleaved operations the checker reconstructed both owner counts from the live table and compared each live directory with the [ordered bucket specification](preprints/dyadic-rank/check_destination.py). It used the [linked sweep](preprints/dyadic-rank/check_reservation.py) and the [carry test, absolute reader and signed enumeration](preprints/dyadic-rank/check_pool.py). The signed check enumerated assignments from decoded jobs and directly from the host. It did not run the modular solver or Lean.

For runs of lengths $2,3,2$ in seven cells, freeing the outside two left four free cells but no room for another run of three. In the second example a query starting at $(20,0)$ remained live across a release and a new placement at $(0,2)$. The latter used 942 allocator schedule units against the occupancy bound of 984. The five arrays occupied 503 logical bits.

### Tranche 69 checks

The [bounded checker](preprints/dyadic-rank/check_pool.py) at `e3cc90c7d`, SHA-256 `f271f733c37fc3938fd37cf8edb4c98982740257b0a869188db528b0f20d207d`, passed with assertions enabled. The command from the repository root was

```bash
(ulimit -v 65536 && ulimit -t 5 && timeout 6s python3 -B preprints/dyadic-rank/check_pool.py)
```

The checker imports the linked sweep, increment and pricing helpers from [check_reservation.py](preprints/dyadic-rank/check_reservation.py) and the independent ordered bucket specification from [check_destination.py](preprints/dyadic-rank/check_destination.py). It simulates writes and reads at absolute positions. Every attempted push checks both ports before writing. Each return checks the word prefixes against a snapshot held only in the test.

| Exercise | Result |
|---|---|
| All widths 0 through 5, representable capacities and requests, bases at most capacity | 19,407 word cases, including 6,231 carries |
| Sequential, nested and mixed plans at five orders with arities 0 through 3 | 2,288 trials, 1,106 accepted, 1,182 rejected |
| Capacity failures | 681 trials with a demand exceeding a word range, 304 rejections after writes, 472 enclosing calls unwound |
| Successful reads within the trials | 3,493 readbacks, 1,090 after nested work, 2,481 with at least one nonzero base |
| Separate signed comparisons at order five | 32 readbacks, 500 entries including 249 nonzero, 100 role sums |

The failure categories may overlap. One rejected request can unwind several enclosing calls. At order five with arcs from 0 to 1, 2 and 3 and from each of these to 4, the arity-zero and arity-two requests were $(20,0)$ and $(1,3)$. Two consecutive calls needed $(20,3)$ slots, or 309 free bits. Holding the first through the second needed $(21,3)$, or 324 bits. The signed comparison enumerates assignments directly from decoded jobs and independently from the host. It does not execute the modular solver or elaborate Lean.

### Tranche 68 checks

The [bounded checker](preprints/dyadic-rank/check_reservation.py), SHA-256 `c18c602d635dad9f413f466a5bca19ad9c958a22372b0dfe30fbf52cd272682c`, passed with assertions enabled. The command from the repository root was

```bash
(ulimit -v 65536 && ulimit -t 5 && timeout 6s python3 -B preprints/dyadic-rank/check_reservation.py)
```

The checker imports cases and index helpers from [check_scratch.py](preprints/dyadic-rank/check_scratch.py) and the ordered bucket specification from [check_destination.py](preprints/dyadic-rank/check_destination.py). It counts from heads with no chain reads, rejects either short bank before writes and replays only for nonempty streams. Each replay checks row tags, exactly $U$ node reads, both unused tails and the decoded order. For arity zero it supplies no input at orders zero through fifteen. Each positive arity uses every directed graph through order three, including loops, plus six larger or repeated-arc cases.

| Arity | Streams | Empty | Headers | Images | Accepted loans | One short | Exact bits | Growth retained bits |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 16 | 2 | 1,120 | 0 | 31 | 14 | 21,800 | 31,480 |
| 1 | 537 | 148 | 1,042 | 3,732 | 1,073 | 778 | 26,088 | 35,604 |
| 2 | 537 | 533 | 254 | 2,944 | 1,073 | 8 | 16,422 | 23,238 |
| 64 | 537 | 537 | 0 | 0 | 1,073 | 0 | 0 | 0 |

The 3,250 successful loans include 1,627 exact and 1,623 larger pairs of banks. All 800 one-slot-short cases returned before replay with both arrays unchanged. The next table sums charges above the scratch baseline once per stream. The last two columns count inputs on which each reservation variant was cheaper than growth. There were no ties.

| Arity | Borrowed $F-C$ | Fresh $F+P-C$ | Growth $R_*$ | Borrowed cheaper | Fresh cheaper |
|---:|---:|---:|---:|---:|---:|
| 0 | 45,954 | 77,723 | 200,892 | 14 | 13 |
| 1 | 728,866 | 808,176 | 507,314 | 1 | 0 |
| 2 | 424,963 | 484,976 | 423,895 | 1 | 0 |
| 64 | 19,937 | 23,700 | 0 | 0 | 0 |

For all arcs supplied twice on 15 vertices at arity one, 210 headers and 2,730 images used 15,120 bits against 21,480 retained by growth. Borrowed, fresh and growing costs were 375,437, 427,946 and 399,890 units respectively. A directed 15-cycle at the same arity took 360 bits either way and cost 4,907, 5,606 and 2,964 units. These are finite schedule comparisons. Twelve smaller loopless cases matched 168 signed entries, including 57 nonzero, and 42 role sums by direct enumeration. The checker does not elaborate Lean or execute the modular solver.

### Tranche 67 checks

The [bounded checker](preprints/dyadic-rank/check_destination.py), SHA-256 `68a6648c1d3efcbdc1276c7c59d09cc27d502fc6d2a65752fa7dcbb9fc16bdfc`, passed with assertions enabled. From the repository root the command was

```bash
(ulimit -v 65536 && ulimit -t 5 && timeout 6s python3 -B preprints/dyadic-rank/check_destination.py)
```

The checker imports the cases, directory and sizing routines from [check_scratch.py](preprints/dyadic-rank/check_scratch.py). It streams linked chains into independently growing blocks, checks the widths, counts and fees on every append, and records simultaneous payload at each move. It decodes the directory up to the live cursor, reads each interval backwards and compares with fresh ordered buckets. The following sums cover 1,627 cases. Peak and upper bound are sums of the observed peak and $X$ for each input, respectively.

| Arity | Cases | Headers | Images | Live bits | Retained bits | Peak bits | Upper bound in bits | Growth fee | Fee bound |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 16 | 1,120 | 0 | 21,800 | 31,480 | 47,100 | 47,100 | 200,892 | 282,640 |
| 1 | 537 | 1,042 | 3,732 | 26,088 | 35,604 | 47,482 | 47,485 | 507,314 | 752,753 |
| 2 | 537 | 254 | 2,944 | 16,422 | 23,238 | 31,891 | 31,897 | 423,895 | 569,484 |
| 64 | 537 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

Zero arity supplied no rows for orders zero through fifteen. Each positive arity used all 531 directed graphs through order three, loops allowed, and the six additional cases of tranche 66. At arity one a directed 15-cycle ended with exactly 15 slots in each block. On 15 vertices with every arc twice, loops included, the blocks grew to 255 and 4,095 slots in eight and twelve requests. Together they copied 4,330 slots and initialized 8,680. They retained 21,480 bits and peaked at 29,668 bits.

Twelve additional loopless cases compared signed assignments from the decoded ranges with direct injection enumeration. All 168 entries, including 57 nonzero entries, and 42 role sums matched. This exercises ordering, ranges and signed semantics. It does not execute Lean, compile templates or run the modular solver.

### Tranche 66 checks

The [standalone checker](preprints/dyadic-rank/check_scratch.py), SHA-256 `257959317cc64acca6c5fd21f5283483c44d20c91c5f7ea830402238b588953d`, passed with assertions enabled under a 64 MiB virtual memory limit, a five-second CPU limit and a six-second timeout. The command from the repository root was

```bash
(ulimit -v 65536 && ulimit -t 5 && timeout 6s python3 -B preprints/dyadic-rank/check_scratch.py)
```

For each positive arity the 537 inputs comprised all 531 directed graphs on zero through three vertices including loops, plus six examples with repeats, different peak rows, no walks, dense rows or a directed cycle. The checker marked scratch writes with their source and checked the tag on every read. The first-hop pass checked the carry, low bits and accumulator range. A separate dictionary of fresh buckets supplied the expected order and counts. All 1,611 comparisons matched.

| Arity | Jobs | Retained images | Scratch bits summed over inputs | Fee summed over inputs |
|---:|---:|---:|---:|---:|
| 1 | 1,042 | 3,732 | 27,081 | 212,215 |
| 2 | 254 | 2,944 | 27,081 | 212,215 |
| 64 | 0 | 0 | 27,081 | 212,215 |

Each row of the table covers 2,633 distinct arcs, 7,536 walks, 4,764 node writes and 1,747 first touches. The reservations totaled 2,153 nodes and 1,346 endpoint slots. Including the heads, the scratch bound totaled 30,282 bits and was strict on 325 inputs. The extra fee bound totaled 219,131 units. The directed 15-cycle needed one node slot and one endpoint slot. Including heads, this took 196 bits against a bound of 420. The extra fee was 2,214 against 2,634. These comparisons are with upper bounds for the same schedule.

Five zero-arity calls on zero through four vertices passed no iterable to the loader. Twelve further loopless cases on three hosts at arities zero through three matched direct enumeration for all 168 signed pins, 57 nonzero, and 42 role sums. The checker does not execute Lean, compile templates or run the modular solver.

### Tranche 65 checks

The new [standalone checker](preprints/dyadic-rank/check_growth.py), SHA-256 `ddb6d37eaa49cf1bd47477e86a5afc2bc48020be65c55aded6b2ac19432bfca8`, passed with assertions enabled under a 64 MiB virtual memory limit, a five-second CPU limit and a six-second timeout. The command from the repository root was

```bash
(ulimit -v 65536 && ulimit -t 5 && timeout 6s python3 -B preprints/dyadic-rank/check_growth.py)
```

The 536 positive-arity inputs comprised all 531 directed graphs on zero through three vertices including loops, two repeated-row examples and three doubled complete directed graphs. The checker compared the untrimmed intervals with independent first-occurrence lists and matched every ordered two-hop walk. It checked the live length and capacity, count identities, field widths and fee bound after each symbol. A separate zero-arity call passed no iterable to the loader.

| Observation | Result |
|---|---:|
| Raw entries | 3,184 |
| Distinct arcs | 2,626 |
| Ordered walks | 7,630 |
| Requests | 1,456 |
| Copies | 2,052 |
| Initialized slots | 5,560 |
| Growth fee | 116,028 |
| Staged buffer fee at longest-row width | 68,329 |
| Growth below / equal / above buffer fee | 4 / 1 / 531 |

The comparison charges growth only to the new schedule. It gives no general speedup. On 15 vertices the final capacity was 255 in an eight-bit word for 225 live keys. Eight requests yielded 247 copies, 502 initialized slots and a peak of 382 slots. The growth fee was 17,348 against 14,040 for the removed buffer work.

Twelve further loopless examples combined three hosts and arities zero through three. Padded interval reads supplied the allowed middle vertices. Assigning distinct images to these roles matched direct injection enumeration on the raw rows for all 168 signed entries, including 57 nonzero values, and all 42 row sums. These checks exercise the data and charge formulas. They do not execute the Lean source or the prime solver.

### Tranche 64 checks

Both bounded commands passed with assertions enabled on Python 3.14.4. All 23 checker sources parsed. The broader suites were left untouched on xanthe. From the repository root the bounded commands are

```bash
(
  cd preprints/dyadic-rank &&
  ulimit -v 98304 && ulimit -t 12 &&
  timeout 15s python3 -B check_neighbors.py --small &&
  timeout 15s python3 -B check_forward.py
)
```

The [staged checker](preprints/dyadic-rank/check_neighbors.py), SHA-256 `a8ad21d569923df24527daf2a20ae1983e0f185d725f818f3744e1723e9dfd08`, issued 20 headers on five vertices at zero arity with no row interface. The repeated input `[[1,2,1],[2],[]]` gave data `[1,2,2]` and intervals $[0,2),[2,3),[3,3)$. At $p=1$ the sole header was 129 with image 1. Discovery cost 611 at width three and 592 at width two. The index used 30 bits with a 68-bit reservation against a bound of 74 at width three. Arity two rejected the pair. Nine dense threshold checks up to $p=64$ rejected every job without a linked-node read or a large template.

The [forward checker](preprints/dyadic-rank/check_forward.py), SHA-256 `6b14ac84b05a70f0356669181218f1d92f68234c251cb39157b9cb1242bae024`, fed one-shot iterators into the positive-arity loader. It compared the staged job sets, the exact order on reversed input, both price differences, capacities and space inequalities. It enumerated all 531 directed hosts on zero through three vertices including loops, at $p=0,1,2$. The separate signed cases used literal assignments and dense readback.

| Observation | Tiny directed cases | Signed examples |
|---|---:|---:|
| Cases | 1,593 | 7 |
| Compiled / skipped | 912 / 681 | 5 / 2 |
| Changed order | 80 | 3 |
| Raw symbols / distinct arcs read | 4,674 / 4,674 | 49 / 45 |
| Walks / nodes / touched keys | 7,762 / 3,088 / 2,896 | 122 / 122 / 45 |
| Headers / images / slope additions | 3,872 / 768 / 384 | 21 / 29 / 7 |
| Staged / forward discovery | 1,084,184 / 986,062 | 21,434 / 20,107 |
| Original / narrow packing | 177,913 / 150,073 | 2,061 / 1,737 |
| First decrement and resizing | 14,168 | 129 |

The discovery comparison uses $r=\lceil\log_2(m'+1)\rceil$. For the seven signed inputs discovery plus packing fell from 23,495 to 21,973 including the new guard and resizing. This subtotal excludes template work and the field solver. The five live cases ran 51 prime sweeps. All 405 entries, 86 role sums and 405 dense output words agreed. Tests included a zero total with middle pins $1,-1$, twelve jobs with 24 images and two slope additions on the complete loopless four-vertex host, and a skipped arity-64 solve on five vertices. An empty table pays one final packing test without evaluating a large template.

### Tranche 62 checks

The following full-suite loop describes the tranche 62 revision only.

All 21 Python checkers passed with assertions enabled on Python 3.14.4. The [linked checker](preprints/dyadic-rank/check_linked.py), SHA-256 `fe36c7405f55a54f3470a38715dc01e227df586f9b79e00b123e2874209628e8`, was rerun after adding the terminal decrement and an independent partition count. The results below include that final test. Lean remains UNVERIFIED. To reproduce from the repository root, run

```bash
for f in preprints/dyadic-rank/check_*.py; do
  python3 -B "$f" || exit 1
done
```

The checker passes chains to the [packed writer](preprints/dyadic-rank/check_packed.py) as iterators. It compares the decoded intervals, both packed arrays, capacity, packing fee and emitted instruction order against the original list producer. A separate count over distinct neighbors checks the split between copied and skipped nodes. The 5,264 cases on up to three vertices include loops, repeated raw entries, empty rows and thresholds above the host size. They produced 30,964 walks, 12,336 nodes, 11,568 touched keys, 1,536 link reads and 10,800 skipped nodes. Further cases exercise address zero, widths near powers of two, a host that cannot be indexed at zero arity, and thresholds wider than the count. One four-vertex input occupied at most 90 bits across the three scratch arrays while reserving the two array maxima separately needed 93 bits.

| Quantity | 14 prior inputs | 11 further inputs | Total |
|---|---:|---:|---:|
| Distinct arcs surveyed | 95 | 191 | 286 |
| Walks and pushed nodes | 289 | 749 | 1,038 |
| Touched endpoints | 115 | 283 | 398 |
| Retained chains at positive arity | 80 | 134 | 214 |
| Node reads | 197 | 406 | 603 |
| Skipped nodes | 92 | 343 | 435 |
| Scratch peaks in bits | 984 | 1,914 | 2,898 |
| Scratch bound in bits | 1,204 | 3,030 | 4,234 |
| Earlier discovery | 10,846 | 28,445 | 39,291 |
| Linked discovery | 32,582 | 80,778 | 113,360 |
| Linked discovery bound | 44,738 | 116,505 | 161,243 |
| Packing | 11,795 | 23,814 | 35,609 |
| Prime sweeps | 143 | 239 | 382 |
| Signed entries | 164 | 256 | 420 |
| Row sums | 48 | 46 | 94 |

The scratch columns sum per-solve peaks and bounds. Five solves had zero arity and bypassed discovery storage. All 420 signed entries and 94 sums matched direct enumeration. The one-time discovery charge increased by 74,069 units. This comparison uses the earlier logical trie price and the new price including word ports and control. Neither is elapsed time.

Across all 4,096 loopless directed four-vertex hosts at arity two, two signed weight tables and three primes gave 24,576 sweeps and 393,216 matching modular entries. The checker read 6,144 nodes and skipped 30,720. The sums of joint peaks, separate reservations and scratch bounds were 298,299, 298,695 and 407,316 bits respectively.

### Tranche 61 checks

All 20 Python checkers passed with assertions enabled on Python 3.14.4. Lean remains UNVERIFIED. The [packed checker](preprints/dyadic-rank/check_packed.py), SHA-256 `f4e2a21304d24bce3d927120b1a811a399ec6c7cbec3f99ec9e196d8effd6ce4`, compares every emitted operation to the ordered tree compiler. It reuses the [dirty-store execution and signed comparison](preprints/dyadic-rank/check_overlay.py) and checks both price formulas at each solve. To repeat the family checks with assertions enabled, run from the repository root.

```bash
for f in preprints/dyadic-rank/check_*.py; do
  python3 -B "$f" || exit 1
done
```

The 35 synthetic plans exercised zero-width cursors, powers of two, $n^2$ headers, $n^3$ images, repeated ends, repeated images and restarts on nonzero lower bounds. The 8,226 headers and 169,141 images gave 2,255,682 matching instructions. These cases test representation and order independently of eligibility.

| Quantity | 14 prior inputs | 11 further inputs | Total |
|---|---:|---:|---:|
| Headers | 84 | 146 | 230 |
| Stored images and sizing additions | 197 | 406 | 603 |
| Earlier sizing ticks including stops | 11,247 | 77,367 | 88,614 |
| Payload bits | 1,813 | 3,348 | 5,161 |
| Payload bound | 2,617 | 6,342 | 8,959 |
| Frame capacity including stops | 737 | 4,951 | 5,688 |
| Template writes | 575 | 2,202 | 2,777 |
| Earlier reversal, survey reads and sizing | 144,363 | 1,201,916 | 1,346,279 |
| Packing including sizing | 11,795 | 23,814 | 35,609 |
| Packing bound | 17,071 | 44,809 | 61,880 |
| Prime sweeps | 143 | 239 | 382 |
| Reverse scans | 7,996 | 61,201 | 69,197 |
| Image reads | 22,166 | 237,004 | 259,170 |
| Instructions emitted | 173,260 | 1,904,755 | 2,078,015 |
| Earlier emission charge | 524,692 | 5,532,037 | 6,056,729 |
| Packed emission charge | 1,035,348 | 10,508,686 | 11,544,034 |
| Packed emission bound | 1,423,858 | 24,083,169 | 25,507,027 |
| Earlier source total | 669,630 | 6,736,155 | 7,405,785 |
| Packed source total | 1,047,718 | 10,534,702 | 11,582,420 |
| Signed entries | 164 | 256 | 420 |
| Row sums | 48 | 46 | 94 |

At positive arity the checker substitutes $W$ for images and $\lfloor W/p\rfloor$ for headers. Five zero-arity solves use exact counts. Template writes, packing and emission totaled 11,582,420 units against 25,571,684. The earlier source total includes 1,086,921 units for the size survey in addition to the 6,318,864 reported separately in tranche 60. Both totals exclude discovery, frame initialization, computation on the loaded store and reconstruction. Setup was cheaper on 22 inputs. The absolute addresses and directory ports raised the combined charge on 24 and tied on one. These are sums of schedule units across inputs, with no claim of elapsed time or a physical memory ratio.

All signed entries and row sums matched literal enumeration. On all 4,096 loopless directed four-vertex hosts, two weight tables and primes two, three and five gave 24,576 sweeps and 393,216 matching modular entries. The repeated scans reached 110,592 image reads on this separate test.

### Tranche 60 checks

All 19 Python checkers passed with assertions enabled under Python 3.14.4. To repeat from the repository root, run the following loop. These results are independent of Lean verification.

```bash
for f in preprints/dyadic-rank/check_*.py; do
  python3 -B "$f" || exit 1
done
```

The [template checker](preprints/dyadic-rank/check_template.py), SHA-256 `2ba3a531ed583ca1b8c6ed0f1b8c3f50a9655c2d2ac57b0a03c301e40a5b34cb`, streams instructions through the [shared store](preprints/dyadic-rank/check_overlay.py), SHA-256 `a326574277f6711523dcc45ac23b3bdb230fc13759412913901b1f77713615bd`. Only the reference comparison expands the formulas. On 28 synthetic jobs with arities zero through six and lengths 0, 1, 2 and 4, all 132,229 instructions matched in order, including literals and operands. A separate arity-two job with 4,096 images streamed 49,179 instructions without expanding the reference tree.

The cursor grid crossed powers of two in the host size and array length. All 553 scans passed, including 24 empty arrays and 253 arrays longer than the host. The grid made 35,121 successful reads at a total surcharge of 1,159,360 units. A separate repeated bucket of length 16 on four vertices used a five-bit cursor, three final tests and 1,026 units. This tests the reader beyond the distinct-image guarantee of discovery.

| Quantity | 14 prior inputs | 11 further inputs | Total |
|---|---:|---:|---:|
| Template records | 575 | 2,202 | 2,777 |
| Job and image records | 281 | 552 | 833 |
| Reversal transfers | 562 | 1,104 | 1,666 |
| Instructions counted once | 11,163 | 77,221 | 88,384 |
| Measured capacity with stops | 737 | 4,951 | 5,688 |
| Survey logical reads | 13,186 | 89,434 | 102,620 |
| Survey end tests | 514 | 2,485 | 2,999 |
| Survey cursor surcharge | 20,566 | 134,506 | 155,072 |
| Survey pass bound | 167,225 | 1,158,125 | 1,325,350 |
| Prime sweeps | 143 | 239 | 382 |
| Instructions emitted | 173,260 | 1,904,755 | 2,078,015 |
| Emission logical reads | 204,680 | 2,206,181 | 2,410,861 |
| Emission end tests | 7,996 | 61,201 | 69,197 |
| Emission cursor surcharge | 320,012 | 3,325,856 | 3,645,868 |
| Emission pass bound | 2,597,878 | 28,571,186 | 31,169,064 |
| Signed entries | 164 | 256 | 420 |
| Row sums | 48 | 46 | 94 |

The 3,610 retained template and job records compare with 66,280 forest records across the same 25 solves. These totals count logical records of different kinds. They exclude temporary storage and give no byte or peak memory ratio. The survey and emission charges were 257,692 and 6,056,729 units respectively. Including template writes and reversal gives 6,318,864 units against a bound of 32,498,857. Each solve also checks that the emission reads, cursor charges and final tests equal the corresponding survey counts times its own number of prime sweeps.

All signed entries and sums matched literal enumeration. On all 4,096 loopless directed four-vertex hosts at arity two, two weight tables and primes two, three and five yielded 393,216 matching modular entries. The earlier discovery and overlay checkers also passed after the shared change.

### Tranche 59 checks

All 18 finite checkers passed on Python 3.14.4 with assertions enabled. Run `for f in preprints/dyadic-rank/check_*.py; do python3 -B "$f" || exit 1; done` from the repository root. The [discovery checker](preprints/dyadic-rank/check_discovery.py) has SHA-256 `77b990546f447e3013f27d987874ef4eee3db142e4c65f0f9c4746aff744e5eb`. The [measured sweep checker](preprints/dyadic-rank/check_overlay.py) has SHA-256 `dd963ee0ceae66e5c1091bc37698469397c4fb42cc8dfa5b7ed2db45608ba0bc`. Lean remains UNVERIFIED.

The checker visits little-endian trie paths, builds unsorted buckets and checks the pairs and images against a separate ordered-pair scan. Only the discovered lists supply the trees to the new solver. In the zero-arity test even an input exposing its length alone suffices. On every directed host of orders zero through three, including loops, the test uses both ordinary and repeated rows for each $p$ from zero through $n+1$. All 5,264 cases agreed. This test concerns discovery. The signed solver uses loopless hosts.

| Quantity | 14 prior inputs | 11 further inputs |
|---|---:|---:|
| Zero-arity branches | 3 | 2 |
| Raw entries read | 98 | 270 |
| Distinct arcs read | 95 | 191 |
| Walk events | 289 | 749 |
| Touched endpoints including returns | 115 | 283 |
| Pairs emitted across all arities | 84 | 146 |
| Middle images stored | 197 | 406 |
| Panel units | 1,669 | 3,982 |
| Discovery units including panel | 10,846 | 28,445 |
| Discovery bound | 13,639 | 37,358 |
| Tree nodes and list cells | 8,740 | 57,540 |
| Instructions counted once per input | 11,163 | 77,221 |
| Measured capacity including stops | 737 | 4,951 |
| Prime sweeps | 143 | 239 |
| Signed entries | 164 | 256 |
| Row sums | 48 | 46 |

The solver agreed with literal enumeration on all 420 entries and 94 row sums over 382 prime sweeps. On all 4,096 loopless directed four-vertex hosts at $p=2$, two signed tables at primes two, three and five gave 393,216 matching modular entries. The 36,864 walks touched 30,976 keys and left 3,072 pairs with 6,144 images. The discovery schedule used 1,928,704 units against a bound of 2,011,136. These are sums over separate runs.

### Tranche 58 checks

All 17 finite checkers passed using Python 3.14.4 with assertions enabled. Run `for f in preprints/dyadic-rank/check_*.py; do python3 -B "$f" || exit 1; done` from the repository root. The new [checker](preprints/dyadic-rank/check_overlay.py) has SHA-256 `fd576c620a1d49c774c96e3e43b9672d9b289952673444b6ae752ee1d5eefb28`. Lean remains UNVERIFIED.

The checker builds expression trees independently, sizes them with ripple counters and compares their instruction streams with the earlier split tape. The two sweeps read only the packed array after emission. Test-only markers distinguish instructions and frames of the current pair from stale contents. A fixed array with arbitrary initial words provides a second run at each prime, with the same cursor width. Both runs agree with direct enumeration.

| Quantity | 14 prior inputs | 11 further inputs |
|---|---:|---:|
| Empty pair lists | 3 | 0 |
| Retained pairs | 84 | 146 |
| Instructions counted once per host | 11,163 | 77,221 |
| Fixed capacities summed | 2,946 | 19,800 |
| Measured cells initialized, including stops | 737 | 4,951 |
| Survey units | 110,049 | 976,872 |
| Initialization units | 49,958 | 399,996 |
| Prime sweeps | 143 | 239 |
| Pairs processed across primes | 1,258 | 3,221 |
| Instructions written, fetched and popped, each | 173,260 | 1,904,755 |
| Literal writes | 67,818 | 709,321 |
| Negative unit preparation | 1,644 | 3,018 |
| Additional instruction delivery units including stops | 19,494,490 | 236,803,989 |
| Sweep body charge | 166,581,157 | 2,148,265,848 |
| Sweep body allowance | 306,735,669 | 3,768,181,620 |
| Signed entries | 164 | 256 |
| Row sums | 48 | 46 |

The body includes instruction delivery and excludes one-time setup, negative unit preparation, file initialization, final scaling, CRT and copy. Capacities are summed over separate hosts. The fixed-capacity comparison is outside the reported charges.

* Ripple arithmetic at primes 2, 3, 7 and 17 checked 56 measured sweeps, 336 segments, 44,652 instructions and 656 scalings. In the longest segment the stop occupies the final cell.
* All 4,096 loopless directed four-vertex hosts used two signed tables and primes 2, 3 and 5. A fixed dirty array persisted through the six sweeps on each host. All 393,216 modular entries agreed. There were 2,354 hosts with no pair. The separately measured capacities totaled 90,584 records compared with 819,200 fixed slots.

### Tranche 57 checks

All sixteen Python checkers passed on Python 3.14.4 with assertions enabled. Run `for f in preprints/dyadic-rank/check_*.py; do python3 -B "$f" || exit 1; done` from the repository root. The [segmented checker](preprints/dyadic-rank/check_segments.py) also passed a separate final run at `6fd4d3885` after adding the alias comparisons. These are finite checks. Lean remains UNVERIFIED.

The checker cuts the earlier compiler’s program at the outer additions, drops the initial zero and shifts the scratch addresses down one slot. It packs the frame fields, keeps both register files between segments, marks each write by segment to catch stale reads and reuses the frame store at later primes. All scratch adjoints returned to zero after every segment. Direct enumeration agreed with all 420 signed entries and 94 row sums.

| Quantity | 14 prior inputs | 11 further inputs |
|---|---:|---:|
| Retained pairs | 84 | 146 |
| Full tape instructions per host, summed | 11,261 | 77,378 |
| Segmented instructions per host, summed | 11,163 | 77,221 |
| Sum of observed segment peaks in frames | 726 | 4,940 |
| Sum of reserved frame capacities | 2,946 | 19,800 |
| Prime sweeps | 143 | 239 |
| Pair segments across primes | 1,258 | 3,221 |
| Frame pushes, equal to pops | 173,260 | 1,904,755 |
| Sweep arithmetic columns | 99,788,128 | 1,348,983,168 |
| Arithmetic columns saved by omitting outer additions | 82,572 | 225,300 |
| Register, frame and control units during the sweeps | 47,298,539 | 562,478,691 |
| Bound for sweep arithmetic and access together | 287,241,179 | 3,531,377,631 |
| File initialization transfer units | 102,928 | 316,132 |
| Final scaling read units | 68,834 | 232,456 |
| Final scalings | 2,156 | 6,616 |
| Signed entries | 164 | 256 |
| Row sums | 48 | 46 |

The arithmetic savings compare only the omitted outer additions with Section 127. The access units include the segment boundaries. The setup writes, scaling reads, signed conversion, scaling arithmetic, CRT and dense copy are separate. The sum of the host peaks is a comparison across runs, with no simultaneous allocation across hosts.

* A ripple-word run at primes 2, 3, 7 and 17 checked 56 sweeps and 656 scalings. At primes 2 and 3 a separate test used all three-register files, all adjoint files, every ordered triple of addresses and both binary operations. All 42,822 packed reverse updates agreed with the transposed Jacobian, including equal sources and a destination aliasing both.
* All 4,096 loopless directed four-vertex hosts were checked with two signed tables over the integers and modulo two and three. The 393,216 entries all agreed. There were 2,354 hosts with no retained pair. Across this family the fixed reservations summed to 819,200 frames, the original tapes to 163,840 and the observed segment peaks to 88,842. Reserving for the worst single pair can cost more space than an entire short tape.

### Tranche 56 checks

All fifteen Python checkers passed on Python 3.14.4 with assertions enabled. From the repository root run `for f in preprints/dyadic-rank/check_*.py; do python3 -B "$f" || exit 1; done`. These checks do not establish Lean elaboration or kernel acceptance.

[check_pair.py](preprints/dyadic-rank/check_pair.py) compiled each host before reading weights. The reverse pass dropped the forward register file and used local frames. Literal injections agreed with every signed entry and every row sum. The totals below add schedule counts across cases. The two column rows separate the shared forward and reverse arithmetic from the private signed conversions and scalings.

| Quantity | 14 prior inputs | 11 further inputs |
|---|---:|---:|
| Retained pairs | 84 | 146 |
| Retained volume | 281 | 562 |
| Tape instructions, counted once per host | 11,261 | 77,378 |
| Prime sweeps | 143 | 239 |
| Frames across prime sweeps | 174,661 | 1,908,215 |
| Saved residues | 143,180 | 1,728,132 |
| Shared columns | 99,870,700 | 1,349,208,468 |
| Private columns | 1,087,108 | 4,269,456 |
| Output scalings across primes | 2,156 | 6,616 |
| Signed entries | 164 | 256 |
| Row sums | 48 | 46 |

The fourteen examples include two cancellations with nonzero profiles. The eleven further examples cover $p=0$ through $4$, asymmetric hosts, repeated arcs and a complete six-vertex host. The checker compared the shifted residues at every cut, the final signed copy and 382 shared sweeps. Each of the 24 nonempty hosts used two as a prime. The dense tape and the earlier guarded solver use different key sets and prime lists. Sweep counts alone do not compare their total charges.

A separate run through the ripple-word adders and multipliers at primes 2, 3, 7 and 17 checked 56 sweeps and 656 scalings, including the boundary $q=2^b=2$. Across all 4,096 loopless directed four-vertex hosts the checker reused each program on two signed weight tables over the integers and modulo two and three. All 393,216 entry comparisons agreed. Of the hosts, 1,742 retained at least one pair.

### Tranche 55 checks

All fourteen Python checkers passed with assertions enabled on Python 3.14.4. Run `for f in preprints/dyadic-rank/check_*.py; do python3 -B "$f" || exit 1; done` from the repository root. These comparisons do not establish Lean elaboration or kernel acceptance.

* [check_ram.py](preprints/dyadic-rank/check_ram.py) exercised 4,968 dispatches, including 828 zero-area jobs. It checked exact capacity and extra padding, the two input slots, scratch boundaries, output, preserved prefix and unchanged suffix for batches of sizes 1–6 and 48.
* [check_compact.py](preprints/dyadic-rank/check_compact.py) checked 2,401 signed four-factor tests and compared the one-pivot decision with all minors on 15,625 ordered pairs of length-three rows. It tested zero through seven consumers with $q=2^b=2$. On every one of the 4,096 loopless directed four-vertex hosts, the same fixed signed input with two negatively proportional middle rows recovered all entries from its selected pins. The reused row was nonzero on 1,032 hosts. Ten hosts had cancelling totals with nonzero entries.
* The nine Section 120 inputs plus five further cases exercised the whole finite schedule. All 164 entries and all 48 row sums matched literal assignments. Six inputs skipped the host, eliminating 28 active pins. Three accepted inputs saved a further 17 pins, all with nonzero restored values. Eight streams compared 1,377 partial values at 111 cuts and 1,288 digits with scalar CRT, including 30 queries at two. The dense copies wrote 2,156 payload bits for 8,652 units. Input probes cost 3,718, the guard 226, row tests 6,240 columns and key passes 1,268 units.

| Quantity on the fourteen inputs | Section 119 schedule | Reduced schedule |
|---|---:|---:|
| Pins | 134 | 89 |
| Host openings | 137 | 103 |
| Field queries | 1,822 | 1,288 |
| CRT reciprocals | 1,822 | 103 |

Holding the **89 selected pins** fixed, the earlier schedule costs 77,612,377 CRT columns including decoding. Sharing the digit preparation costs 29,163,177 columns and 311,422 extra binary copies, saving 48,137,778 in the combined schedule. Bank and register transport uses another 915,632 units in either schedule at those pins. These numbers exclude the costs listed in the [handoff](#tranche-55--shared-digits-and-representative-pins). They are neither elapsed times nor an end-to-end complexity bound.

### Tranche 54 checks

All thirteen Python checkers passed with assertions enabled on Python 3.14.4. From the repository root run `for f in preprints/dyadic-rank/check_*.py; do python3 -B "$f" || exit 1; done`. These are finite comparisons. Lean verification remains pending.

[check_joint.py](preprints/dyadic-rank/check_joint.py) at `326064e3f` and `ffc7a4137` compares signed integer injections with a joint run over the screened primes. To reproduce just these cases run `python3 -B preprints/dyadic-rank/check_joint.py`. The six inputs of Section 116 are joined by a nonempty host with all weights zero, a single active weight and repeated neighbors. The empty host and all-zero case skip the entire stream. The seven remaining runs start from banks filled with ones.

* All 79 entries agreed with direct enumeration. There were 21 negative, 16 positive and 42 zero answers. All 27 row sums matched. The probes selected 56 coordinates and skipped 23, at a total charge of 1,800 including the nine empty tests at address width 16.
* The checker compared 799 partial values at 75 cuts, including both ends of each stream. All 743 residue queries agreed with the literal sums reduced modulo the prime, including 34 queries at two.
* The largest between-call register reservation was 6,836 bits. The dense copies wrote all 79 words, totaling 967 payload bits, at a charge of 3,925 including nine final tests.

| Quantity at the same widths and support | Separate | Joint | Saved |
|---|---:|---:|---:|
| Host openings | 743 | 68 | 675 |
| Modulus products | 743 | 68 | 675 |
| Field queries | 743 | 743 | 0 |
| Bank and register transport units | 2,683,786 | 513,933 | 2,169,853 |
| CRT columns including decoding | 48,734,793 | 44,564,933 | 4,169,860 |

The separate counts apply the scalar formulas to the same active coordinates. The table does not measure wall time or total bit operations.

### Tranche 53 checks

All twelve Python checkers passed with assertions enabled on Python 3.14.4. From the repository root run `for f in preprints/dyadic-rank/check_*.py; do python3 -B "$f" || exit 1; done`. These finite comparisons provide no Lean build or axiom evidence.

[check_shift.py](preprints/dyadic-rank/check_shift.py) checked both directions on 31,713 pairs of wiring outputs for widths 0–9 and cell widths 0–4. It also checked 43,739 starts over all initial banks of at most nine bits for the selected prime lists of length 0–3 with repetition. Recovery used the high carry 34 times at $q=2^b$.

[check_controller.py](preprints/dyadic-rank/check_controller.py) and [check_inverse.py](preprints/dyadic-rank/check_inverse.py) replayed all cuts with order-sensitive workspace updates and recorded graph residues. Each restart checks the remaining order, bank, both CRT registers, workspace, signed answer and remaining charge. Storage counts one reservation per original run. Transport counts exclude replays.

| Measurement | Synthetic | Signed graph runs |
|---|---:|---:|
| Runs | 262 | 27 |
| Empty banks | 1 | 3 |
| Original calls | 787 | 367 |
| Restarts | 1,049 | 394 |
| Calls during replay | 1,822 | 3,200 |
| Full-port controller bits | 6,680 | 10,876 |
| Fixed-shift controller bits | 8,514 | 15,294 |
| Fixed-shift bit selectors | 20,932 | 155,210 |
| Fixed-shift binary copies | 86,122 | 621,779 |
| Full-port transport units | 965,104 | 10,883,947 |
| Fixed-shift transport units | 220,638 | 1,472,858 |

The controller checks also covered 10,568 splits and joins. [check_opening.py](preprints/dyadic-rank/check_opening.py) checked the solver-width inequalities on 14,875 cases and the opening on 35,700 cases.

[check_profiles.py](preprints/dyadic-rank/check_profiles.py) compared the signed modular sieve and CRT recovery with literal integer injections in six cases including an empty host, zero middle roles, directed and complete hosts and cancellation with nonzero marginals. Of 125 admissible assignments, 56 had zero contribution. All 57 entries agreed (18 negative, 16 positive, 23 zero), as did 786 residues including 32 at two and 17 row sums on nonempty hosts. The probes allowed seven skipped solves. Of the 50 active coordinates, 16 had zero answer. For comparison the checker computes even the skipped pins and shares a host opening across pins at each prime. The bound in Section 116 pays for a fresh solve per active pin.

### Tranche 52 checks

All ten independent Python checkers passed with assertions enabled on Python 3.14.4. From the repository root run `for f in preprints/dyadic-rank/check_*.py; do python3 -B "$f" || exit 1; done`. After `c54b70b8a` and the extra counters and bound checks in `09a2a3810`, [check_controller.py](preprints/dyadic-rank/check_controller.py), [check_inverse.py](preprints/dyadic-rank/check_inverse.py) and [check_opening.py](preprints/dyadic-rank/check_opening.py) passed on the final checker sources.

| Measurement | Synthetic | Signed graph runs |
|---|---:|---:|
| Runs | 262 | 27 |
| Empty stacks | 1 | 3 |
| Original calls | 787 | 367 |
| Restarts | 1,049 | 394 |
| Calls during replay | 1,822 | 3,200 |
| Full word and width register bits | 6,680 | 10,876 |
| Low-block schedule payload traffic in bits | 63,830 | 382,459 |
| Full-port payload traffic in bits | 104,214 | 722,777 |
| Bit selectors | 698,260 | 9,080,608 |
| Adder columns for routing and control | 112,157 | 726,750 |
| Complemented data bits | 45,012 | 348,056 |
| Tag and exit tests | 2,098 | 788 |
| Delivered prime bits | 3,363 | 4,968 |
| Full-port transport units | 965,104 | 10,883,947 |

Storage sums one reservation per run. Charges cover original passes. Each restart also checked the remaining charges, the entire payload, the order-sensitive workspace, the prime sequence and the signed result. Graph replays used the recorded residues. Independent split and join checks covered all 10,568 combinations of port contents and representable distances for $1\le K\le5$. The solver-width and transport inequalities were checked at 14,875 choices of host size, weight bound and role count. These finite checks supply no Lean build or replay evidence.

### Tranche 51 checks

All ten Python checkers passed with assertions enabled. Run `for f in preprints/dyadic-rank/check_*.py; do python3 -B "$f" || exit 1; done` from the repository root. Commits `1aa461daa` and `011ff32d0` extend [check_controller.py](preprints/dyadic-rank/check_controller.py). That checker and its graph caller [check_inverse.py](preprints/dyadic-rank/check_inverse.py) passed again after the low block and transfer count changes.

| Measurement | Synthetic | Signed graph runs |
|---|---:|---:|
| Runs | 262 | 27 |
| Empty tables | 1 | 3 |
| Runs with $K>bk+1$ | 0 | 18 |
| Reads in the original pass | 787 | 367 |
| Cuts restarted, including exits | 1,049 | 394 |
| Further reads during replay | 1,822 | 3,200 |
| Separate array and controller bits | 9,582 | 15,740 |
| Shared payload and cursor bits | 6,219 | 10,772 |
| Bits saved | 3,363 | 4,968 |
| Payload bits transferred in the original passes | 63,830 | 382,459 |

The storage rows sum one reservation per run. They exclude the workspace. The checker masked the incoming word to the low block, updated both registers and checked the surviving high bits, all prefixes, the residue order and the final signed value. Each cut was replayed through the exit test with a 16-bit order-sensitive workspace. Graph replays used recorded residues from the signed runs. They did not rerun matrix openings at every restart. The graph saving of 4,968 bits agrees with the separate prime writer’s measured payload. These finite comparisons provide no Lean build or kernel evidence.

### Tranche 50 checks

All ten Python checkers passed with assertions enabled. To repeat from the repository root, run `for f in preprints/dyadic-rank/check_*.py; do python3 -B "$f" || exit 1; done`. Commits `c9703148b` and `8b8d847c6` add [check_controller.py](preprints/dyadic-rank/check_controller.py) and extend [check_inverse.py](preprints/dyadic-rank/check_inverse.py). Both changed scripts also passed after adding the remaining-fee comparison.

| Measurement | Synthetic cases | Signed graph runs |
|---|---:|---:|
| Runs | 262 | 27 |
| Negative / zero / positive results | 121 / 20 / 121 | 6 / 13 / 8 |
| Empty tables | 1 | 3 |
| Successful steps | 787 | 367 |
| Cuts checked, including exits | 1,049 | 394 |
| Prime transport charge | 21,464 | 23,284 |

The checker uses ripple additions, two wide products, powering for the reciprocal and one integer containing the three register fields. Each cut is checked against the exact suffix product, the shifted target reduced modulo that product, and a 16-bit workspace updated by $w\mapsto257w+q\pmod{65536}$. It compares the accumulated and remaining prime transport with the full charge. It replayed all 1,049 synthetic cuts with 1,822 further successful steps. Independent boundary checks cover 511 cursor values at widths 0–8 and 1,530 final additions at widths 1–8. The graph cases use residues recorded during actual openings and signed totals checked by assignment enumeration. The replay experiment uses synthetic workspaces only. These finite checks give no Lean or runtime verification.

### Tranche 49 checks

All nine [Python checkers](preprints/dyadic-rank/README.md) passed with assertions enabled under `python3 -B`. These finite checks provide no Lean or runtime verification.

Commit `693ef6ad4` extends [check_inverse.py](preprints/dyadic-rank/check_inverse.py) with an integer containing consecutive prime bit fields. It tests the writer cursor, carry, descending addresses, final exit, reverse order and exact charge. The signed runs test the partial product against each suffix, check both registers at $bj+1$ bits and compare signed recovery and normalized copies with enumeration.

| Measurement | Lengths 0–255 | Signed runs |
|---|---:|---:|
| Tables | 256 | 27 |
| Writes | 32,640 | 367 |
| Reads | 32,640 | 367 |
| Reverse tests | 32,896 | 394 |
| Payload bits summed across tables | 369,796 | 4,968 |
| Largest table in bits | 3,060 | 315 |
| Delivery, transfers and control | 2,243,553 | 23,284 |

The boundary cases include $q=2$ at $b=1$. Three signed runs made no requests. Six additional nonzero workspace starts covered 43 openings. The two-request singleton passed. The Section 99 example for $R=z=3$ returned shifted values $1,6,6$ at products $5,15,30$ and cost 76 units of prime transport.

[check_opening.py](preprints/dyadic-rank/check_opening.py) checked the $5K$ and $15K$ bounds and the two forms of the transport charge on 14,875 triples of host size, weight bound and role count. It also repeated the 35,700 opening checks.

### Tranche 48 checks

All nine [Python checkers](preprints/dyadic-rank/README.md) passed with assertions enabled and `python3 -B`. These are finite examples and logical charges. They give no Lean verification or runtime guarantee.

[check_inverse.py](preprints/dyadic-rank/check_inverse.py) compared 27 runs on the same inputs. The compact reader uses the tiled query after erasing the source. The current reader uses tagged views and a separate schoolbook contraction. It consumes the primes in reverse order, extends the CRT after each query and checks the signed totals against assignment enumeration and normalized counts against edge sets.

| Measurement | Compact | Reused |
|---|---:|---:|
| Screened openings | 367 | 367 |
| Size reads | 367 | 27 |
| Words initialized | 465,663 | 25,135 |
| Transfers for the answer copy | 10,016 | 0 |
| Maximum simultaneous projection and answer slots | 3,129 | 3,101 |
| Size reads, zero writes and copy or fill control including copy transfers | 14,635,836 | 1,596,724 |

* The comparison excludes the common reservation fee of 4,639. The new subtotal includes 829,914 units of cursor control. The checks examined all 5,008 raw answers and the unchanged suffix above each exact peak. There were nine calls at two, 21 empty prefixes and three runs with no requests.
* Six further runs started with nonzero contents and agreed over 43 openings. All 255 lengths at cursor widths zero through seven passed. A separate singleton with two primes used 110 units for the new fill versus 122 for the former reads, fills and copies.
* [check_opening.py](preprints/dyadic-rank/check_opening.py) tested 35,700 parameter combinations, both coefficient bounds by integer fifth powers for positive rank, and the strict upper-budget comparison at 3, 4 and 257 requests. Each compact opening also checked the corresponding current charge at two heap widths.

### Tranche 47 checks

All nine [standard-library checkers](preprints/dyadic-rank/README.md) passed with assertions enabled and `python3 -B` on xanthe. These are finite examples. They provide no Lean verification or runtime measurement.

* [check_shared.py](preprints/dyadic-rank/check_shared.py) checked 3,948 dimensions and 3,686 projections with the reduced bounds. [check_ram.py](preprints/dyadic-rank/check_ram.py) exercised 916 slices across 102 passes. The changed [check_direct.py](preprints/dyadic-rank/check_direct.py) preserves the earlier writer mode and supplies the joint sizing pass to the signed runs.
* [check_inverse.py](preprints/dyadic-rank/check_inverse.py) used 27 reservations with 210 comparisons, including six empty tapes. The additional one-time charges totaled 4,639 units. The 367 screened openings read the stored sizes 367 times. These included nine calls at two and 21 empty prefixes. An independent plan survey after each pass agreed with the observed peak and recorded moves.
* Those openings initialized 465,663 matrix words. The exact peaks plus the tape lengths required 98,084 words in total. The difference of 367,579 words is included in the new initialization price. The maximum combined size during copying was 3,129 logical words. The checks copied 5,008 raw answers and erased the source before readback.
* Both fees passed at two heap widths per opening. [check_opening.py](preprints/dyadic-rank/check_opening.py) checked the revised bound on 35,700 parameter combinations with integer fifth powers. The address check exercised 1,275 combinations including zero and neighbors of powers of two through $2^{64}$.

### Tranche 46 checks

All nine [standard-library checkers](preprints/dyadic-rank/README.md) passed on xanthe with assertions enabled and `python3 -B`. The two revised scripts exercise the compact opening. These are finite checks only.

* [check_inverse.py](preprints/dyadic-rank/check_inverse.py) exercised all 255 representable pairs of width and length at widths zero through seven. The copy used 10,795 increments, 11,050 tests and 156,686 units of cursor control.
* In 367 signed openings, including nine at two and 21 with an empty prefix, the checker covered 3,668 slices and copied 5,008 answers, including 33 at two. It checked exact coverage of the prefix and each raw value against the prime, packed the fields and overwrote the entire source before reading any columns. It compared the results with the integer row replacement numerators and checked the signed queries.
* The runs initialized 98,084 matrix words in total. The copies used 67,722 payload bits in total, 10,016 transfers, 5,375 tests and 79,645 units of cursor control. The largest combined matrix size was 818 logical words.
* The opening fee passed 734 comparisons at heap transfer widths 1 and 64. [check_opening.py](preprints/dyadic-rank/check_opening.py) also tested 35,700 parameter combinations using integer fifth powers for the exponent comparison.

The tranche 46 SHA-256 values are `8f0feabff7acf3ec6a4969138a76e8f2e634ac451dfbc785eba9c318e21601bc` for `check_inverse.py` and `c47d6174e5add8ce93fce2ae2f3627742dc82390534b018a918f394f1db7797d` for `check_opening.py`.

### Tranche 45 checks

All nine [standard-library checkers](preprints/dyadic-rank/README.md) passed on xanthe with assertions enabled and `python3 -B`. The seven unchanged scripts cover the archive, measured and tiled traversal, deferred and direct algorithms, shared buffers and RAM pass. The following finite comparisons test tranche 45. They do not verify the Lean sources.

| Check | Result |
|---|---|
| [Survey](preprints/dyadic-rank/check_inverse.py) | 8,738 small cases across two shapes and widths 0–3. All 1,646 accepted cases failed with one fewer slot. The other peaks exceeded capacity within the width in 3,308 cases and exceeded the word range in 3,784. A right-associated sequence of 4,096 frames fit two slots. |
| Inverse | 138 cases including 59 singular, 76 aliased and 24 at two. The direct walk and emitted program agreed on peak and price. The trace had 1,745,924 moves, 2,607,128 visits and a total control charge of 80,422,260. |
| Signed openings | 367 openings including nine at two, 3,668 slices and 98,084 initialized words. Replay matched the actual push and pop trace. There were 1,370,808 moves, 2,033,203 visits and a total control charge of 80,118,526. The retained answers survived scratch overwrite. |
| Product sharing | Per-opening counts agree with the directory. The 720 nonscalar inverse nodes and 3,442 grid tiles gave $18\cdot720+3442=16402$ crops. The 13,383 internal tensor nodes gave $16402+47\cdot13383=645403$ scalar products. The initial counter also included the later moment traversal. The final check takes differences within each opening to isolate projection work. |
| [Opening bound](preprints/dyadic-rank/check_opening.py) | 734 reconstructions of the fee at heap widths 1 and 64. A separate 35,700 parameter combinations include zero, ranks above host size and hosts around powers of two through $2^{64}$. For positive ranks the check raises the inequalities to the fifth power using integer arithmetic. |

The tranche 45 SHA-256 values are `7d5d56e2682da40b8c933dc2a9e55a21ad214f17ddac56599bc6a0c4631e3bbe` for `check_inverse.py` and `4ca1c10dab1ea774fcde1e23f98e258dc3a15b47485b0068fff433562a2f05cf` for `check_opening.py`.

### Earlier checks

At `28f8bb93f560` all eight [standard-library checkers](preprints/dyadic-rank/README.md) passed on xanthe with assertions enabled and `python3 -B`. The two updated checkers passed again with the final address-width rule. These finite comparisons provide no Lean verification.

| Tranche 44 check | Result |
|---|---|
| [Single-array pass](preprints/dyadic-rank/check_ram.py), seed 18243 | 102 passes, 916 slices, 770 retained words checked after scratch overwrite. The inverse used the same array. Both invalid memory operations were rejected. |
| [Inverses](preprints/dyadic-rank/check_inverse.py), seed 18244 | 138 cases, including 59 singular, 76 with input/output aliasing and 24 at two. All satisfied $AXA=A$ and the nonsingular results matched modular Gauss–Jordan. |
| Storage and sharing | 415 nonscalar inversions made exactly 7,470 crops. 17,838 tensor nodes and 845,856 scalar products satisfied $845856=7470+47\cdot17838$. Each run checked its own memory-access count against its transfer allowance. |
| Stack and width | The 1,745,924 inverse moves matched generated code in order and on replay. 1,275 width cases covered small hosts and the neighbors of powers of two through $2^{64}$. |
| Signed streams, seed 18245 | 367 screened openings including nine at two. 3,668 slices and 1,370,808 moves. Every left factor was read after poisoning scratch. Both path masks and injections ran eight times each. The three copy counts gave 280 edge sets with zero remainder. Six of the 27 signed totals were negative. |

The tranche 44 SHA-256 values are `b7050eab23c3591961a8d94e431af1ad43ffa592319eb0e8eee97689e38862cc` for `check_ram.py` and `9aa5125b1d4da6671d41b12624796e34e288d5487f57f33fff5c10fba3d888ff` for `check_inverse.py`. The traversal following the opening uses the earlier finite checker. To reproduce the separate-array version in the historical record below, use the tranche 43 tree at `5be5b58053be`.

All seven standard-library checkers in [the paper directory](preprints/dyadic-rank/README.md) passed on xanthe. The new [tranche 43 checker](preprints/dyadic-rank/check_ram.py) uses seed 18243 and SHA-256 `952ef6834993badf5142684aa10f8a43e35a213574dd6c4c289ab60248f6fdd4`. Run `python3 -B preprints/dyadic-rank/check_ram.py` from the repository root with assertions enabled. It executes the full tensor recursion, compares the separate inverse with modular Gauss–Jordan, checks rectangular products by ordinary dot products and compares the retained words with the integer archive after overwriting the entire scratch region. It checks both the exact directory capacity and its host-based address bound. These finite checks do not compile Lean.

| Tranche 43 check | Cases |
|---|---:|
| Push and capacity tests at widths 0–6 | 299,593 |
| Pop tests at widths 0–6 | 5,461 |
| Directory passes, including 18 at two | 102 |
| Directed slices, including 612 with no winners | 916 |
| Retained answers read after scratch overwrite, in words | 770 |
| Grids, including 15 with multiple inner blocks | 364 |
| Tensor nodes and scalar products | 3,320 and 158,629 |
| Crops, including 271 low-bit writes of squares | 2,589 |
| Frames on the projection passes | 106,674 |
| Rejected stale read and out-of-frame write | 2 |

Run `python3 -B preprints/dyadic-rank/check_shared.py` from the repository root with Python 3.10 or newer and assertions enabled. The [tranche 42 checker](preprints/dyadic-rank/check_shared.py) at `3a2ebe51e` uses seed 18242 and has SHA-256 `86f7a0f3005e91104fbccf6ed7e5f96f7e8731ec5a49a03e25bfdda6dc29b72c`. All six standard-library checkers passed on xanthe.

| Tranche 42 check | Cases |
|---|---|
| Reservation recurrences | 3,948 dimension and width combinations through the neighbors of $2^{32}$. |
| Actual buffer runs | 3,686 projections, including 18 standalone cases and 1,375 with zero winners. Each run matched its predicted peak, cursor length, arithmetic and logical transfers. The cursor returned to zero after 1,277,688 total moves. |
| Product reuse | 12,208 crops, 816 with binary readout. All 12,606 internal tensor nodes computed exactly 48 children each, 605,088 in total. The scalar count was $12\,208+47\cdot12\,606=604\,690$. |
| Integrity controls | An over-capacity frame, an overwritten live slot, an out-of-range index and reads through released and reused views were all rejected. |
| Signed stream | 367 prime openings across 27 signed runs. Eight runs of each path mask, eight injections and three copy counts agreed with enumeration. Nine totals were negative. The copy divisions gave 280 edge sets with zero remainders. |

Every projection crop ran the full rank-48 recursion. Modular Gauss–Jordan, rectangular dot products and the earlier integer archive supply separate references. The signed traversal after the opening still uses the earlier sampled checker. These finite runs cannot establish Lean acceptance or a machine time bound.

Run `python3 -B preprints/dyadic-rank/check_direct.py` from the repository root with assertions enabled and Python 3.10 or newer. The [tranche 41 checker](preprints/dyadic-rank/check_direct.py) at `4c6248fa4` uses seed 18241 and has SHA-256 `f888934e0712df82533565c03be8e69aa96b9e2f32864460cde3f584387fc9e8`. The tranche 40 stream accepts a writer and opener so the same enumeration can check the new route. Its default run still gives the tranche 40 results below. All five standard-library checkers passed on xanthe.

| Tranche 41 check | Cases |
|---|---|
| Full-adder sums and carry comparisons | Every pair of words at widths zero through seven, 21,845 pairs |
| Padded inversion | Both reflexive identities for all 97 two-by-two matrices over the fields of two and three elements. At primes 2, 3, 5 and 11, 36 permuted triangular matrices of orders one through nine agreed with Gauss–Jordan. Each also recovered a rectangular input through two blocked products. |
| Transfer and exponent inequalities | 7,884 cases including sides adjoining powers of two through $2^{32}$, with fifth powers used for the real exponent |
| Capacity, directory and direct opening | 75 writes, 681 count words, 1,092 offset and length fields, 18 empty buffers, 1,015 openings, 9,800 directed projections including 300 at two, and 12,781 count reads |
| Signed totals and exact division | 24 runs of each mask, 24 labeled injection totals and three normalized counts. All agreed with direct enumeration, including 14 negative totals. The three divisions gave 280 edge sets in total with zero remainders. |

The checker uses the Section 57 test grid, including sampled recursive tensor products and ordinary padded products for further tiles. These checks do not verify Lean elaboration, kernel acceptance, peak memory or physical bit time.

Run `python3 -B preprints/dyadic-rank/check_deferred.py` from the repository root with Python 3.10 or newer and assertions enabled. The tranche 40 [checker](preprints/dyadic-rank/check_deferred.py) at `da4a351d8` uses seed 18240 and the standard library. SHA-256 is `febaeb53eb027ad049a12f2ef4805555caf31d8974e409d0be4fce82d2e2ab16`. It reuses the earlier selection, path extension, sieve and blocked products. It computes modular inverses by Gauss–Jordan and compares against integer row replacement and direct enumeration. All four Python checkers passed on xanthe.

| Tranche 40 check | Cases |
|---|---|
| Every ordered independent binary basis of width zero through four, with every additional row | 25,603 bases over the rationals. At primes 2, 3, 5, 7 and 11, 4,648 singular images were detected and 1,964,381 row evaluations at nonsingular images agreed with row replacement. |
| Ballot, opening and layout arithmetic | Monotonicity at $0\le d\le n$ for $1\le n\le128$, 66,300 directed charge cases and 293 cursor boundary cases through $2^{32}+1$ words |
| Postorder count arrays and transfer allowance | 75 runs, 546 directed blocks, 304 zero-width blocks, 622 count words and 21 empty arrays |
| Projection and traversal | 1,019 openings including 40 at two, 9,856 directed projections, 32,915 grids and 65,858 tile triples. The divisor product excluded two in 26 runs. |
| Signed totals and division | 25 off-diagonal sums, 24 sums allowing the diagonal, 24 weighted injection totals and two unit-weight totals. There were 19 negative answers. The two divisions gave 60 edge sets in total with zero remainders. |

These checks use distinct arithmetic from Lean and do not establish elaboration or physical bit time.

Run `python3 -B preprints/dyadic-rank/check_tiled.py` from the repository root with assertions enabled and Python 3.10 or newer. The tranche 39 [checker](preprints/dyadic-rank/check_tiled.py) at `f086bffdc` uses seed 18239 and the standard library. Its SHA-256 is `7f24f8f1c01f4e7214ac698d174330d3cf2346de4e964edbf90c0d587a7f0570`. It reads the three packed integer literals in `Rank48.lean` and reuses the earlier archive, strip extension and sieve routines. These finite tests passed on xanthe. Both earlier checkers also passed on rerun.

| Check | Cases |
|---|---|
| Integer tensor entries | All 4,096 coefficients, including the 64 nonzero targets |
| Recursive square samples | 32 at side one, 32 at side four and two at side sixteen in each of the binary and odd-prime routes. Further tiles used ordinary padded products. |
| Blocked readback compared with untiled sums | 22,493 grids, 44,239 tile triples, 793 empty grids, 13,829 grids with inner dimension greater than the side |
| Controller and per-cut charge | 19,416 selections, comprising 9,818 trivial or scalar cases, 4,691 small, 371 middle and 4,536 paired cases. Another 354 width and equality boundary checks passed. The exponent comparisons used integer fifth powers. |
| Openings and terminal lists | 677 openings including 37 at two, 1,809 leaf calls and 16 negative numerator words |
| Signed recovery against integer enumeration | 36 off-diagonal path totals and 30 labeled injection totals with 17 negative answers. Two exact divisions counted 75 edge sets in total. |

Run `python3 -B preprints/dyadic-rank/check_measured.py` from the repository root with assertions enabled and Python 3.10 or newer. The tranche 38 [checker](preprints/dyadic-rank/check_measured.py) uses seed 18238 and the standard library. Its SHA-256 is `f7e1517cb619b04ac4541bb4cb9ac52e2b951e3845ffac88b89e29066359d422`. It reuses the tranche 37 selection code and computes dense suffix matrices independently of the hierarchical products. The following checks passed on xanthe.

| Check | Cases |
|---|---|
| Survivor counts against permutation cycle counts through order eight | 46,234 permutations including the empty one |
| Opened boards against the adjacency entries and opening allowance | 1,770 tree openings, including 88 at two. The exclusion product was even in 60 runs. |
| Corrected strip products, widths and counted schoolbook contractions against dense sums and cost bounds | 3,436 traversals |
| Logical merge and scalar traffic against the sieve transfer bound | 49,814 transfers |
| Signed CRT against direct integer assignments and injective tuples | 110 path totals and 57 injection totals, including 47 negative answers and 19 empty streams |
| Unit-weight division against enumerated edge sets | Three exact divisions on a six-cycle and the complete graph on six vertices, totaling 75 edge sets |

The cases include shuffled orders, duplicate neighbors, both masks, empty path families, direct edges, zero weights and a negative projection coefficient. These integer checks do not evaluate Lean or measure physical memory traffic.

Run `python3 -B preprints/dyadic-rank/check_archive.py` from the repository root with assertions enabled and Python 3.10 or newer. The tranche 37 check at `81eb4d1a5` uses the standard library. Its SHA-256 is `19ff8395424f478fed11194811aa0c308e398c176285779ccfe9c7ac25991ce9`. The following runs passed on xanthe.

| Host set | Hosts | Directed boards | Empty bases | Ballot prime slots | Singular projection images | Negative numerator entries |
|---|---:|---:|---:|---:|---:|---:|
| Every directed graph through order four, loops allowed, natural order | 66,067 | 396,320 | 141,072 | 2,820,704 | 24,704 | 0 |
| Orders 5–16, shuffled orders, lists sampled with replacement, seed 18237 | 288 | 7,104 | 2,872 | 122,547 | 1,299 | 237 |

Counts include repeated uses of cached boards. The script compares modular winners with integer rank, recovers the shifted divisor and signed numerator entries, checks them against row replacement determinants, and checks $TU=gA$, the tree allowance and the exclusion product at the root. Singular images count board and projection-prime pairs for which the prime divides the divisor. Another 66,300 cases with $1\le n\le128$ cover the projection and divisor estimates, the bank prefix and the monotone ballot charge. The implementation uses ordinary elimination and independent choice of pivots. It does not evaluate the Lean term or the recursive panel kernel.

A separate run with seed 3752 used 121 loopless hosts, including a six-cycle whose crossing determinant excludes two. Opening each board at the screened primes gave the original adjacency entries. Direct five-role enumeration agreed with all 363 signed totals for three length-two paths with both diagonal masks and for labeled injections. Of those totals 98 were negative. In all 61 symmetric cases the unit-weight division by $2\cdot3!$ had zero remainder and agreed with enumeration of 4,787 distinct copies counted across the cases. This tests the values with direct field sums. It gives no cost evidence for the traversal leaves.

Tranche 36 compared 44,151 Gram determinants with integer permutation expansion. The Python calculation used every subset of at most four distinct binary rows at widths zero through five, with the empty subset at each width. At each of 462,950 odd-prime trials it padded by an identity block, took the first independent half-panel in lexicographic order, corrected the sign by inversion parity and recursed on the pivot and Schur complement. It used explicit one- and two-dimensional inverse formulas. Every residue and every shifted mixed-radix recovery agreed. Of the boards, 9,700 were singular over the integers and 12,403 had positive determinant with a singular image at one or more selected primes. This check uses independent pivot selection and ordinary products.

The same stream recovered all 66,049 integers $-B\le z\le B$ over radii $0\le B\le256$. A separate integer calculation evaluated the schedule recurrences for all 66,177 pairs $0\le n\le128$, $0\le s\le512$, including sizes outside the board constraints. It checked the trial, sieve, scalar CRT and combined inequalities and, for $s>0$, compared fifth powers for the exponent bound. These finite checks do not establish Lean elaboration or kernel correctness.

Tranche 34 derived an archive arithmetic bound on paper. For a board with $a$ distinct source rows and $s$ winners, write $B_s(a)$ for the sum of the two budgets in `chosenRun_spec`, with the widths and list lengths there. Put $F=\max_{0\le s\le n} B_s(0)$ and $R=\max_{0\le s\le n}(B_s(1)-B_s(0))$. At fixed $s$ the formula is affine in $a$ with nonnegative slope. Thus a list of length $x$ costs at most $F+xR$ for these two operations, even with repeats. Each of the $2^d-1$ splits issues two boards, and the child lengths sum to the parent length. Summing by level gives
$$2(2^d-1)F+dSR$$
for depth $d$ and root length $S$. Empty boards retain their fixed charge. These maxima over all winner counts give no promised rank exponent. Selection, support access, list generation, packing and control remain outside this sum.

A Python recursion checked the two multiplicities and the bound for 64,350 combinations of $0\le n\le32$, $0\le S\le64$, $0\le d\le9$ and address parameters 0, 1 and 64. It maximized over feasible counts up to the smaller of list length and $n$, using synthetic widths, list lengths and operation rates to test the summation only. The Lean draft at `2fde1cf8dc` was withdrawn from the tip when the 102 GB decimal pre-build check stopped compilation. No new Lean theorem or paper change is claimed. The source and PDF revert to the tranche 33 evidence below.

Tranche 33 independently checked every subset of up to four distinct binary rows of width four. Modular elimination followed by shifted mixed-radix recovery agreed with permutation expansion on all 2,517 Gram determinants. There were 1,026 singular matrices and 521 matrix/prime pairs with a nonzero integer determinant and zero residue. The empty determinant recovered as one. A separate check (seed 18233) used random positive divisors within the length bounds at all 1,161 pairs of lengths 0–128 and depths 0–8. Recursive products and bit weights agreed with flat multiplication and bit-length summation and satisfied both bounds.

Tranche 32 enumerated all 2,517 subsets of at most four distinct binary rows of width four. For all 3,592 maximal independent subsets, Cramer numerators from row replacement reproduced every scaled entry. All 240,036 entry reads modulo 2, 3, 5, 7 and 11 at coprime determinants agreed with the original bits. In 16 row sets the allowed primes depended on the basis. For example the rows 0001, 0011, 0101 and 0110 have Gram determinant 1 on the first three and 4 on the last three.

Tranche 31 checked a proposed refinement of Section 43 in Python. For every width $w=0,\dots,10$ and all $1,398,101$ ordered pairs in the corresponding unsigned ranges combined, both comparisons by opposite carries were false exactly on equal words. Using these tests to exchange image entries gave the identity and the inversion parity on all 46,234 permutations of orders zero through eight. Filtering the distinct keys $11i+2$ in descending index order by a positional bit mask agreed with filtering by the image set for all 131,071 masks of lengths zero through sixteen.

The proposed charge counts two $w$-column comparisons and two Boolean gates per equality. For each image entry it adds three word reads, two word selections and one word write to two equalities. For side $D$, two flag scans with reserved index writes and the parity sweep then reserve
$2D(w+1)+D[D(10w+4)+4w+3]$ units. Adding both child charges from a zero leaf gave at most $(5w+2)I(m)$ for all 2,145 pairs $0\le m\le w\le64$, with $I$ from Section 43. These finite checks leave the Lean proof, physical addressing, allocation and control open. The disk guard held compilation and replay for this tranche. The Lean and PDF evidence below remains that of tranche 30.

A small example shows why the exclusion product needs a new proof. Take binary rows $110,101,011,100$. The first three have Gram determinant 4. Replacing the third by the fourth gives Gram determinant 1. Both triples span the same rational space, but only the second determinant admits the prime 2. This example concerns arbitrary basis choices and makes no assertion about which triple either ballot returns.

Tranche 30 compared the successive value swaps with direct inversion parity for all 12,948 half-size subsets at sides 2, 4, 8 and 16. Every final table was the identity and every sign agreed.

Tranche 28 checked all 74,963 binary matrices of shapes $0\le a,c\le4$. A separate Python implementation compared rank against the size of the row span, checked both cropped inverse identities and evaluated the selected minor by permutation expansion. It also checked 2,025 products over 3, 5, 7, 17 and 257 with seed 18228, all pairs of dimensions from zero through eight and inner sizes 0, 1, 2, 4 and 8, comparing both ranks with ordinary elimination. These checks exercise the mathematical algorithm separately from the Lean word implementation.

Tranche 27 independently evaluated the four-pivot recursion in Python with bit-packed rows on every binary matrix of order four. All 65,536 passed both inverse identities, the comparison with image cardinality, the determinant comparison by permutation expansion and every adjugate entry by deleted minors. The counts at ranks zero through four were 1, 225, 7,350, 37,800 and 20,160. This checks the block formulas independently of the word implementation. A second Python check (seed 18227) compared both inverse identities and ranks against Gaussian elimination for 1,500 cases at orders 2, 4 and 8 over primes 3, 5, 7, 17 and 257. All passed.

For tranche 26 an independent Python check used all order-two matrices over the fields of orders 3, 5 and 7 and 1,000 random order-four matrices per field (seed 18226). Of 6,107 matrices the recursive guard rejected 2,056. The other 3,319 invertible and 732 repaired cases agreed with direct cofactor expansion and a separate rank scan. Every case with rank deficit at least two had zero determinant and adjugate. This checks small examples only.

Tranche 25 used a separate Python calculation on the three rational data files and again on the packed natural literals in Lean. Both checked all 4096 scaled tensor coefficients. With seed 18225 the latter check compared 96 padded recursive products at sides 1 through 16 over 2, 3, 5, 7, 17 and 257 against direct dot products, lifting the binary case to 17. It also compared the repair formula with direct minors on 400 singular four-by-four matrices with invertible leading three-by-three minor over 2, 3, 5 and 7. All comparisons agreed.


Tranche 22 compared the two stopped runs and one cofactor with signed minors by permutation expansion. It covered all binary matrices of orders 1–4 and ternary matrices of orders 1–3, plus 600 dependent examples of orders 1–6 over primes 2, 3, 5, 17 and 257 (seed 18230). The stopping test agreed with determinant vanishing on all 86,433 inputs. All 814,445 entries matched on the 46,791 singular cases with nonzero adjugate and 8,025 with zero adjugate.

A separate Python calculation for tranche 21 (seed 18229) compared padded tile arrays with ordinary rectangular multiply-adds. For all outer lengths 1 through 10, inner lengths 1 through 8 and primes 2, 3, 17 and 31, all 96,800 output entries in 3,200 cases agreed. This checks the indexing convention independently of the Lean proof.

A separate Python check for tranche 20 compared the preorder triples of the carry-based size recursion with direct comparisons and list slicing. All 21,120 combinations of $0≤n≤65$, $R$ in {1,2,3,4,7,8,16,65}, $2≤p≤9$ and depths 0, 1, 2, 4, 8 agreed. The width and column inequalities held throughout, with the identical shared power term omitted on both sides.

An independent Python calculation (seed 18228) compared determinants by modular elimination after row replacement with signed minors by integer expansion. All entries agreed on 4,756 matrices over the primes 2, 3, 5 and 7, including 1,323 singular matrices, 1,228 of them with nonzero adjugate. The check exhausted orders zero through two and order three over the binary field, then sampled 100 matrices per remaining field and order through five.

Independent scratch tests compared the marking table with trial division for 515 limits, including every limit 0–512. With exclusion products 1–128 and requests 0–6, all 896 lists agreed with direct coprimality filtering and all 67,284 restoring remainders matched integer remainder. A separate check (seed 18205) used 480 binary panels at orders 0–7. It included zero and full panels. Modular selection agreed with rational rank even in the 991 batches that lost rank in some characteristic. The decoded scaled products recovered the original rows. Tests in characteristics 2, 3, 5, 7 and 11 gave 2,191 valid evaluations and 209 exclusions. These experiments are separate from the Lean build and kernel replay.

A scratch implementation (seed 18204) constructed and packed 512 arrays across orders 0–15 with shuffled vertices, empty and complete rows, asymmetric lists, repetitions and loops. After restoring the arrays, all 77,760 ordered overlap queries across the whole host and all directed panels matched set intersection and the predicted read counts. Construction stayed within the transfer and payload bounds.

An independent mixed-radix calculation used all ordered subsets of the primes 2, 3, 5 and 7, including the empty list. For each list of product $m$ it tested every integer in $[-B,B]$ with $B=\lfloor(m-1)/2\rfloor$. All 6,693 outputs matched and all 24,864 digit updates had the canonical shifted residue and fit the predicted width. These checks do not enter the proofs.

A separate Python calculation (seed 18203) enumerated all 1,100 simple labeled graphs on zero to five vertices and took 100 further inputs at each of orders six and seven, including empty and complete graphs. Each adjacency entry was repeated one to three times and the lists shuffled. For each graph and each of $p=3,4$, the integer coincidence recurrence with signed weights in $[-3,3]$ agreed with explicit injections. Unit weights with restoring division gave the exact number of distinct undirected edge sets in all 2,600 tests, of which 228 were nonzero. The division calculation also matched quotient and remainder in all 262,144 cases with dividend 0–1023 and divisor 1–256. These tests are independent of the Lean proofs.

The Lean audit checks the layouts 63 and 7746, the frame 18, the framed product $(35,423)$, the division frames 9768 and 11160, the tallied cross blocks $(28,15)$, $(24,23)$, $(24,11)$, $(168,39)$ and $(4,3)$ and the tallied leaf $(4,11)$. It checks that one overlap equals 1 and that a dot product of 1 and 2 modulo 5 on two explicit positions returns 4 in 112 columns, duplicate composite marks, the zero and unit search limits, prime exclusion by binary division, a remainder tree whose survivors agree with that division, two products by −1 modulo $2^{16}+1$, an integer product at level three, a Newton reciprocal, Newton divisions with and without the final quotient correction, a remainder tree run by these divisions, both ends of a signed offset range and a mixed-radix interval, a wide product, the six-, seven- and eight-cycle kernel weights of injective and repeating labelings, a shared row query with repeated and excluded keys, division with and without a remainder and inversion modulo 2 and 7. It checks that the diagonal $(2,1)$ yields one pivot modulo 2 and two modulo 3. For the plan charged once it checks that the prime count bound at $n=3$, $W=5$ and two roles is 12 and that a composite modulus costs nothing. For the determinant it checks that the signs of the exponents 3 and 4 at the prime 7 are the words 6 and 1, that the zero tests of the words 5 and 0 on 3 bits are false and true in 3 columns, that the pivot scan on 3 bits finds the second pivot of the words [0, 5] in 6 columns, none in the words [0, 0] in 6 columns and the first pivot of the words [5, 0] in 3 columns, that the negated reciprocal of 3 modulo 5 on words of 3 bits is the word 3 in 336 columns, that the first step with the empty minor and a search of 3 columns returns 3 in 435 columns, that the empty determinant is 1 at no cost, and that the determinant cost at dimensions 1 and 2 is 435 and 977. For the inverse it checks that a step at two rows takes 608 columns and at one row 96, that the inverse cost is 1228 at two rows and 99 at one row, and that over `ZMod 5` the run on the rows [0, 1] returns the inverse of [[1, 2], [3, 4]], which is [[3, 1], [4, 2]], in 1222 columns, each row finding its pivot at the first pending column it tests, that the permutation matrix [[0, 1], [1, 0]] is its own inverse through a pivot in the second column, that the singular matrix of ones stops after one step with the words [1, 1 | 1, 0] and [0, 0 | 4, 1] in 614 columns, and that the inverse of [2] is [3]. For the adjugates it checks that the width parameter of the plan of size 6 is 12, that the adjugate cost is 598 at one row, 2461 at two rows with three magnitude bits and 2589 with one, that the reduced Gram entry of a one-vertex host is the word 1 in 48 columns, that the Gram matrix of the row {0} on the basis of both rows of a two-vertex host is [[1, 1], [1, 2]], and that scaling the words of [1] by the word 3 gives the words of [3] in 48 columns. For the value of the projection it checks that the entry residue of the list of pairs at the primes 5 and 7 is the word 3 at the prime 5, the word 2 at the prime 7 and zero at the prime 11, that one mixed-radix step on words of 3 bits at the width 7 takes 841 columns and one entry over two characteristics 1689. For the stored strips it checks that the magnitude bits at rank bound 2 are 6, that over `ZMod 5` on words of 3 bits at two magnitude bits the reciprocal word of the determinant 2 is the word 3 in 320 columns, that the entry word of −3 formed from its residue 3 and the reciprocal 3 is the word 1 in 96 columns, that the shared tree cube of twelve moduli of 4 bits over an entry of 6 magnitude bits is the framed rate at 55 plus twelve times the framed rate at 98, so the cheaper cube of those twelve primes is twelve cubes of the direct reduction and the shared reduction of the entry 3 at the primes 5 and 7 takes the direct route, that the direct reduction of the entry −3 of 6 magnitude bits on words of 3 bits at the primes 5 and 7 has the words [3, 3], the sign true and 2·96 columns, that its access log is [6, 3, 6, 3] and that with addresses of 4 bits the entry is laid out in 230, that the laid direct reduction of a hierarchy at depth 0 is 0, that the stored entries and the words of a hierarchy at depth 0 are 0, that the residue and the conversion budget without paths of the run without the sharing are 0, and that the conversion budget without paths is 0. For the plan charged once it checks that the prime count bound is never below two. For the support probes it checks that the column price of a count at most $2$ is $3$, that the adder returns $1+1$ in $2$ columns, that a batch of one row has one membership test and a batch of two rows six, that the tallied overlap of the row $\{0,1\}$ with the row $\{1\}$ has value $1$ in $3$ operations and the tallied overlap of the row $\{1\}$ with the row $\{0,1\}$ takes $1$ operation, that the Gram entries of the batch of both rows take $8$ operations, and that the plan of that batch and of the singleton batch has $7$ membership tests and $9$ Gram-entry operations. It also proves that two directed presentations of a repeated edge with signed endpoint weights −3 and 2 give −12 for two one-edge paths.

A separate scratch implementation with seed 182 tested 40 ordered inputs on 0–7 vertices, including empty, complete and asymmetric graphs, loops and repeated entries. It merged Gram bases, solved the projection exactly by rational elimination, and used transposes and descendant corrections for the stored path products. Signed endpoint and internal weights were drawn from −3 through 3. All 120 two- and three-path totals matched direct recursive enumeration, including 678 modular evaluations and 51 skipped bad-prime occurrences. This checks the algebra independently of Lean. The experiment used explicit feature tuples and stopped as soon as the CRT product exceeded twice the output radius.

A separate Python reimplementation of the new trees (seed 18206) built 3,000 random lists of 0–40 moduli below $2^{64}$ and reduced values below $2^{400}$. Every residue matched direct reduction, every height was at most $c(\ell)$ and every charge was within the `Batch.remainders_spec` bound for $\mu(N)=N(c(N)+1)$. A further 400 screens used random exclusion products of up to 3,000 bits and products of all primes up to random bounds of at most 4,000, with 0–12 requests. The survivors matched direct coprimality filtering, and every charge satisfied the `batch_spec` and `batch_quasi` bounds. For $D$ of 5,345 to 5,619 bits the tree charges were $5.7$–$6.1\cdot10^8$, compared with $6.7$–$7.4\cdot10^{10}$ columns for direct division. These checks are independent of the proofs.

A separate Python calculation (seed 18207) enumerated all 203 partitions of six positions. It recovered the 41 loopless ones and their 12 orbits, and every Lean weight equals the Möbius weight times the orbit size. The kernel identity held for all 15,630 loopless labelings by six values. On 113 random simple graphs of orders 0–9, including empty and complete graphs, the corrected sixth trace was divisible by 12. Its quotient matched a brute-force six-cycle count, which was nonzero for 25 graphs. On 18 graphs of orders 1–6 all 216 restricted walk sums matched their closed forms. A second calculation (seed 18307) enumerated all 877 partitions of seven positions. It recovered the 162 loopless ones and their 20 orbits and confirmed every Lean weight and representative. The kernel identity held for all 279,930 loopless labelings by seven values. On 113 random simple graphs of orders 0–9 the corrected seventh trace was divisible by 14, and its quotient matched a brute-force count, nonzero for 16 graphs. On 15 graphs of orders 1–5 all 300 restricted sums matched their closed forms. A third calculation (seed 18308) enumerated all 4,140 partitions of eight positions. It recovered the 715 loopless ones and their 81 orbits, confirmed every Lean weight and representative, and checked the kernel identity on all 715 loopless labelings by least positions. On ten graphs of orders 2–5, including the complete ones, all 810 restricted walk sums equaled the homomorphism sums of their quotient graphs, and 748 were nonzero. The 35 graphs and coefficients read back from the Lean source equal those in the packet log up to isomorphism. On 138 random simple graphs of orders 0–9, including empty and complete graphs and 24 further dense graphs of order eight, the corrected eighth trace was divisible by 16. Its quotient matched a brute-force count, nonzero for 22 graphs. These calculations are independent of the Lean proofs.

A separate Python reimplementation of the layout (seed 18209) built 3,000 balanced trees on 0–256 positive moduli of at most $2^{64}$ and reduced values of up to 1,000 bits. Every leaf residue matched direct reduction. All array sizes, both phase logs, the whole access log and the word counts for $b=1,7,8,32,64$ met the bounds of `Batch.balanced_nodes`, `ModTree.prods_bits`, `ModTree.resids_bits`, `ModTree.accessLog_sum`, `ModTree.accessLog_length` and `Batch.laid_words`. The largest ratio of traffic beyond $\beta(y)$ to $(h+1)w$ was 4.73. On 400 complete order trees of depth 0–9 with random positive determinants of at most $2^{40}$, the exclusion log met `Cache.exclusionLog_sum` and had exactly $10\cdot2^H-9$ entries. These checks are independent of the proofs.

An interpreted Lean evaluation of `Fermat.natMul` returned the exact product for $N=0$ through 8, at 48, 120, 360 and 6,152 cells on levels one to four. Thirty random residue products at level four agreed with reduction. A separate Python reimplementation (seed 18210) mirrored `Bits.adc`, the word operations, the transform and every stage of a level with the same cell accounting. It reproduced these values and the three audit examples exactly. All 443 residue products on levels 0–11, with moduli up to $2^{2048}+1$ and including the operand $-1$, matched reduction of the integer product. On levels four to eleven their cells were at most 0.87 of `Fermat.cellsAt`, and below level four the schoolbook routine uses exactly that many. All were within $600(k+1)^22^k$. All 240 integer products with $N$ from 0 to 1,024 were exact and within $\mu_F(N)$. No adder received an operand wider than its columns. `Fermat.over_le` and both closed forms of the recursion held for all levels up to 199. There `Fermat.cellsAt` reached at most 0.84 of $600(k+1)^22^k$, at level 131. The rate was monotone and superadditive on all 12,900 pairs of a grid. These checks are independent of the proofs.

An interpreted Lean evaluation of `Newton.divmod` with an exact multiplication charged $N^2$ cells returned the exact quotient and remainder in 3,000 pseudorandom divisions with operands of up to 300 and 200 bits. Every charge was within $\delta$, at most 0.019 of it. All 4,032 divisions with dividend and divisor below 64 were exact. A separate Python reimplementation (seed 18211) mirrored `Newton.fix`, `Newton.newton`, `Newton.recip`, `Newton.divmod` and the tree run with the same cell accounting. It used an exact multiplication charged $N(c(N)+1)$ cells and the mirror of `Fermat.natMul` from the previous check, and it reproduced the four audit values. All 788,216 Newton steps met $aR<4^n<a(R+9)$, and 59 of them needed all eight correction rounds. All 1,308 reciprocals of 1 to 4,097 bits, 36,820 divisions and 416 remainder trees of up to 200 moduli were exact. The final quotient correction occurred in 878 divisions. Every charge was within `Newton.recip_spec`, `Newton.divmod_spec`, `ModTree.run_spec` and the closed bound of `Batch.remainders_spec` at $\delta$. The largest ratios to these bounds were 0.23 with the exact multiplication and 0.02 with the Fermat multiplication. No adder received an operand wider than its columns. Both division rates were monotone and superadditive on a grid, and $x(c(x)+1)\le\delta_F(x)$ held for $x<400$. These checks are independent of the proofs.

A separate Python reimplementation of the tally (seed 18212) mirrored `Hier.sumT`, `Hier.prodT`, `Hier.entryT`, `Hier.pointT`, `Hier.factorT`, `Hier.directT`, `Hier.pairT`, `Hier.blockT` and `Hier.countT` with the same operation counts. It reproduced the six audit values. On 4,000 random cross blocks of zero to six strips of width at most four, empty strips included, on shores of at most six vertices, every value equaled the literal sum $\sum_{x,y}u(x)v(y)\,\mathrm{point}(x,y)$ and every count stayed within $(10p+20)SR^p$, at most 0.087 of it; 833 blocks took the small regime and 1,032 the paired regime. On 300 random trees of depth zero to four with up to four paths the count stayed within $S(p+3+d(2(10p+20)R^p+3))$, at most 0.714 of it. These checks are independent of the Lean proofs.

A separate Python reimplementation (seed 18213) mirrored the word plan: the pivot scan, the prime trials and their cost, the product of the overlaps with a supplied matrix, the cap and radius of the modulus lists, and the word width and word rate of the section on generated primes. On 500 random simple hosts of one to ten vertices at four densities, half of them with a shuffled row order, all 8,312 directed factors satisfied the bounds of `Sparse.factorWords_spec` and `Bits.projectWords_le`, at most 1 and 0.058 of them; 5,424 of their bases were empty and cost nothing for the projection. The word plans of all 500 hosts stayed within `Sparse.pricesWords_le`, at most 0.640 of it. For every size below ten, weight bound below eight and each of eight bounds up to the cap at that size, all 5,812 primes of the bounded lists were at most $2$ to the word width of the size. These checks are independent of the Lean proofs.

A separate Python reimplementation (seed 18214) mirrored the adder `Bits.adc`, the column price of a count, the word width and word rate of the section on generated primes, the tallied overlap, the Gram entries of a batch and of a plan, the membership tests and the elimination charge of the batches of a plan, the plans of both orientations at every split, the probe-free prices and the closed-form probe columns. All 65,829 adder sums of operands below $2^b$ for $b<8$ returned the sum in $b$ columns, and all sums of two counts at most $W<40$ took at most $\lceil\log_2W\rceil+2$ columns. For every size below twelve and weight bound below ten the word width was at least one and two operations on counts fit one cube of the word rate. On 2,000 random simple hosts of one to ten vertices at four densities, half with shuffled row order, the tallied Gram entries of all 31,486 directed cuts stayed within twice the membership tests of their plans, at most 0.900 of it; the tests of every plan within $(\mathrm{depth}+1)\,2r$ times its support mass and the eliminations within the elimination term of the allowance, at most 0.667 and 0.254 of them; the bill of every plan equalled its tests plus its elimination charge; the tests of all plans of a host within $(\lceil\log_2 n\rceil+1)\,2r\,m'$, at most 0.667 of it; the Gram entries of a host within twice the tests of all plans, at most 0.851 of it, and their columns within the closed-form probe columns and within the first term of the probe rate times $m'$ per cube, at most 0.0006 of it; with the overlaps $r\,m'$ per cube within the whole probe term; the abstract price of every host equalled its tests plus the probe-free price; and the probe-free price stayed within $r\,m'$ plus the row rate on every vertex, at most 0.053 of it. A second seed (18215) gave the same maxima on 2,000 further hosts, with 31,746 cuts. These checks are independent of the Lean proofs.

A separate Python reimplementation (seed 18216) mirrored `Bits.detW` on words of `b` bits: the pivot search at `b` columns per row, the negated reciprocal at `(2b+1)` product costs, one cell per cleared entry and two products per level, with the modular arithmetic exact. On 14,400 random matrices of orders one to six over the primes 2, 3, 5, 7, 11 and 101 at three densities, with the first column forced to zero in 15% of them, every value equaled the integer determinant reduced modulo the prime, including the 9,024 singular ones, and every cost equaled `detCost`, which stayed within $3d^3$ cubes of `perCube` at `k = 1`, at most 0.329 of it. It reproduced the audit values 435 and 977. A second seed (18217) gave the same maxima on 14,400 further matrices, 8,989 of them singular. These checks are independent of the Lean proofs.

A separate Python reimplementation (seeds 18218 and 18219) mirrored `Bits.gjW` on words of `b` bits: the pivot search at `b` columns per pending column, the reciprocal, a scaled row of `2d` products and a cleared row of `2d` cells, with the modular arithmetic exact; `Bits.detW`, `Bits.invert` and `Bits.adjugateWords` with their cost accounting; the modulus lists avoiding a determinant, their lengths and their largest primes; and the word width of the plan. On 1,440 random matrices of orders one to six over the primes 2, 3, 5, 7, 11 and 101 at three densities, with the first column forced to zero in 8% of them, every nonsingular run gave the integer inverse reduced modulo the prime and a left inverse of the matrix, every singular run stopped early with pending columns, and every cost stayed within `invertCost`, at most 0.170 of `4d³` cubes of `perCube`; 700 of the matrices were singular (665 for the second seed). For each matrix the adjugate on words equaled the integer adjugate reduced modulo the prime when the characteristic was good, its cost stayed within `adjugateCost`, at most 0.121 of `9d³` cubes, and the product of a random integer overlap with the adjugate words was the integer numerator reduced, at most 0.294 of `(|I|d² + 9d³)` cubes. For 300 random sizes, weight bounds, dimensions and determinants below the cap, every prime of the avoiding list was at most `2` to the word width of twice the size, the avoiding list had the same length as the unrestricted one, and the tile products with their adjugates stayed within the abstract projection price plus the adjugate price at the plan's rate, at most 1.000 of it (the tight case `|I| = d = 1`). These checks are independent of the Lean proofs.

A separate Python reimplementation (seeds 18220 and 18221) mirrored `Bits.entryResidue` and the signed CRT of the fed words, the reciprocal and entry words of the former per-residue conversion of WordStrips with their columns, the stored entries and conversion counts of random hierarchies, the lookup columns, and the comparisons `Sparse.gramRate_probes` and `Hier.conversionBudget_le`. On 400 random projections for each seed, with bases of sizes 1–5, integer Gram matrices of nonzero determinant and random integer overlaps, all 11,760 numerator entries (6,112 and 6,648) were reconstructed exactly from their residues at the primes avoiding the determinant, and a prime without a pair read zero. On 3,000 random words, primes, magnitudes, determinants and entries for each seed the entry word was the reduced entry times the reciprocal of the reduced determinant, and the entry word together with the reciprocal of the determinant stayed within two cubes of the word rate. On 300 random simple hosts of 1–8 vertices for each seed the stored entries stayed within $r\,n\,\mathrm{depth}$ and the conversion counts within $2\,r\,n\,\mathrm{depth}$ (largest ratio 1.000 for both), and the reads, one per membership test at $\lceil\log_2 n\rceil+1$ columns, within the lookup columns (largest ratio 0.375). On all 1,716 grids of $n<40$, $r<12$ and $b\in\{1,2,3,5\}$, $2Prn\,d$ stayed within $\mathrm{rowRate}\,n\,d\,g/2$ at $g=P$, and on all 720 grids of $n<60$, $W$ and $n'$ tested, $2(c(W)+2)+(c(n)+1)$ within the word rate of $n'$ and $W$. These checks are independent of the Lean proofs.

A separate Python reimplementation (seeds 18222 and 18223) mirrored `Bits.adc`, the zero test and the pivot scan, the entry word formed from a residue, the mixed-radix steps and the decode of Section 17 with their exact columns, the CRT price, the balanced remainder tree of Section 26 with the framed rate of Section 27 (its node products, its root reduction and its descent), `treeCube` and the rate comparisons. On 27,068 and 26,950 words the zero test returned the right answer in exactly $b$ columns, and 5,411 and 5,415 scans found the first nonzero word in order at $b$ columns per tested word, stopping at the pivot (mean 0.346 and 0.353 of the former budget of $b$ columns per word). On 3,000 random word widths, primes, magnitudes, determinants and entries for each seed the word formed from the residue of the magnitude, the sign and the reciprocal was the reduced entry over the reduced determinant in at most two products, and with the reciprocal of the determinant once per directed cut the words of a cut stayed within one cube per stored entry. On 1,500 random prime lists, shifts and entries for each seed the mixed-radix reconstruction returned the entry in $\ell\cdot\mathrm{fee}+k$ columns, within $23\ell^2+25\ell+1$ cubes (largest ratio 0.035), and the CRT price stayed within $143\,a\,L^2\,r^3$ on 27,610 $(n,a,d,r)$ grids (largest ratio 0.149). On 300 random prime lists and entries for each seed the remainder tree at the framed rate returned the right residues within the bound of `Batch.remainders_framed` (largest ratio 0.941) and within `treeCube`, and $4r\le\mathrm{rowRate}$ held on 1,716 $(n,r,b)$ grids. The shared reduction is expensive at the framed rate: per entry it took up to 6.5 and 7.0 million residue cubes in these samples, and the rate it needs, twice the rank bound times `treeCube` over the row rate, was between 0.89 and $5.4\cdot10^5$ times the residue cube rate on 5,148 $(n,r,b,T)$ grid points and within it on 7 of them, the widest entries only; the shared reduction is therefore charged at its own rate. The shared reduction is not evaluated by the Lean kernel in the audit. These checks are independent of the Lean proofs.

A separate Python reimplementation (seeds 18226 and 18227) mirrored the access log of the mixed-radix reconstruction and of the remainder-tree route, the laid entry of the reconstruction, the laid cubes of both routes of the shared reduction and the selection between them, with the framed rate of Section 27 recomputed from its definition. For each seed, 4,000 random widths, magnitudes and list lengths gave the sums and the lengths of all three access logs (`Bits.tableLog`, `Sparse.treeLog`, `Sparse.directLog`) exactly; 4,000 random word widths, characteristic counts and address widths kept the laid entry of the reconstruction within twice the columns of its steps and its decode plus an address and a control step per access; and on 4,000 random `(b,k,a,T)` grids the cheaper laid cube was the minimum of the two laid routes, was monotone in the count of moduli, and stayed within `T(2·perCube+2a+2)`. The laid tree route was the cheaper one on none of the 8,000 grids, costing between $1.14\cdot10^5$ and $6.63\cdot10^8$ times the laid direct route, with `b` up to 64, `k` up to 4,096, `a` up to 64 and `T` up to 256. The reimplementation reproduces the audit's worked examples: the laid entry of the reconstruction over two characteristics on words of 3 bits is $1689+41+35=1765$ columns at an address width of 4, `treeCube 3 6 2` is 1,860,229,236 and the cheaper laid cube over two moduli is 230, the laid direct route.

A separate Python reimplementation (seeds 18224 and 18225) mirrored `Bits.reduce` as `Bits.times` by the sign over the magnitude bits, the direct reduction of a stored entry at the primes of a list with its sign and columns, its access log and its layout, the cheaper cube and the algebra of the run. On 3,000 random word widths, primes, magnitude bits and entries for each seed the reduction returned the residue in exactly `4(b+1)k` columns, and on 1,500 random prime lists, address widths and entries for each seed the direct reduction returned the residues of the magnitude with the sign of the entry at `T·4(b+1)k` columns, its access log of `k` and `b` bits per prime, and its layout at `T(4(b+1)k+k+b+2(a+1))`, within `T(2·perCube+2a+2)`. The cheaper cube is at most `T` cubes of the word rate on 1,800 `(b,k,T)` grids and on 3,456 grids of hosts `(n,r,W,roles,b)` at the prime count bound and the magnitude bits of the entries. The remainder tree at the framed rate is the cheaper route on none of the 1,800 width grids, with `b` up to 64, `k` up to 4,096 and `T` up to 256, and on none of the 3,456 host grids: it costs between 1.07·10⁵ and 1.21·10⁹ times the direct reduction there, and the rate it alone needs, `2r·treeCube/rowRate`, is between 1.74·10⁴ and 1.02·10⁹ columns. The algebra of the run held on 12,000 random parts for each seed at the three fractions of the shared reduction, none, one half once and a quarter per prime, and `4r ≤ rowRate` on 1,716 `(n,r,b)` grids. These checks are independent of the Lean proofs.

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

**C₆ catalogue clarification.** The products packet also lists a paw (triangle plus pendant edge). It cannot be a loopless quotient of a six-walk. The pendant edge must be used an even positive number of times, leaving at most four steps on the triangle. Covering all three edges in four steps repeats just one edge, leaving two odd degrees. The paw therefore has zero coefficient. The actual ten shapes and the aggregate coefficients from the independent enumeration are edge 4, three-vertex path −12, triangle −4, four-vertex path 3, three-leaf star 4, square 6, diamond 9, square with leaf −6, two triangles sharing a vertex −3 and hexagon 1. `Six.corrected` now proves these coefficients. The original dossier is preserved.

A separate scratch calculation with seed 182 used six graphs at each order 1 through 9, including empty and complete graphs. Rational pivot elimination, two moment matrices and the signed recursive sieve agreed with explicit assignments in 162 parallel-path and 216 biclique cases. Host-support inversion agreed with distinct tuples in 216 cycle cases (lengths 4, 6, 7 and 8). These 594 small semantic comparisons and the census are ancillary computational checks. They are independent of the proofs, are not benchmarks, and do not certify the scripts in the research folders.


In an earlier separate Lean evaluation, duplicate neighbor lists on a three-vertex path gave cut ranks one and zero for the full bipartite cut and empty shore, respectively. The prime selector skipped all divisors of 30 and returned 7, 11, 13, 17. Signed CRT returned −97, −1, 0, 88 and 97 at radius 97. A register trace with overwrites computing $xy^2+x$ at $(-3,4)$ returned adjoints $(17,-24,0)$ with 13 scalar operations. Modular addition and multiplication matched ordinary reduction and the stated column counts for all 961 pairs modulo 31.

## Reproduction and evidence

The [tranche 114 record](#tranche-114-on-nibbles) covers the latest additions and extends the [tranche 113 scoped audit](#tranche-113-verification-boundary). The [tranche 112 record](#tranche-112-on-nibbles) gives the previous family audit and [serial kernel replay](#tranche-112-kernel-replay). The [tranche 105 record](#tranche-105-on-bakkie) covers the earlier family through Section 535. The [resume record](#tranche-101-resume-on-bakkie) supersedes the earlier tranche 101 handoff. Its [scoped recipe](#reproduce-the-scoped-audit) checks the repaired targets and the new transform modules. The build and replay records below apply to the revisions named in each entry.

Tranche 33 verified the Lean sources through `ab23a45fc1d0fced05f773aae7801873a4d0f43e` on nibbles on 2026-12-22. Master `0129199622` was already included. PanelFeed, PanelArchive, PanelSolve, PanelInject and PanelProduct compiled with `--trust=0 -DElab.async=false -DwarningAsError=true` using existing dependency objects and passed direct kernel replay. The first aggregate replay covered 165 names before adding PanelProduct. Nine direct replays including PanelProduct completed the exact 174-name source set. The final import-only aggregate and audit compiled under the same flags. The audit counted 7,469 declarations, 4,703 theorems and 1,206 explicit axiom reports. Only propext, Classical.choice and Quot.sound occurred. All 177 Lean files changed against master passed the sorry/admit/native_decide scan. Builds used the shared lock and a 102 GB decimal stop threshold.

Two fresh Tectonic renders matched the 50-page, 271,715-byte committed PDF. Both and the repository copy passed libqpdf. No overfull or underfull boxes were reported. PDF SHA-256 `5765a959ff9ec97097f26bb4c90427e223c52f877820fe3337b7765aa0c1e8ac`. TeX SHA-256 `d34061bcef3217375a12901198d8c67a190ecd066c0f4c9720025ab04e7d4935`.

Tranche 32 verified Lean through `9a4ae883633986c4a5a2bc88235b2ee57e0647a5` on nibbles on 2026-12-22. Master `0129199622` was already included. The six changed proof modules (Projection, PanelTraffic, PanelFeed, PanelArchive, PanelSolve and PanelInject), aggregate and audit compiled with `--trust=0 -DElab.async=false -DwarningAsError=true` under the shared lock using existing dependency objects. Each changed proof module passed direct kernel replay. Aggregate replay listed 165 modules. Direct replay from the original dependency directories covered CountPivots, Original, PanelDet, PanelLedger, PanelOrder, PanelSlots, PanelVote and Quadrants. The union matched all 173 source names exactly. The audit checked 7,437 declarations including 4,684 theorems and 1,202 explicit axiom reports. The only axioms were propext, Classical.choice and Quot.sound. All 176 Lean files changed against master passed the sorry/admit/native_decide scan.

Two fresh Tectonic renders agreed byte for byte with the committed 49-page PDF. There were no box diagnostics and libqpdf passed. The 268,024-byte PDF has SHA-256 `a54b508d27f9011178e4c408af1f5ceb482defdde8c2be75630b79a69c2baf5c`. The TeX SHA-256 is `f09a1f7520c62376f511bd7d95e89e7cf75c19a58362bcb412aec3bc987cf6ce`.

Tranche 30 verified Lean at `dcead3b1282e01b64f99b8cf9bb9afba849259da` on nibbles on 2026-12-22. Master `0129199622` was already included. Under the shared lock the three new modules, aggregate and audit compiled from a fresh Git archive using `--trust=0 -DElab.async=false -DwarningAsError=true` and existing dependency objects. Each new module passed direct kernel replay. Aggregate replay covered 163 modules. Direct replays from the dependency roots added Original, CountPivots, Quadrants, PanelVote and PanelDet. The combined list matched all 168 expected names exactly. The audit counted 7,354 declarations and 4,628 theorems across the family, with 1,189 explicit axiom commands and only propext, Classical.choice and Quot.sound. All 171 Lean files changed against master passed the sorry/admit/native_decide scan.

Two clean Tectonic builds of the 47-page paper agreed byte for byte with the repository PDF, with no box diagnostics. Both builds and the repository copy passed libqpdf. The 261,964-byte PDF has SHA-256 `8cbe01a30ea0173fb85d661a6c2b1e040b10626e00c922680ac3b07a391fb136`. The TeX SHA-256 is `e999c28e0042bc02dc036445a77e00a0c924693505ec50087b412a8b31125b2b`.

Tranche 29 verified Lean through `db7f3eb19c5b96105922bc59ece9d20a67332b6f` on nibbles on 2026-12-22. Master `0129199622` was included. Under the shared lock, PanelDet, PanelVote, the aggregate and audit compiled freshly from Git archives with `--trust=0 -DElab.async=false -DwarningAsError=true`. Unchanged dependencies reused prior build products. The first replay at `9e2647359b` covered 161 modules including the empty aggregate. Direct replays covered Original, CountPivots and Quadrants from earlier output roots and the new PanelVote from the final tree. The final aggregate was recompiled and audited with zero declarations. The combined replay list matched all 165 names exactly. The audit counted 7,268 declarations and 4,578 theorems, with 1,182 explicit reports and only propext, Classical.choice and Quot.sound. All 168 Lean files changed against master passed the sorry, admit and native_decide scan.

Both fresh Tectonic renders matched byte for byte. Both and the repository copy passed libqpdf without warnings. The 46-page PDF has 258,802 bytes and SHA-256 `0aef956d8721b55d5d423f7068053d7333d2f2f5ef5243411c44762bef810c15`. The LaTeX SHA-256 is `224bfa8bbff5462ffe2c1135abf3be63c2894f49931cefd540667e8ffd037bd2`.

Tranche 28 verified the Git archive of `dbbe49a1dc88aed71067c43f7bbd9add78cbfd90` on nibbles on 2026-12-22. Master `0129199622` was already included. Original, CountPivots, the aggregate and audit compiled freshly under the exclusive lock with `--trust=0 -DElab.async=false -DwarningAsError=true`. The 160 unchanged family modules reused the previous build products. The audit covered 163 modules, 7,156 declarations and 4,506 theorems with 1,171 explicit reports and only propext, Classical.choice and Quot.sound. The family kernel replay exited zero and listed 162 modules. The missing Quadrants module was replayed separately with `leanchecker -v MathProofs.DyadicRank.Quadrants` on the identical object in the tranche 27 output directory under the lock. The combined list matches the 163 repository source names exactly. All 166 Lean files changed against master passed the source scan for sorry, admit, native_decide and the other shortcuts listed below.

Two clean Tectonic renders matched. Both and the committed PDF passed libqpdf without warnings. The 44-page PDF is 251,607 bytes with SHA-256 `1ded300c3bef77ea301bffeb27d840a2faa93903ca3234b0dfd1424cf7d70977`. The LaTeX SHA-256 is `b94235d6e2cbb7d51ad6f825299c38130918e697f32a7c4ae5f4920cd557ffca`.

Tranche 27 verified the Lean changes at `c11a10de970c2c0110aacadad9be207e38e26a2b` on nibbles on 2026-12-22. Master `0129199622` was already included. The changed module, aggregate and audit were freshly compiled from the Git archive with `--trust=0 -DElab.async=false -DwarningAsError=true` under the build lock. The other 159 family modules used unchanged tranche 26 build products. The exhaustive audit covered 161 modules, 7,073 declarations and 4,459 theorems, with 1,161 explicit reports and only propext, Classical.choice and Quot.sound. Kernel replay exited zero and its 161 module names matched the source list exactly. The scan of all 164 Lean files changed against master found no sorry, admit or native_decide. The reproduction script below includes Quadrants for a full rebuild.

Two fresh Tectonic renders of Section 39 and the preceding paper matched byte for byte. Both and the repository copy passed libqpdf without warnings. The PDF has 43 pages and 247,883 bytes. Its SHA-256 is `ddf49b1867ce1f05ba71d4c56705aae9099e9a07983d16e5150c15eea82b40aa`. The LaTeX SHA-256 is `0c79fb19ab0da368ec47245dd8507b6452450e6091eba60864fec376e2ac3e8e`.

Tranche 26 checked the Git archive of `51f8cb34373fa34d32e4effc3b5320ad903806cf` on nibbles on 2026-12-22. Master `0129199622` was already included. All 165 archived inputs matched the worktree. After waiting for the shared exclusive lock, the fresh build used two workers with asynchronous elaboration disabled. The paper was rendered twice under the same lock. The current table and build order below refer to tranche 26.

Tranche 25 verified the Lean inputs of `70d1a8ecbb142a5b9c7f2cbb8e79bc5ac908d296` on nibbles on 2026-12-22. Master `0129199622` was already included. The initial fresh build list covered the research proof and 150 family files. It reached the aggregate before Rank48 was on the build list. The resumed stage refreshed the archive, compiled Rank48, GridMoments, SlotArchive and WidthWords into the same fresh output directory, then compiled the aggregate and audit. All 157 scoped Lean inputs matched the final sources. The repository-wide import list lean/Mathproofs.lean was scanned separately. Both stages held the exclusive build lock.


Tranche 24 verified the Lean inputs of `100f1b3ad10ca7e0536d4750922771416aa579b0` on nibbles on 2026-12-22. The fresh archive started at `0f9330a258`. The aggregate caught a name collision between SlotSelection and ArchivedSieve. After renaming the new helper to winnerOrder, I replaced and rebuilt only SlotSelection before compiling the aggregate and audit and replaying the full family. All 154 inputs matched the corrected commit. Both stages held the shared build lock, with two workers and asynchronous elaboration disabled for compilation. SlotSelection contributed 78 declarations and SevenWords 52. The table below has been updated for tranche 25.

Tranche 23 verified the Lean sources of `613eb948eb1275249108c02b5dec897e8bd27bdb` on nibbles on 2026-12-22. All 152 archived inputs matched. The fresh build used two workers with asynchronous elaboration disabled. SevenProduct and CandidateIndex contributed 48 and 37 declarations respectively.

Tranche 22 verified the Lean inputs of `6e7c6b9db405c61e4567263841c5b22c86fca0b2` on nibbles on 2026-12-22. The fresh archive began at `11965e1121`. Before the affected files compiled, Singular and the audit were updated from `ad6e1214cf`, then WordBudget and the audit from `6e7c6b9db4`. All 150 inputs matched that last commit byte for byte. The family tree is `84fd810dc9d941be760cdee1d569501745dcd9f5` and the audit blob is `83c52d3eee9399316881c7e8c923c15daa23876f`. The build used two workers with asynchronous elaboration disabled. Singular contributes 34 declarations and WordBudget adds one theorem.

Tranche 21 verified `a449cebbfb3629b237444865376cbd9fbb54a4e5` on nibbles on 2026-12-22. The fresh archive at `bf8ed6daa0` compiled the research file, 143 family modules and aggregate with two workers and asynchronous elaboration disabled. The audit rejected its old 143-module expectation. After updating that check to require 144 and replacing only the audit source in the archive, all 149 inputs matched the new commit. The audit and replay resumed under the shared lock. The family tree is `4f2efa6611ee35eb1b3a0dc57009936b33055e3a` and the audit blob is `4638024aa011c795d7830f68e936e6fdb7f113fb`. The tranche 21 audit covered 144 modules, 6,226 declarations and 3,936 theorems.

Tranche 20 verified `7aaeeea9567672939000378317d11a8f295c63e3` on nibbles on 2026-12-22. All 148 archive inputs matched. The family tree is `2a4032067b8c034dd329ae13724af65b2111a5f5` and the audit blob is `51d080cf37e5d4796c5a0a839bbbb8959401764e`. The whole build used two workers with asynchronous elaboration disabled. The new module contributes 79 declarations including 40 theorems. Compared with the mixed settings of tranche 19, the old modules have 49 fewer theorem declarations in total. Every old theorem name absent from this run is a generated proof, simplification helper or match equation.

Tranche 19 verified `d83b4208d6c5eff1153d0b9eb8925ddd540746bd` on nibbles on 2026-12-22. All 147 archive inputs matched. The family tree is `63b25922cc99350142c7f681705e5793ae918223` and the audit blob is `6818f2cdaf901aca3796a6caeacefca9ea107bb4`. The fresh build stopped at module 80 on thread creation. It resumed at 80 in the same archive with two workers and asynchronous elaboration disabled. Both stages used the shared lock, trust zero and warnings as errors. The subsequent paper and record edits leave the checked inputs unchanged.

Tranche 18 verified the Git archive of `9efc2971f9c63f212e75d5e40f9818b7537fdcd6` on nibbles on 2026-12-22. All 146 archived inputs matched the commit byte for byte. The family tree is `379aa16e5a21c71d11315b4040012c7e1d1c91b5` and the audit blob is `029884cebed245331c2842ec7e05693b8f4a6263`. The fresh build and replay held the shared lock for 539 seconds. The table below records this run. Earlier runs follow for comparison.

I compiled the Git archive of `8cde346f4a9661906cd964fef7ef15882d0ce430` on nibbles on 2026-12-22 (Pacific time) with an empty project output directory; the later record commit changes no Lean source. All 146 archived files — the 144 Lean files (the lakefile, the 140 family modules, the aggregate, the audit and the preserved research source) and the toolchain and the manifest — are byte-identical to the commit, and the nine read-only package checkouts match the manifest and are clean. The subtree `lean/MathProofs/DyadicRank` is `4f0c98f46adad3a2c6c79db2f6366b1ccdaeae3b`. The entry point and audit blobs are `59521e1492da138f20401800343aa88067b330ee` and `9b28596f21af02b7dbde737c28ea3b2c6d700263`. The run waited twenty-six minutes for the shared build lock and then held it from 01:02:54 to 01:11:39, 525 seconds: at `--trust=0 -DwarningAsError=true`, the research source in 1 second, the 140 family modules in 266 seconds (at most 45 seconds for EightCorrection), the umbrella in 1 second and the audit in 4 seconds. The missing-module negative control failed as expected. `leanchecker -v MathProofs.DyadicRank` exited 0 in 251 seconds on one core, maximum resident set 5,288,660 kB, and its replay list of 141 names is exactly the 140 family modules and the aggregate. Free space was 142.7 GB before and 136.9 GB after, above the 100 GB floor. The audit of that build prints 1,057 explicit `#print axioms` results — 936 using all three standard axioms, 67 `propext` and `Quot.sound`, 43 `propext` alone and 11 using none — with three distinct standard axioms and no others, over 141 modules, 6,042 traversed declarations and 3,869 theorem declarations. The 144 Lean files of the diff against master have no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `@[csimp]`, `unsafe` or axiom declaration outside the axiom-printing commands.

I compiled the Git archive of `570a893fa992eb23b2262c6444df6e2acea6d529` on nibbles on 2026-12-20 (Pacific time) with an empty project output directory; the later proof-map and record commits change no Lean source. All 144 Lean files of the archive, the lakefile, the 140 family modules, the aggregate, the audit and the preserved research source, are byte-identical to the commit, and so are the toolchain and the manifest. The subtree `lean/MathProofs/DyadicRank` is `8ce5f81c944b5c6a5a977ea7a0a18e0818519bd4`. The entry point and audit blobs are `59521e1492da138f20401800343aa88067b330ee` and `756a5b67e3a5dab1b8889c7269906951ac0e64aa`. The check covers all family modules, the original research source and the audit. The repository-wide umbrella also imports unrelated libraries, which are outside this build.

I compiled the Git archive of `72eaf2f96dbe8a0333232ca9da6180c85a827f1b` on nibbles on 2026-12-20 (Pacific time) with an empty project output directory. The Lean source, the audit and the research source are those of commit `951e78a391`; the later proof-map commit changes no Lean source. All 144 Lean files of the archive, the lakefile, the 140 family modules, the aggregate, the audit and the preserved research source, are byte-identical to the commit. The subtree `lean/MathProofs/DyadicRank` is `930ec8b23fab1d78eb697ce130bf80fb9155953d`. The entry point and audit blobs are `59521e1492da138f20401800343aa88067b330ee` and `9a368367460f2955220a5cb2a53eac71c289667f`. The check covers all family modules, the original research source and the audit. The repository-wide umbrella also imports unrelated libraries, which are outside this build.

I compiled the Git archive of `f14d4958274f291a1c24e84e6389b931af71a905` on nibbles on 2026-12-19 (Pacific time) with an empty project output directory. The Lean source, the audit and the research source are those of commit `f14d495827`; the later record commit changes no Lean source. All 144 Lean files of the archive, the lakefile, the 140 family modules, the aggregate, the audit and the preserved research source, are byte-identical to the commit. The subtree `lean/MathProofs/DyadicRank` is `271665b1eff535576f90efdf023d37064650b0c0`. The entry point and audit blobs are `78edd83a4347dbe3a71351b4038b5c719f363f82` and `46fd36ed014b30aaa0004755d4b42a5b032a8d80`. The check covers all family modules, the original research source and the audit. The repository-wide umbrella also imports unrelated libraries, which are outside this build.

I compiled the Git archive of `d50dd7e33c471a84abbb70fa1429a2bc1961b017` on nibbles on 2026-12-19 (Pacific time) with an empty project output directory. The Lean source, the audit and the research source are those of commit `d50dd7e33c`; the later commits change no Lean source. All 142 Lean files of the archive, the 139 family modules, the aggregate, the audit and the preserved research source, are byte-identical to the commit. The subtree `lean/MathProofs/DyadicRank` is `b6cfd8ab5bbcaae01597f3f1293f64b96bad0132`. The entry point and audit blobs are `af5e35e65cad62a698e10aadd1e127dcc26bf266` and `8524e646fdfa8e057164492afaa1c8c41b982077`. The check covers all family modules, the original research source and the audit. The repository-wide umbrella also imports unrelated libraries, which are outside this build.

I compiled the Git archive of `d37f99f8b92ef0e33fe2d1d918d8424809fe2817` on nibbles on 2026-12-17 (Pacific time) with an empty project output directory. The Lean source, the audit and the research source are those of commit `d37f99f8b9`; the later commits change no Lean source. The subtree `lean/MathProofs/DyadicRank` is `f07b85e23d6aa7978b13a25f0f54098bac5592c2`. The entry point and audit blobs are `22270548aa3c9e984175e5da66c85d332349eefa` and `0323f86b2b58c3347a89587bfd7a6c997c9a9f43`. The check covers all family modules, the original research source and the audit. The repository-wide umbrella also imports unrelated libraries, which are outside this build.

I compiled the Git archive of `2822ef3bf8755f1878f6605af1f58130ffe17e8a` on nibbles on 2026-12-17 (Pacific time) with an empty project output directory. The Lean source, the audit and the research source are those of commit `23733aee01`; the two later commits change no Lean source, and neither does the record commit. The subtree `lean/MathProofs/DyadicRank` is `fbfd44173a1aef9f0c64a7b52633405398cc2522`. The entry point and audit blobs are `d47612168c4fde48e4864b38f27107065e558c4e` and `f4b6f6b7fd840ed753c1ea723f50c36197d14aa3`. The check covers all family modules, the original research source and the audit. The repository-wide umbrella also imports unrelated libraries, which are outside this build.

I compiled the Git archive of `19b7e50db01d5c10b5bc3c4fc4486968cd70c11e` on nibbles on 2026-12-17 (Pacific time) with an empty project output directory. The documentation commit leaves these inputs unchanged. The subtree `lean/MathProofs/DyadicRank` is `1f017cfd728a84fee77bfc16c9cb02040351c13a`. The entry point and audit blobs are `1ed571fce89eb699395fb50eebbb09193106fbcd` and `a97300cd51828cc0bcbbce4f46f6d88d61f44239`. The check covers all family modules, the original research source and the audit. The repository-wide umbrella also imports unrelated libraries, which are outside this build.

I compiled the Git archive of `c5b1f06e5149f69043d58f908a51151139404426` on nibbles on 2026-12-16 (Pacific time) with an empty project output directory. The documentation commit leaves these inputs unchanged. The subtree `lean/MathProofs/DyadicRank` is `f899be685afb5fabdde8bf6b871f0897fac96804`. The entry point and audit blobs are `cacfed44ac57d4d2059c86b1236a50b7fb6cd01b` and `66bad96eee03d15295098c476b09f24a957208a1`. The check covers all family modules, the original research source and the audit. The repository-wide umbrella also imports unrelated libraries, which are outside this build.

I compiled the Git archive of `5814485b2c8e12aa5257a8360fbfd56277ad0f93` on nibbles on 2026-12-16 (Pacific time) with an empty project output directory. The documentation commit leaves these inputs unchanged. The subtree `lean/MathProofs/DyadicRank` is `a94028019c766d7f8873aae397ab2d3c7ac46e37`. The entry point and audit blobs are `75043b53da752634b5893303ec124679e3533be2` and `4766085dde722546327fa699eecd3b264f88983f`. The check covers all family modules, the original research source and the audit. The repository-wide umbrella also imports unrelated libraries, which are outside this build.

### Tranche 26 evidence at the previous head

| Check | Result |
|---|---|
| Pins | Elan Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine read-only package checkouts matched the manifest and had no tracked differences. Their compiled libraries were read in place from the package checkouts of another worktree. |
| Source scan | All 163 Lean files in the PR diff against master `0129199622de0fe1223425348c5cbc4f51086f3b`, including the audit, umbrella and preserved research proof. No proof placeholders or native decision shortcuts found. A scan of those files for `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `@[csimp]`, `unsafe` and `axiom` outside the axiom-printing commands had no hits. |
| Fresh compilation | The research source, 159 family modules, aggregate and audit passed in a fresh output directory with `--trust=0 -DwarningAsError=true`. |
| Dependency audit | 1,151 explicit axiom reports, plus one in the research source. Of the 1,151, 1,028 use all three standard axioms, 69 use `propext` and `Quot.sound`, 43 use only `propext` and 11 use none. The traversal found 160 modules, 6,954 declarations and 4,380 theorems. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. |
| Kernel replay | The missing-module negative control failed as expected. `leanchecker -v MathProofs.DyadicRank` exited 0 in 304 seconds on one core with 4,533,084 kB maximum RSS. Its replay list matched all 160 expected names exactly. |
| Paper | 42 letter pages, 243,659 bytes. Both clean renders under the lock matched the committed PDF byte for byte. All three passed libqpdf checks. All 21 fonts are embedded. No overfull or underfull boxes. The new page 42 was visually checked. |
| Paper SHA-256 | `57bd7bf00681258076438b20c53e11e83851dd7472ad49ea6145e2ae26baf3d8` |
| LaTeX SHA-256 | `2e77c5a53390f4782320ab5c8ac119b5cb30e4b0f6f295c447deb05613a929d6` |

The [paper instructions](preprints/dyadic-rank/README.md) reproduce the PDF. Builds used the shared exclusive lock and a 100 GiB free-space floor. The following serial order includes all family sources through tranche 110. For the bounded driver and serial kernel replay used in tranche 112, follow the [current recipe](#tranche-112-kernel-replay). The commands use the nibbles cap and require a worker with sufficient memory for it under local rules. To reproduce the family check, let `S` be an empty absolute scratch directory and `PKGS` a directory holding the nine verified package checkouts at the pinned revisions, with their compiled libraries. Run from the repository root.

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
export LEAN_NUM_THREADS=1 LEAN_PATH="$out"
for lib in "$PKGS"/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$lib"
done
exec 9> "$S/build.lock"
flock -x 9
disk_ok() { test "$(df -B1 --output=avail . | tail -1)" -ge 107374182400; }
check_lean() { disk_ok && lean -M24576 -DElab.async=false --trust=0 -DwarningAsError=true "$@"; }
check_lean ../research/c4-hereditary-dyadic-rank/TaggedBlock.lean
for f in MathProofs/DyadicRank/{TaggedBlock,Fourth,Cuts,Discovery,Contraction,Layout,Apply,Paths,Bicliques,Copies,Cycles,Schedule,Tiles,SmallPrimes,Reconstruction,Gram,Profiles,Enumeration,Raw,Bits,Orbits,Networks,Binary,RowScan,ModularRank,Sparse,MergeTree,Projection,ProjectionCost,Hierarchy,Product,ProductCost,FromLists,Routing,Weighted,Moments,StoredCount,MomentCost,Traversal,LeafTally,Denominators,IntegerCount,Budget,KeyTrie,Bucket,RouteBlock,RouteTree,Access,RouteBudget,SieveTree,SieveExact,SieveBudget,EdgeCopies,WordField,WordRank,WordBasis,WordPlan,WordRoute,WordProduct,Wide,TileController,TileLengths,TileGrid,WordSum,RadixStep,Radix,WordInverse,WordAdjugate,Singular,WordProjection,WordProbes,Division,Normalize,Accumulator,ReverseStack,StoredDual,FourWalks,Correction,CycleKernel,SixCorrection,SevenCorrection,QuotientHom,EightCorrection,Cutoff,Pruning,Arena,PathCopy,Resident,RowWriter,PanelWriter,Directory,Readers,Assembly,ImageCount,Packing,Batches,ArenaCost,WordVisit,SieveRadius,SieveField,LateCRT,StreamCRT,ImageSolve,WordLeaves,Composite,PrimeFlags,SieveWrites,PrimePrefix,StrikeWord,Screen,Certified,RemainderTree,BatchScreen,FlatWords,Ballot,CandidateArray,Payload,CachedPanel,SignedArray,Coefficient,CachedStrip,FactorTree,ReadTree,BoardSpace,ForestSpace,SelectionCost,Archive,ArchivedPaths,ArchivedSieve,ExclusionTree,TreeLayout,ExclusionTraffic,Transform,FermatWords,FermatMul,FermatRec,FermatProducts,Reciprocal,FermatRemainders,FermatFrames,NewtonFrames,FermatFramed,WordStrips,WordBudget,SevenProduct,CandidateIndex,SlotSelection,SevenWords,SchurWords,UniformTable,Rank48,RankSetup,GridMoments,SlotArchive,WidthWords,SlotSieve,FastSchur,RankCertificate,PivotGuard,Quadrants,Original,CountPivots,PanelDet,PanelVote,PanelOrder,PanelLedger,PanelEngine,PanelSlots,GramRadius,PanelTraffic,PanelSchedule,PanelDivisor,PanelFeed,PanelBound,PanelArchive,PanelSolve,PanelInject,PanelProduct,PanelBlock,PanelRates,PanelSelection,PanelBuild,PanelPipeline,PanelLeaves,PanelOpen,PanelResident,PanelInputs,PanelMeasured,MomentGrid,MomentBlocks,MomentRates,MomentVisit,MomentControl,MomentTraffic,MomentLeaves,MomentQuery,PanelTiled,DeferredBlock,DeferredTree,DeferredFeed,DeferredOpen,DeferredLayout,DeferredSpace,DeferredStream,DeferredQuery,CountCursor,CountWriter,CountView,ScreenedInverse,ProjectionMoves,ProjectionRate,SharedSquare,SharedInverse,SharedGrid,SharedProjection,BufferStack,StackChecks,ProjectionFrames,StackProgram,StackSurvey,ProjectionControl,ProjectionCursor,DirectSlice,DirectTree,ProjectionTree,ProjectionSurvey,CountCapacity,CountSizing,SquareMemory,SquareJobs,TensorRam,CropRam,GridRam,GridOutput,SquareLine,InverseBlocks,InverseFrame,InverseRam,ProjectionRam,ProjectionWrite,ProjectionPass,ProjectionRead,ProjectionAnswers,RamOpening,ProjectionReserve,RadixWorkspace,PrimeTape,PrimeLoop,PrimeController,PrimeRegisters,PrimeResume,PrimeWidths,PrimeImage,PrimeOverlay,OverlayRun,OverlaySpace,OverlayTraffic,Barrel,OverlayPorts,OverlayWriter,OverlayTick,OverlayLoop,WorkspaceInit,ProjectionReuse,RamRate,DirectStream,PrimeSpace,OverlayRate,LiveSolver,OverlaySolver,RoutedSolver,DirectQuery,PrimeShift,ShiftWires,ShiftWriter,ShiftDrain,ShiftCuts,ShiftRate,ShiftSolver,PinnedRoles,ShiftProfiles,ProfileSupport,JointBank,JointDigit,JointWires,JointRadix,JointRecovery,JointOpening,JointSolver,JointProfiles,JointSupport,ProfileGuard,ProfileSymmetry,ProfileCross,ProfileClasses,ProfileKeys,ProfileSolve,ProfileOutput,Formula,FormulaSum,CollisionFormula,PairFormula,PairBounds,PairProfiles,TapeWords,TapeSweep,PairWords,PairRecovery,PairOutput,SegmentAdjoints,TapeRegisters,FrameLayout,TapeFrames,TapeLoops,SegmentRun,SegmentSum,SegmentBounds,SegmentFeed,SegmentRecovery,PairAlphabet,TapeProgram,ProgramWriter,ProgramReader,ProgramSweep,ProgramFeed,ProgramSizing,ProgramStorage,ProgramLayout,ProgramRecovery,WalkRows,WalkBuckets,WalkSelect,WalkSchedule,WalkCost,FormulaOrder,WalkFormula,WalkLayout,WalkSweep,WalkRecovery,TemplateShape,TemplateBuffer,TemplateCode,TemplateSize,TemplateSurvey,TemplateWriter,TemplateSweep,TemplateTraffic,TemplatePorts,TemplateRecovery,PackedLayout,PackedImages,PackedMeter,PackedWriter,PackedStore,PackedRange,PackedCode,PackedCursor,PackedSweep,PackedBounds,PackedRecovery,PackedComparison,LinkedWords,LinkedHeads,LinkedGather,LinkedCounter,LinkedDrain,LinkedRow,LinkedSpace,LinkedRates,LinkedCounts,LinkedStream,LinkedRecovery,NeighborCursor,NeighborStamp,NeighborInput,NeighborDirectory,NeighborBuild,NeighborRead,NeighborSweep,NeighborRates,NeighborLoad,NeighborSpace,NeighborRecovery,ForwardInput,ForwardCounts,ForwardRates,ForwardPeak,ForwardLoad,ForwardSize,ForwardEmpty,ForwardRecovery,ForwardOutput,ForwardPrefix,ForwardSpace,GrowthCopy,GrowthLedger,GrowthBlock,GrowthInput,GrowthIndex,GrowthRead,GrowthRates,GrowthCounts,GrowthSpace,GrowthRecovery,GrowthOutput,ScratchSpan,ScratchSurvey,ScratchTraffic,ScratchBuffer,ScratchRow,ScratchGather,ScratchDrain,ScratchSweep,ScratchReserve,ScratchSpace,ScratchRates,ScratchRecovery,ScratchOutput,DestinationBuffer,DestinationImages,DestinationWriter,DestinationDrain,DestinationStep,DestinationSweep,DestinationRead,DestinationRates,DestinationCost,DestinationPrefix,DestinationSpace,DestinationLoad,DestinationRecovery,DestinationOutput,ReservationCount,ReservationGuard,ReservationBuffer,ReservationWriter,ReservationReplay,ReservationRates,ReservationSpace,ReservationLoad,ReservationRead,ReservationFresh,ReservationFinish,ReservationRecovery,ReservationOutput,ReservationComparison,PoolClaim,PoolWindow,PoolWriter,PoolLease,PoolScope,PoolDemand,PoolProgram,PoolSpace,PoolFinish,PoolRecovery,PoolNested,PoolOutput,PoolComparison,BitmapSearch,BitmapOccupancy,BitmapPaint,BitmapLedger,BitmapTable,BitmapRelease,BitmapPlacement,BitmapInstall,BitmapResident,BitmapLoad,BitmapRates,BitmapRecovery,BitmapTrace,BitmapBound,BitmapReturn,BitmapOutput,BitmapGaps,BitmapCapacity,BitmapSharp,BitmapPlan,BitmapFill,BitmapProvision,BitmapSelect,BitmapSelectFee,BitmapAllocate,BitmapSequence,BitmapIntervalFee,BitmapService,BitmapUniversal,BitmapBatch,BitmapDense,PageLocal,PageStack,PageArray,PageInit,PageOpen,PageClose,PageTrace,PageWords,PageTicket,PageImage,PageStore,PageBoot,PageActions,PageRun,PageReply,PageOutput,PageOccupancy,SlabBits,SlabWindow,SlabRows,SlabLayout,SlabBoot,SlabEdit,SlabActions,SlabRun,SlabReturn,SlabNested,SlabSetupFee,SlabClaimFee,SlabDropFee,SlabSession,SlabOutput,SlabSupply,ElasticBits,ElasticScan,ElasticGrow,ElasticWrite,ElasticDrop,ElasticLive,ElasticTrace,ElasticProbes,ElasticClaim,ElasticOutput,ElasticDirectory,ElasticMixed,ElasticSpace,ElasticService,ElasticHistory,CompactMove,CompactShift,CompactLayout,CompactBoot,CompactEdit,CompactScan,CompactSplice,CompactOpen,CompactClose,CompactInsert,CompactRead,CompactActions,CompactTrace,CompactClaim,CompactOutput,CompactDemand,CompactSimulate,CompactSize,CompactCursor,CompactGuard,MomentScaleControl,MomentScalePath,MomentScaleLeaf,MomentScaleQuery,MomentScaleField,MomentScaleOpening,MomentScaleBudget,MomentScaleSigned,MomentScalePins,MomentScaleProfile,FlatSlice,FlatMove,FlatImage,FlatClear,FlatReserveAdd,FlatReserve,FlatReserveWidth,FlatBoot,FlatErase,FlatScan,FlatEdit,FlatInsert,FlatRetire,FlatRead,FlatTrace,FlatLaunch,FlatBill,FlatBound,FlatClaim,FlatSend,FlatOutput,FlatFresh,FlatService,FlatReserveRelease,FlatReserveNest,FlatReserveWalk,FlatReserveFind,FlatReserveSearch,FlatReserveGate,MomentFastRows,MomentFastSieve,MomentFastQuery,MomentFastPanel,MomentFastVote,MomentFastTree,MomentFastBank,MomentFastSave,MomentFastProduct,MomentFastSpace,MomentFastHost,MomentFastTable,MomentFastScreen,MomentFastRepeat,MomentFastBudget,MomentFastSigned,MomentFastPins,MomentFastProfile,FlatSupplyBlock,FlatSupplyReach,FlatSupplySpace,FlatSupplyRate,FlatSupplyDelta,FlatSupplyZero,FlatSupplyOpen,FlatSupplyTrace,FlatSupplyPlan,FlatSupplyReuse,FlatSupplyLease,FlatSupplyNested,FlatRelocateCells,FlatRelocateTable,FlatRelocateBits,FlatRelocateSlice,FlatRelocateRead,FlatRelocate,FlatRelocateRetry,FlatRelocateGate,FlatRelocateGuard,FlatSupplyMigrate,FlatSupplyMove,FlatSupplyPrice,FlatSupplyHold,FlatSupplyIssue,FlatSupplyResume,FlatSupplyService,FlatOnlineLayout,FlatOnlineAdapt,FlatOnlinePut,FlatOnlineStep,FlatOnlineRun,FlatOnlinePrice,FlatOnlineBound,FlatOnlineHistory,FlatOnlineHeld,FlatOnlineFirst,FlatOnlineService,MomentPinFees,MomentPinRates,MomentPinDegree,MomentPinMask,MomentPinGate,MomentPinRestore,MomentPinCover,MomentPinCount,MomentPinBump,MomentPinHistogram,MomentPinSurvey,MomentPinSolve,MomentPinOutput,MomentPinBudget,MomentPinSaving,MomentWidthBasic,MomentWidthArena,MomentWidthAddress,MomentWidthTable,MomentWidthMass,MomentWidthScreen,MomentWidthRecovery,MomentWidthAux,MomentWidthBank,MomentWidthVote,MomentWidthOdd,MomentWidthBoard,MomentWidthSave,MomentWidthHost,MomentWidthPrepare,MomentWidthTraffic,MomentWidthLive,MomentWidthPrime,MomentWidthWalk,MomentWidthLeaf,MomentWidthField,MomentWidthBudget,MomentWidthSigned,MomentWidthTransport,MomentWidthPins,MomentWidthSurvey,MomentWidthOutput,FlatInPlaceCell,FlatInPlaceTable,FlatInPlaceView,FlatInPlaceImage,FlatInPlaceMove,FlatInPlaceExtend,FlatInPlaceAdapt,FlatInPlacePut,FlatInPlaceStep,FlatInPlaceEdit,FlatInPlaceRun,FlatInPlaceHistory,FlatInPlaceGuard,FlatInPlaceFixed,FlatInPlaceCapacity,FlatInPlacePort,FlatInPlaceMeter,FlatInPlaceCircuit,FlatInPlaceTraffic,FlatInPlaceHeld,FlatInPlaceFirst,FlatInPlaceService,MomentOrbitSymmetry,MomentOrbitTable,MomentOrbitMinimum,MomentOrbitPins,MomentOrbitCount,MomentOrbitCheck,MomentOrbitPositive,MomentOrbitBill,MomentOrbitSurvey,MomentOrbitSolve,MomentOrbitOutput,MomentOrbitBound,MomentOrbitTransitive,MomentOrbitConstant,MomentOrbitSingle,MomentOrbitSingleBound,MomentOrbitVerifyGate,MomentOrbitVerifyCycle,MomentOrbitVerifyTest,MomentOrbitVerifyOutput,FlatSpoolHead,FlatSpoolGrow,FlatSpoolWord,FlatSpoolMove,FlatSpoolSpread,FlatSpoolAdapt,FlatSpoolScan,FlatSpoolShift,FlatSpoolInsert,FlatSpoolPut,FlatSpoolRelease,FlatSpoolStep,FlatSpoolRun,FlatSpoolGuard,FlatSpoolCap,FlatSpoolRead,FlatSpoolClose,FlatSpoolFinite,FlatSpoolResume,FlatSpoolService,FlatSpoolWidth,MomentTailAffine,MomentTailWidth,MomentTailJoint,MomentTailRate,MomentTailBase,MomentTailMixed,MomentTailWindow,MomentTailRows,MomentTailRemainder,MomentTailCharge,MomentTailMaximum,MomentTailOutput,MomentTailSharp,MomentTailUniversal,FlatCappedSplit,FlatCappedFirst,FlatCappedReject,FlatCappedBoundary,FlatCappedStop,FlatCappedPrefix,FlatCappedHead,FlatCappedHold,FlatCappedRead,FlatCappedResume,FlatCappedService,MomentPruneSupport,MomentPruneFilter,MomentPrunePreserve,MomentPruneEnvelope,MomentPruneCounts,MomentPruneScan,MomentPrunePass,MomentPruneCharge,MomentPruneOutput,MomentTwinRoles,MomentTwinMask,MomentTwinValue,MomentTwinDimensions,MomentTwinSweep,MomentTwinFeed,MomentTwinOutput,MomentTwinGate,MomentTwinDiagonal,MomentTwinRate,MomentTwinCharge,MomentTwinSurvey,MomentTwinChoice,MomentTwinRank,MomentTwinCode,MomentTwinTrie,MomentTwinLabels,MomentTwinTransposeKey,MomentTwinTransposeRows,MomentTwinTranspose,MomentTwinNameCost,MomentTwinCanonical,MomentTwinMinimum,MomentTwinAuto,MomentTwinComplete,MomentTwinPolarity,MomentTwinJoint,MomentTwinClasses,FlatBiasGuard,FlatBiasStep,FlatBiasBoundary,FlatBiasColumns,FlatBiasPrefix,FlatBiasExact,FlatBiasWidth,FlatBiasFirst,FlatBiasReceipt,FlatBiasService,MomentTwinPartners,MomentTwinSymmetric,MomentTwinOptimal,MomentTwinWindow,MomentTwinMixed,MomentTwinMixedRank,MomentTwinAffine,MomentTwinCoefficients,MomentTwinBits,FlatGaugeCounter,FlatGaugeScan,FlatGaugeLimit,FlatGaugeMeasure,FlatGaugeScout,FlatGaugeRun,FlatGaugeEarly,FlatGaugePrefix,FlatGaugeWindow,FlatGaugeDelivery,FlatGaugeService,MomentTag,MomentTagCost,MomentTagTree,MomentSingleLayout,MomentSingleRun,MomentSingleFeed,MomentSingleOutput,MomentSinglePrice,MomentSingleBits,MomentShoreSites,MomentShoreReports,MomentShoreAllowance,MomentShoreTrim,MomentShoreSplice,MomentShoreFibers,MomentShoreTip,MomentShoreFormula,MomentShoreRoles,MomentShoreBranch,MomentShoreSize,MomentShoreProgram,MomentShoreDigits,MomentShoreBits,MomentLevelAddress,MomentLevelAddressCompare,MomentLevelAddressCover,MomentLevelSheet,MomentLevelAtlas,MomentLevelTraffic,MomentLevelAddressCount,MomentLevelAddressWrite,MomentLevelAddressRead,MomentLevelAddressTable,MomentLevelLocal,MomentLevelBuild,MomentLevelPass,MomentLevelOutput,FlatSurveyTick,FlatSurveyWalk,FlatSurveyReach,FlatSurveyCapacity,FlatSurveyPort,FlatSurveyPrice,FlatSurveyRun,FlatSurveyService,MomentEmitPeak,MomentEmitSpace,MomentEmitSweep,MomentEmitFeed,MomentEmitRecovery,MomentEmitDraft,MomentEmitOutput,MomentEmitRun,MomentEmitLevel,MomentEmitDirectory,MomentEmitSource,MomentEmitTight,MomentKeyBook,MomentKeyLevels,MomentKeyPalette,MomentKeyPlan,MomentKeyTuples,MomentKeyStack,MomentKeyList,MomentKeyChoices,MomentKeyDraw,MomentKeyCompare,MomentKeyCorrect,MomentKeyEvents,MomentKeyProgram,MomentEmitKey,MomentKeyPrice,MomentTraceVC,MomentTraceCuts,MomentTraceCap,MomentTraceSlates,MomentTraceBranch,MomentTraceSize,MomentTraceProgram,MomentTracePower,MomentKeyOutput,MomentTraceCover,MomentTraceEmit,MomentTraceExamples,MomentTraceOutput,MomentTraceWriters,MomentWireCode,MomentWireBlock,MomentWirePass,MomentWireFrame,MomentWireImage,MomentWireExchange,MomentWireFeed,MomentWireRecover,MomentWireOutput,MomentWireServe,MomentWireGate,MomentWirePrice,MomentWireRun,MomentObstructionRoot,MomentObstructionPairs,MomentObstructionRank,MomentObstructionCost,MomentObstructionGap,MomentLocalMass,MomentLocalStep,MomentLocalBranch,MomentLocalSize,MomentLocalWidth,MomentLocalProgram,MomentLocalRank,MomentLocalLinear,MomentLocalTapes,MomentLocalPrice,MomentLocalOutput,MomentLocalBand,MomentLocalVolume,MomentLocalFilter,MomentLocalDelivery,MomentLocalEmpty,MomentLocalMatching,MomentDensePairs,MomentDenseRows,MomentDenseKeep,MomentDenseCost,MomentDenseGap,MomentReuseTail,MomentReuseFeed,MomentReuseStage,MomentReuseServe,MomentReuseGate,MomentReuseRun,MomentReuseRank,MomentFloorSlates,MomentFloorPair,MomentFloorSize,MomentFloorGate,MomentTransferRows,MomentTransferRank,MomentTransferMass,MomentChoiceClamp,MomentChoiceTable,MomentChoiceWidth,MomentChoiceSurvey,MomentChoiceWalk,MomentChoiceKey,MomentChoiceRates,MomentChoiceBranch,MomentChoiceFront,MomentChoiceRun,MomentChoiceSpace,MomentChoiceRank,MomentChoiceOutput,MomentChoiceDense,MomentFusionPlan,MomentFusionPort,MomentFusionPrice,MomentFusionRun,MomentFusionRank,MomentFusionScale,MomentFusionGap,MomentPostRow,MomentPostSlot,MomentPostTree,MomentPostVisit,MomentPostProof,MomentPostSurvey,MomentPostOverlay,MomentRediscoverPlan,MomentRediscoverPrice,MomentRediscoverPort,MomentRediscoverSelect,MomentRediscoverSolve,MomentRediscoverGate,MomentRediscoverRun,MomentRediscoverRows,MomentRediscoverPool,MomentRediscoverPower,MomentRediscoverCut,MomentRediscoverBlocks,MomentRediscoverMinor,MomentRediscoverRank,MomentRediscoverBypass,MomentRediscoverGap,MomentDomain,MomentResidentRow,MomentResidentTree,MomentTicket,MomentDomainValue,MomentResidentPair,MomentTicketVolume,MomentDomainSweep,MomentResidentVisit,MomentTicketList,MomentTicketMeter,MomentTicketRank,MomentDomainFeed,MomentResidentProof,MomentTicketMixed,MomentTicketSlot,MomentDomainOutput,MomentResidentSurvey,MomentTicketCollect,MomentTicketExtension,MomentDomainCharge,MomentResidentOverlay,MomentTicketPath,MomentDomainIndex,MomentResidentGate,MomentDomainPort,MomentResidentRun,MomentFivePlan,MomentFiveSolve,MomentFivePrice,MomentFiveGate,MomentFiveRun,MomentFiveRank,MomentFiveBlocks,MomentFiveDyadic,MomentFiveFloor,MomentFiveGap,MomentIsland,MomentShelterTag,MomentSpliceBits,MomentIslandFilter,MomentIslandFilterMixed,MomentIslandPin,MomentIslandRank,MomentIslandRows,MomentShelterCuts,MomentSpliceStream,MomentIslandRoot,MomentShelterMass,MomentSpliceRead,MomentShelterHalfPart,MomentShelterUnits,MomentSplicePin,MomentSpliceStored,MomentDuo,MomentDuoPair,MomentDuoGate,MomentDuoRoute,MomentShelterHalf,MomentDuoRun,MomentDuoBlocks,MomentDuoRestrict,MomentDuoIssues,MomentDuoKeep,MomentDuoRank,MomentDuoCompare,MomentDuoStair,MomentDuoHalf,MomentDuoGap,MomentDuoOrder,MomentDuoPrefix,MomentDuoAdd,MomentDuoBudget,MomentPeel,MomentPeelClosed,MomentPeelMaximum,MomentPeelRank,MomentPeelRankCounts,MomentPeelPanel,MomentPeelBit,MomentPeelScan,MomentPeelLive,MomentPeelGate,MomentPeelRoute,MomentPeelStart,MomentPeelPrice,MomentPeelRun,MomentPeelMin,MomentPeelCompare,MomentPeelRepeat,MomentPeelObstruction,MomentPeelFixed,MomentPeelCover,MomentPeelBound,MomentPeelQuota,MomentPeelQuarters,MomentPeelStair,MomentPeelGap,MomentLink,MomentLinkPotential,MomentLinkStep,MomentLinkRun,MomentLinkChain,MomentLinkBank,MomentLinkStore,MomentLinkImage,MomentLinkSend,MomentScatter,MomentScatterRun,MomentScoutScore,MomentScoutRead,MomentTrial,MomentTrialBest,MomentTrialPass,MomentTrialRead,MomentTrialLoop,MomentDensity,MomentDensityCount,MomentDensityWord,MomentDensityPanel,MomentDensitySelect,MomentDensityGate,MomentDensityRoute,MomentDensityPrice,MomentDensityRun,MomentDensityRows,MomentDensityBound,MomentDensityOptimal,MomentDensityRank,MomentDensityLocal,MomentDensityParts,MomentDensityThree,MomentDensityHub,MomentDensityGap,MomentPackedField,MomentPackedLayout,MomentPackedBoot,MomentPackedTrail,MomentPackedPatch,MomentPackedVisit,MomentPackedScan,MomentPackedSum,MomentPackedTable,MomentPackedSpace,MomentPackedFrame,MomentPackedSurvey,MomentPackedLoop,MomentPackedPrice,MomentPackedSelect,MomentPackedRun,MomentDensityAveragePivot,MomentDensityAverageCommon,MomentDensityAverage,MomentDensityAverageTail,MomentDensityAverageRound,MomentDensityAverageUnits,MomentDensityAverageRank,MomentPackedRank,MomentJoint,MomentJointSum,MomentJointSumStream,MomentJointSumRead,MomentJointPath,MomentJointPin,MomentJointSumRadius,MomentJointSumPin,MomentJointSumStored,MomentJointPair,MomentJointFind,MomentJointFindSide,MomentJointCount,MomentJointFindRows,MomentJointBound,MomentJointStair,MomentJointFindThreshold,MomentJointBid,MomentJointSurvey,MomentJointSelect,MomentJointRoute,MomentJointPrice,MomentJointRun,MomentJointAuto,MomentJointRank,MomentJointCost,MomentJointLimit,MomentJointGap,MomentPackedAddrCursor,MomentPackedAddrBits,MomentPackedAddrField,MomentPackedAddrBill,MomentPackedAddrBoot,MomentPackedAddrTrail,MomentPackedAddrVisit,MomentPackedAddrScan,MomentPackedAddrScatter,MomentPackedAddrTable,MomentPackedAddrFlags,MomentPackedAddrLoop,MomentPackedAddrRun,MomentPackedAddrOnce,MomentSep,MomentSepPaths,MomentSepMask,MomentSepSplit,MomentSepWords,MomentSepStore,MomentSepPair,MomentSepCounter,MomentSepWriter,MomentSepSeven,MomentSepLedger,MomentSepPoll,MomentSepWidth,MomentSepBid,MomentSepSearch,MomentSepRun,MomentSepPrice,MomentSepAuto,MomentSepCost,MomentSepCostSide,MomentSepCostLabels,MomentSepCostRows,MomentSepCostRestore,MomentSepCostGlobal,MomentSepCostBlocks,MomentSepRank,MomentSepGroups,MomentSepBound,MomentSepQuota,MomentSepScale,MomentSepStair,MomentSepGap,MomentSepRoute,MomentSepDispatch,MomentSepCover,MomentSepPremium,MomentSepMarks,MomentSepDistinct,MomentSepRow,MomentSepSweep,MomentSepHits,MomentSepFeed,MomentStreamStamp,MomentStreamTouch,MomentStreamInput,MomentStreamRow,MomentStreamFlags,MomentStreamSweep,MomentStreamFold,MomentStreamBoot,MomentStreamScan,MomentStreamImage,MomentStreamRoute,MomentStreamPrice,StoredJetSieve,StoredJetPairs,StoredJetLeaf,StoredJetPins,StoredJetCost,StoredJetScale,StoredJetTape,StoredJetWords,StoredJetScreen,StoredJetRecovery,StoredJetReference,StoredDagKeys,StoredDagEmit,StoredDagInvariant,StoredDagCompile,StoredDagBudget,StoredDagIntersections,StoredDagProfile,StoredDagLocal,StoredDagSimple,StoredDagLower,StoredDagBipartite,StoredDagGap,StoredRamLoad,StoredRamStack,StoredRamSite,StoredRamFeed,StoredRamRecovery,StoredRamBound,StoredRamRank,StoredRamDirect,StoredRamAffine,StoredRamAllowance,StoredRamQuota,StoredBatchRecord,StoredBatchLoad,StoredBatchAccess,StoredBatchAffine,StoredBatchPlay,StoredBatchDrain,StoredBatchExecute,StoredBatchFeed,StoredBatchRecovery,StoredBatchRank,StoredBatchSpace,StoredBatchRound,StoredBatchProfile,StoredBatchPrice,StoredCutCost,StoredDigit,StoredCutPool,StoredCutStrip,StoredCutDegree,StoredCutWalk,StoredCutHost,StoredCutInherit,StoredCutStock,StoredCutExpand,StoredCutDirectCoords,StoredCutDirect,StoredCutRect,StoredCutTree,StoredCutVolume,StoredCutLoad,StoredCutSieve,StoredCutPolynomial,StoredCutProgram,StoredCutBudget,StoredCutProfile,StoredCutScale,StoredCutCoarse,StoredFastPower,StoredFastGridPad,StoredFastSquareTensor,StoredFastSquareBlock,StoredFastSquareStock,StoredFastSquareFee,StoredFastSquare,StoredFastGridTile,StoredFastGridBlocks,StoredFastGrid,StoredFastTile,StoredFastMomentStock,StoredFastMomentTable,StoredFastMoment,StoredFastRect,StoredFastTree,StoredFastFieldScan,StoredFastField,StoredPivotColumn,StoredPivotScan,StoredPivotBasis,StoredPivotTree,StoredPivotReplay,StoredPivotInterpolate,StoredPivotFactor,StoredPivotField,StoredFastVisit,StoredFastBudget,StoredFastLiteral,StoredFastProgram,StoredFastScreen,StoredFastProfile,StoredFastAffine,StoredFastRank,StoredFastDirect,StoredFastSigned,StoredFastOutput,StoredPivotCharge,StoredPivotBatch,StoredPivotBudget,StoredPivotHost,StoredPivotQuota,StoredPivotRounds,StoredSynthReverse,StoredSynthEmit,StoredSynthTarget,StoredSynthPoints,StoredSynthAlphabet,StoredSynthProbe,StoredSynthDepth,StoredSynthTable,StoredSynthRound,StoredSynthSearch,StoredSynthWinner,StoredSynthGenerate,StoredSynthFit,StoredSynthCap,StoredSynthDispatch,StoredStageStream,StoredStagePrefix,StoredStageLoad,StoredStagePrice,StoredFileImage,StoredFileSeed,StoredFileIssue,StoredFileRise,StoredFileBump,StoredFilePop,StoredFileLower,StoredFileExecute,StoredStageExecute,StoredFileSpace,StoredFileFeed,StoredStageFeed,StoredBiasWord,StoredBiasFrame,StoredBiasRun,StoredBiasRole,StoredBiasIndex,StoredBiasStore,StoredBiasDelivery,StoredBiasOdd,StoredFilePrice,StoredBiasWrite,StoredStageWrite,StoredSynthWrite,StoredSynthPrice,StoredSynthCount,StoredBiasAddress,StoredBiasRead,StoredSynthVisits,StoredSynthRun,StoredBindOrder,StoredBindLayout,StoredBindBody,StoredBindEval,StoredBindFill,StoredBindProgram,StoredQuotNames,StoredQuotPanel,StoredQuotCount,StoredQuotBuckets,StoredQuotMass,StoredQuotBlocks,StoredQuotIdentity,StoredQuotWeights,StoredQuotTerms,StoredQuotBody,StoredQuotSize,StoredCoverGroup,StoredCoverBuckets,StoredQuotValue,StoredQuotProgram,StoredCoverCells,StoredCoverDirectRows,StoredCoverDirect,StoredCoverGeometry,StoredCoverIndirect,StoredCoverChoice,StoredCoverMass,StoredCoverProgram,StoredCoverValue,StoredCoverSize,StoredQuotMeter,StoredQuotGuard,StoredQuotCheck,StoredQuotPrice,StoredQuotAdmission,StoredSourceTag,StoredSourcePort,StoredSourceSave,StoredSourcePush,StoredSourceImage,StoredSourceScan,StoredSourceReplay,StoredSourceStage,StoredSourceExecute,StoredSourceSpace,StoredSourceFeed,StoredSourceWrite,StoredOnceStage,StoredOnceExecute,StoredOncePrice,StoredOncePrepare,StoredOnceFeed,StoredOnceDeliver,StoredOnceWrite,StoredQuotRun,StoredCoverSelect,StoredQuotLocal,StoredQuotBipartite,StoredQuotComplete,StoredQuotGap,StoredCoverReady,StoredCoverEmission,StoredCoverPrice,StoredCoverRun,StoredCoverRank,StoredCoverSearch,StoredOrderRank,StoredOrderLabels,StoredOrderMass,StoredOrderGap,StoredChainLaw,StoredChainSum,StoredChainOrder,StoredChainGuardLocal,StoredChainGuardCache,StoredChainGuardScan,StoredChainGuard,StoredChainIndex,StoredChainFold,StoredChainMass,StoredChainLength,StoredChainTable,StoredChainRead,StoredChainProgram,StoredChainBody,StoredChainStock,StoredChainSize,StoredChainSelect,StoredChainGapRank,StoredChainGapLabels,StoredChainGapMass,StoredChainGapWalk,StoredChainGap,StoredChainPrice,StoredChainSearch,StoredTrafficImage,StoredTrafficInput,StoredTrafficFeed,StoredTrafficGood,StoredTrafficWrite,StoredTrafficPass,StoredTrafficWalk,StoredTrafficLedger,StoredTrafficState,StoredTrafficRound,StoredTrafficScan,StoredTrafficExit,StoredTrafficCollect,StoredTrafficOdd,StoredTrafficPacked,StoredTrafficFamily,StoredTrafficVary,StoredChainRun,StoredChainHit,StoredChainRank,StoredNumberLayout,StoredNumberAddress,StoredNumberCut,StoredNumberInverse,StoredNumberTransport,StoredNumberAdjoint,StoredNumberSource,StoredNumberPrepare,StoredNumberSeed,StoredNumberPorts,StoredNumberExecute,StoredPhysicalPlay,StoredPhysicalSweep,StoredPhysicalRates,StoredPhysicalFeed,StoredPhysicalGood,StoredPhysicalBudget,StoredPhysicalSource,StoredPhysicalDeliver,StoredPhysicalShared,StoredPhysicalRun,StoredPhysicalRank,StoredBuildBlock,StoredBuildLimits,StoredBuildStrip,StoredBuildTuples,StoredBuildBlockMove,StoredBuildPad,StoredBuildProject,StoredBuildSieve,StoredBuildBank,StoredBuildBlockShift,StoredBuildRows,StoredBuildSieveSize,StoredBuildWalk,StoredBuildBankSize,StoredBuildBlockAtom,StoredBuildOperators,StoredBuildSieveRoot,StoredBuildBlockEmit,StoredBuildBody,StoredBuildSplit,StoredBuildBlockRun,StoredBuildBodySize,StoredBuildExchange,StoredBuildBlockProgram,StoredBuildFees,StoredBuildRectangle,StoredBuildJoin,StoredBuildPass,StoredBuildRectangleSize,StoredBuildCrossSize,StoredBuildJoinRun,StoredBuildOutside,StoredBuildStencils,StoredBuildCross,StoredBuildTreeSize,StoredBuildTree,StoredBuildRoot,StoredBuildBudget,StoredBuildProgram,StoredBuildCache,StoredBuildDeliveryCount,StoredBuildCorrection,StoredBuildDeliveryBudget,StoredBuildVisits,StoredBuildDelivery,StoredBuildVisitRounds,StoredBuildGapBudget,StoredBuildSchedule,StoredBuildShort,StoredBuildCorrectionCost,StoredBuildGapThreshold,StoredBuildGapRank,StoredBuildReduction,StoredBuildAdmission,StoredBuildGapOutput,StoredBuildGap,StoredBuildServe,StoredBuildGapSeparation,StoredBuildReductionOutput,StoredBuildGapWidth,StoredBuildGapSigned,StoredPadHost,StoredPadKernel,StoredPadAdd,StoredPadOrder,StoredPadRows,StoredPadNeg,StoredPadRank,StoredPadSize,StoredPadValue,StoredPadFile,StoredPadQuota,StoredPadSieve,StoredPadPrepare,StoredPadSieveRun,StoredPadCall,StoredPadCallSize,StoredPadReduction,StoredPadBudget,StoredPadFamily,StoredPadOutput,StoredPadWitness,StoredPadSupply,StoredNetLayout,StoredNetCore,StoredNetSeq,StoredNetBoth,StoredNetEmit,StoredNetRun,StoredNetRows,StoredNetTable,StoredNetBind,StoredNetScalar,StoredNetSquareLinear,StoredNetSquareSplit,StoredNetSquareLayers,StoredNetSquareRun,StoredNetSquarePrice,StoredNetSquare,StoredNetGridIndex,StoredNetGridPorts,StoredNetGridRun,StoredNetGridPrice,StoredNetGrid,StoredNetMomentSplit,StoredNetMomentExchange,StoredNetMomentFeatures,StoredNetMomentShore,StoredNetMomentPair,StoredNetMoment,StoredNetBodyPrice,StoredNetBody,StoredNetBank,StoredNetRectangle,StoredNetCross,StoredNetTree,StoredNetVisit,StoredNetProgram,StoredNetCache,StoredNetSupply,StoredNetPort,StoredNetMove,StoredNetShift,StoredNetShiftPrice,StoredNetShiftSum,StoredNetShiftBuild,StoredNetLink,StoredNetFamily,StoredNetRounds,StoredNetFront,StoredNetSchedule,StoredNetOutput,StoredWordSample,StoredWordUpdate,StoredWordCorrect,StoredWordRate,StoredWordScan,StoredWordRun,StoredWordTree,StoredWordReplay,StoredWordProject,StoredWordFactors,StoredWordCompile,StoredWordBuilder,StoredWordFamily,StoredWordRounds,StoredWordSchedule,StoredWordOutput,StoredWordCompare,StoredWordHeads,StoredWordPeel,StoredWordMerge,StoredWordStream,StoredWordCursor,StoredWordFrame,StoredWordWalk,StoredWordCursorPrice,StoredWordPackets,StoredWordPacketPrice,StoredWordBatches,StoredWordPanel,StoredWordPanelTree,StoredWordPanelFeed,StoredWordReads,StoredWordAccess,StoredWordNodes,StoredWordPass,StoredWordMask,StoredWordStencil,StoredWordInspection,StoredWordFilters,StoredWordPanelNet,StoredWordPanelSupply,StoredWordSetup,StoredWordDelivery,StoredHeadWrite,StoredHeadRestore,StoredHeadLayout,StoredHeadPack,StoredHeadRead,StoredHeadPoll,StoredHeadTransit,StoredHeadSweep,StoredHeadBuffer,StoredHeadPolls,StoredHeadMerge,StoredHeadCells,StoredHeadPackets,StoredHeadScratch,StoredHeadRun,StoredHeadSpace,StoredHeadBatch,StoredHeadTree,StoredHeadSeries,StoredHeadCut,StoredHeadRounds,StoredHeadDecision,StoredHeadFactors,StoredHeadRectangle,StoredHeadCompile,StoredHeadFamily,StoredHeadSchedule,StoredHeadControl,StoredHeadGeneration,StoredHeadDelivery,StoredHitEmit,StoredHitPack,StoredHitRead,StoredHitColumn,StoredHitPrice,StoredHitSweep,StoredHitMatrix,StoredHitLayout,StoredHitScan,StoredHitTranscript,StoredHitBudget,StoredHitWidth,StoredHitBatch,StoredHitMerge,StoredHitFactor,StoredHitPlan,StoredHitStrip,StoredHitHost,StoredHitPrimes,StoredHitRounds,StoredBankOffsets,StoredBankReload,StoredBankPrice,StoredBankStep,StoredBankScan,StoredBankRun,StoredBankRows,StoredBankFeed,StoredBankMerge,StoredBankProject,StoredBankPlan,StoredBankPanel,StoredBankHeads,StoredBankDirected,StoredBankStrip,StoredBankHost,StoredBankPrimes,StoredBankRounds} \
    MathProofs/DyadicRank/{StoredDispatchRank,StoredDispatchOpen,StoredRelayRead,StoredRelayPass,StoredDispatchFrame,StoredDispatchPanel,StoredDispatchCut,StoredIssueCount,StoredDispatchTurn,StoredDispatchCompile,StoredDispatchRoot,StoredPacketsPoll,StoredPacketsRead,StoredPacketsLength,StoredPacketsWire,StoredPacketsSupply,StoredIssueFeed,StoredDispatchPadded,StoredRawRead,StoredRawImage,StoredDispatchGenerator,StoredIssueHeader,StoredIssueDeliver,StoredIssueSigned,StoredDispatchDelivery,StoredDispatchLists,StoredFlatGraft,StoredFlatPanel,StoredFlatHost,StoredTrieCell,StoredTriePlace,StoredTrieImage,StoredTrieWrite,StoredTrieProbe,StoredIndexForest,StoredPortsView,StoredIndexViews,StoredRootsVector,StoredIndexBank,StoredPortsTurn,StoredPortsCompile,StoredIndexStart,StoredIndexLaunch,StoredIndexGenerator,StoredIndexDelivery} \
    MathProofs/DyadicRank/{StoredPathSpace,StoredPathChain,StoredPathTree,StoredPathCopy,StoredPathRead,StoredPathRow,StoredPathExtend,StoredPathPack,StoredPathPanel,StoredPathRoute,StoredPathStream,StoredPathView,StoredPathCursor,StoredPathInstall,StoredSinkCursor,StoredSinkGate,StoredSinkStream,StoredSinkReplay,StoredSinkPrice,StoredSinkPrepare,StoredSinkRoute,StoredSinkDriverFormula,StoredSinkCollision,StoredSinkDriverCall,StoredSinkCircuit,StoredSinkDriverFamily,StoredPathWire,StoredPathCompile,StoredPathSupply,StoredPathPlan,StoredPathLaunch,StoredSinkWrapped,StoredSinkLinks,StoredSinkLinksBuild,StoredSinkLinksFamily,StoredSinkLinksWord,StoredSinkLinksBudget,StoredSinkFeed,StoredSinkSigned,StoredPathIssue,StoredPathDelivery,StoredSinkFormula,StoredSinkNet,StoredSinkProgram,StoredSinkRectangle,StoredSinkBuilder,StoredSinkCompare,StoredSinkIndexed,StoredStackFrame,StoredStackTick,StoredStackMachine,StoredStackPop,StoredStackWalk,StoredStackRun,StoredThreadCost,StoredThreadKey,StoredThreadPanel,StoredThreadRoute,StoredThreadInstall,StoredThreadPlan,StoredThreadGenerate,StoredThreadDelivery} \
    MathProofs/DyadicRank/{StoredArenaCopy,StoredArenaLayout,StoredArenaDivide,StoredArenaBanks,StoredArenaReady,StoredOrderBits,StoredOrderScan,StoredOrderControl,StoredOrderControlScan,StoredInputRead,StoredInputImage,StoredOrderOpen,StoredOrderSeed,StoredMeterCount,StoredMeterCompile,StoredMeterTraversal,StoredMeterPrice,StoredMeterImage,StoredMeterPlan,StoredMeterLaunch,StoredMeterIssue,StoredMeterDelivery,StoredInputRun,StoredInputReject,StoredArenaExecute,StoredArenaZeroFill,StoredArenaZeroBanks,StoredArenaZeroReady,StoredArenaRun,StoredMeterSavings,StoredOffsetWord,StoredOffsetTree,StoredOffsetBuild,StoredOffsetCost,StoredOffsetFamily,StoredOffsetSlots,StoredOffsetTraffic,StoredOffsetPlan,StoredOffsetFeed,StoredOffsetDelivery,StoredOffsetRun,StoredOffsetLists} \
    MathProofs/DyadicRank/{StoredLinkedRow,StoredLinkedRows,StoredLinkedWrite,StoredLinkedRun,StoredLinkedPlace,StoredLinkedCollect,StoredLinkedLayout,StoredPulseWord,StoredPulseStream,StoredPulseTree,StoredPulseWrite,StoredPulseCount,StoredPulseCost,StoredPulseFeed,StoredPulseDelivery,StoredPulseRun,StoredPulseLinked,StoredLinkedLists,StoredLayerMap,StoredLayerRead,StoredLayerCursor,StoredLayerStream,StoredLayerRows,StoredLayerCount,StoredLayerSupply,StoredLayerTable,StoredLayerRate,StoredLayerLine,StoredLayerSingle,StoredLayerConnect,StoredLayerSeq,StoredLayerGrid} \
    MathProofs/DyadicRank/{StoredEdgeTape,StoredEdgeSlots,StoredEdgeInsert,StoredEdgeScan,StoredEdgeStart,StoredEdgeCursors,StoredEdgeImage,StoredReservePlan,StoredReserveSweep,StoredReserveViews,StoredReserveInstall,StoredReserveRun,StoredReserveAccess,StoredReserveSlices,StoredReserveTrace,StoredChoiceStream,StoredChoiceScan,StoredChoiceMachine,StoredChoiceLoop,StoredChoiceReplay,StoredChoiceDrive,StoredChoicePrice,StoredChoiceFeed,StoredChoiceDelivery,StoredLayerFlow,StoredLayerSplice,StoredLayerFork,StoredLayerShore,StoredLayerBody,StoredLayerCompile,StoredLayerBuilder,StoredLayerCalls,StoredLayerShare,StoredLayerSelection,StoredLayerSigned,StoredEdgeBudget,StoredEdgeRecycle,StoredEdgeRun} \
    MathProofs/DyadicRank/{StoredAcquireFrame,StoredAcquireWeights,StoredAcquirePairs,StoredAcquireScan,StoredAcquireGraph,StoredAcquireRun,StoredCoeffHalf,StoredCoeffRead,StoredCoeffDigits,StoredCoeffMix,StoredCoeffTable,StoredCoeffPass,StoredCoeffGrid,StoredCoeffCompile,StoredCoeffSigned,StoredTransitAddress,StoredTransitRecord,StoredTransitScan,StoredTransitCache,StoredTransitCall,StoredTransitCompose,StoredTransitBuild,StoredTransitSize,StoredTransitRoom,StoredTransitBudget,StoredTransitIssue,StoredTransitField,StoredTransitFeed,StoredTransitSigned,StoredTranslatePorts,StoredTranslateWrite,StoredTranslateScan,StoredTranslateStage,StoredTranslateLoad,StoredTranslateSeed,StoredTranslatePoint,StoredTranslateMachine,StoredTranslateFetch,StoredTranslateRise,StoredTranslatePop,StoredTranslateLower,StoredTranslatePlay,StoredTranslateRun,StoredTranslatePins,StoredTranslateSelected,StoredTransitPipe,StoredTransitPorts} \
    MathProofs/DyadicRank/{StoredCapacitySearch,StoredCapacityRadicals,StoredCapacityPlan,StoredCapacityRun,StoredCapacityAux,StoredCapacityQuota,StoredOperandScatter,StoredOperandProbe,StoredOperandScan,StoredOperandProject,StoredOperandCut,StoredOperandIndex,StoredOperandRow,StoredOperandBudget,StoredFinishSweep,StoredFinishMap,StoredFinishDigit,StoredFinishRound,StoredFinishScan,StoredFinishCompact,StoredFinishPorts,StoredFinishPlayback,StoredFinishSigned,StoredFinishSelected,StoredFinishColumns,StoredUniformSquare,StoredUniformGrid,StoredUniformRectangle,StoredUniformTrace,StoredUniformSweep,StoredUniformTree,StoredUniformHeap,StoredOperandBank,StoredOperandTable} \
    MathProofs/DyadicRank/{StoredBitBatches,StoredBitLevels,StoredBitFrames,StoredBitKeys,StoredBitPrefix,StoredBitSort,StoredBitWords,StoredBitRecords,StoredBitGrid,StoredBitRate,StoredBitReserve,StoredBitTotal} \
    MathProofs/DyadicRank/{StoredBitPartitions,StoredBitScreen,StoredBitHeap,StoredBitPrecision,StoredBitMarking,StoredBitRounds,StoredBitEmit,StoredBitValid,StoredBitLinks,StoredBitWalk,StoredBitTraffic,StoredBitDelivery,StoredBitGrouped} \
    MathProofs/DyadicRank/{StoredBitMixWeights,StoredBitMixCancel,StoredBitMixEmit,StoredBitMixDelivery,StoredBitPattern,StoredBitTerms,StoredBitSlab,StoredBitStream,StoredBitStreamValid,StoredBitView,StoredBitIssue,StoredBitPull,StoredBitFill,StoredBitBack,StoredBitFold,StoredBitPinArray,StoredBitPinDigit,StoredBitPinRun,StoredBitPinRead,StoredBitServe,StoredBitStreamPrice,StoredBitPinPrice,StoredBitCombined,StoredBitGraph} \
    MathProofs/DyadicRank/{StoredWalkRows,StoredWalkBins,StoredWalkVolume,StoredWalkEmit,StoredWalkFormula,StoredWalkCount,StoredWalkTable,StoredWalkJet,StoredWalkAssign,StoredWalkMarked,StoredWalkBlocks,StoredWalkOnce,StoredWalkLabels,StoredWalkCover,StoredWalkTraffic,StoredWalkReserve} MathProofs/DyadicRank; do
  check_lean -R . -o "$out/$f.olean" "$f.lean"
done
check_lean DyadicRankAudit.lean
export LEAN_NUM_THREADS=1
disk_ok
checker="$(lean -M24576 --print-prefix)/src/lean/LeanChecker.lean"
if lean -M24576 --run "$checker" -v MathProofs.DyadicRank.DoesNotExist >missing.log 2>&1; then exit 1; fi
grep -F 'Could not find any oleans for: MathProofs.DyadicRank.DoesNotExist' missing.log
disk_ok
lean -M24576 -j1 --run "$checker" -v MathProofs.DyadicRank 2>&1 | tee replay.log
find MathProofs -name '*.lean' | sed 's/\.lean$//;s,/,.,g' | sort > expected
awk '/^replaying / {print $2}' replay.log | sort | diff -u expected -
```
