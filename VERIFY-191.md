# PR #191 · Hasse-treedepth hardness for counting linear extensions

**PASS.** Lean proves the whole counting reduction behind the headline, for every finite graph and every number of colors $r\ge1$. A graph $G$ has an equitable $r$-coloring if and only if some prime $p$ in a polynomial window does not divide the number of linear extensions of an explicit poset $P_p$. Every $P_p$ has polynomial size and height at most $3r+9$. Its cover graph has treedepth at most $r\max(d,r-1)+2r+6$ when $G$ has treedepth at most $d$.

Lean also proves the reduction of Fellows et al. from Multicolored Clique to Equitable Coloring, with treedepth at most $r+3$, and that it agrees with their version that allows at most $r$ colors. It derives the headline corollary relative to a cost model, a structure whose fields are the laws of running time, with no input besides the counting algorithm. The tree machine, a concrete machine model, satisfies every law. W[1] is defined through weighted satisfiability of circuits of weft one. The queries of the reduction are built by explicit functions, and their polynomial running time is proved from the laws. This includes the two matrices that the earlier record took as hypotheses: the instance of Fellows et al. and the gadget poset. Lean also proves the FPT reduction from Clique to Multicolored Clique. **Clique is W[1]-hard in every cost model** (`w1Hard_clique`), which the earlier records cited from Downey and Fellows. Lean formalizes their weft-one normal form: every well-formed circuit of weft at most one and depth at most $d$ has at its output a conjunction of disjunctions of literals and large gates, with at most $2^{2^d}$ clauses of width at most $2^d$, computing the output under every assignment. It proves their second step, from the normal form to a Clique instance, at every depth, with the running time of its map from the laws of the cost model. For the circuits of depth at most two, whose normal form is narrow, a graph with fewer vertices is proved (`wcGraph_iff`, `wcsMap_correct`, `pts_wcsMap`, `wcsReduction`). For rows of any width $w$, a graph with one certificate level for each clause and each tuple of places is proved (`wGraph_iff`); composed with the normal form at budget $d$, whose rows have at most $2^d$ literals, it gives the map `wcsMapW d`, correct at every `d` (`wcsMapW_correct`), with bounds on the parameter and the size of its images, and computed in polynomial time in every cost model (`pts_wcsMapW`), from the laws of the cost model, which gain no law. So the circuits of every depth reduce to Clique by an FPT reduction in every cost model (`wcsReductionW`), and `fpt_of_w1`, `fpt_of_w1_td` and `fpt_of_w1_tree` state the corollary without hypothesis. The counting algorithm is the only input of the corollary that Lean does not prove. See [Remaining gaps](#remaining-gaps).

[Paper](preprints/hasse-treedepth-hardness/paper.pdf) · [TeX](preprints/hasse-treedepth-hardness/paper.tex) · [Lean proof map](lean/docs/hasse-treedepth.md) · [Theorem](lean/MathProofs/HasseTreedepth/Main.lean) · [Fellows et al.](lean/MathProofs/HasseTreedepth/FellowsReduction.lean) · [Queries](lean/MathProofs/HasseTreedepth/Queries.lean) · [Matrices](lean/MathProofs/HasseTreedepth/Matrices.lean) · [Clique](lean/MathProofs/HasseTreedepth/CliqueReduction.lean) · [Corollary](lean/MathProofs/HasseTreedepth/Hardness.lean) · [W[1]](lean/MathProofs/HasseTreedepth/Circuits.lean) · [Normal form](lean/MathProofs/HasseTreedepth/WeftOne.lean) · [Narrow normal form](lean/MathProofs/HasseTreedepth/WeftBounds.lean) · [Depth-two graph](lean/MathProofs/HasseTreedepth/WeftClique.lean) · [Depth-two reduction](lean/MathProofs/HasseTreedepth/WeftReduction.lean) · [Its running time](lean/MathProofs/HasseTreedepth/BuildWeftClique.lean) · [Wide graph](lean/MathProofs/HasseTreedepth/WeftCliqueWide.lean) · [Every depth](lean/MathProofs/HasseTreedepth/WeftReductionWide.lean) · [Its running time](lean/MathProofs/HasseTreedepth/BuildWeftCliqueWide.lean) · [Tree machine](lean/MathProofs/HasseTreedepth/TreeMachine.lean) · [Audit](lean/HasseTreedepthAudit.lean) · [Research note](research/reports/2026-11-29-hasse-treedepth-hardness/README.md)

## What the kernel checked

### Theorem 1.1: the counting reduction

```lean
HasseTreedepth.hasseTreedepth_reduction {V : Type u} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    [DecidableEq V] [DecidableRel G.Adj] (hr : 0 < r) {d : ℕ} (hd : TreedepthLE G.Adj d) :
    ((∃ c : V → Fin r, Equitable G c) ↔
        ∃ p : ℕ, p.Prime ∧ redBase G r < p ∧ p ≤ cutoff (redBase G r) ∧
          ¬ p ∣ extCount (redLt G r p) (univ : Finset (RedPoset G r p))) ∧
      redBase G r ≤ (Fintype.card V + r + 1) ^ 4 ∧
      ∀ p : ℕ, IsStrictOrder (RedPoset G r p) (redLt G r p) ∧
        TreedepthLE (HasseAdj (redLt G r p)) (r * max d (r - 1) + 2 * r + 6) ∧
        HeightLE (redLt G r p) (3 * r + 9) ∧
        Fintype.card (RedPoset G r p) ≤ (Fintype.card V + r + 2) ^ 4 * (p + 1)
```

The [audit](lean/HasseTreedepthAudit.lean) restates this type with `Equitable` and `cutoff` written out. It checks the definitions below by `Iff.rfl` or `rfl` and shows that an edgeless graph has treedepth at most one.

* **Colorings.** `Equitable G c` says that `c : V → Fin r` is proper for the Mathlib graph `G` and that any two color classes differ in size by at most one. All `r` classes count, including empty ones. Fellows et al. ask for at most `r` colors; on their instances the two notions agree, and Lean proves it (`Fellows.equitable_iff_equitableAtMost`, below). The hypotheses are only `0 < r` and a treedepth bound; there is no divisibility or size condition on `G`.
* **Linear extensions.** `extCount lt S` is the number of lists without repetition, with the elements of `S` as members, that never put `b` before `a` when `lt a b`. For a strict order these lists are exactly the linear extensions.
* **Treedepth.** `TreedepthLE adj d` asks for an `ElimForest`: parent pointers and depths with roots at depth one, every child one deeper than its parent and all depths at most `d`, such that the ends of every edge are ancestor and descendant. Depths strictly increase toward the leaves, so this is a rooted forest, and the definition is the usual closure definition of treedepth.
* **Cover graph and height.** `HasseAdj lt x y` says that one of `x`, `y` covers the other, where `x` is covered by `y` when `lt x y` and no `z` has `lt x z` and `lt z y`. `HeightLE lt h` bounds by `h` the size of every finite set of pairwise comparable elements.
* **The posets.** `RedPoset G r p` is the gadget of [Gadget.lean](lean/MathProofs/HasseTreedepth/Gadget.lean) on `G` plus a clique on `padCount n r < r` new vertices, with class size `padClass n r` and all ordered adjacent pairs as edges. `redLt` is the transitive closure of 25 generator types. They match the `Arc` constructors of the note's `TreedepthActualGadget.lean` one for one, and the leaf families have the note's sizes $p-1$, $p-s-1$, $p-2$ and $p-2$ from `TreedepthGadgetSize.lean`. The construction uses only `G`, `r` and `p`; no elimination forest enters it.
* **Quantifiers.** The structural bounds hold for every natural number `p`. The equivalence quantifies over primes in `(D, (32(D+1))^4]`, where `D = redBase G r` is the number of petals plus the numbers of vertices and edges of the padded graph plus the class size.

The proof is gap by gap: every linear extension is cut at the anchors, and modulo `p` only the petal placements that encode a balanced proper coloring survive. This gives `e(P_p) ≡ A_p · M (mod p)`, with `A_p` prime to `p` and `M` the number of extensions of the remaining petals summed over balanced proper colorings of the padded graph. A Chebyshev-type bound then finds a prime that does not divide `M` whenever `M > 0`. The [proof map](lean/docs/hasse-treedepth.md) lists the module for each step.

### The reduction of Fellows et al.

For a finite type `W` with a linear order, a graph `G : SimpleGraph W` with decidable adjacency, and a coloring `col : W → Fin k`, [FellowsReduction.lean](lean/MathProofs/HasseTreedepth/FellowsReduction.lean) proves:

```lean
HasseTreedepth.Fellows.multiClique_iff_equitable (hk : k ≠ 1) :
    MultiClique G col ↔ ∃ c : EVert G col → Fin (numColors k), Equitable (eqGraph G col) c
HasseTreedepth.Fellows.equitable_iff_equitableAtMost :
    (∃ c : EVert G col → Fin (numColors k), Equitable (eqGraph G col) c) ↔
      EquitableAtMost (eqGraph G col) (numColors k)
HasseTreedepth.Fellows.treedepthLE_eqGraph : TreedepthLE (eqGraph G col).Adj (numColors k + 3)
HasseTreedepth.Fellows.card_eVert_le :
    Fintype.card (EVert G col) ≤ 35 * (Fintype.card W + k + 1) ^ 11
```

Here `numColors k = 2k^3 + 4k^2` is the number of index combinations of the colors; the audit restates all four with this value written out.

* **The problems** ([ColoringProblems.lean](lean/MathProofs/HasseTreedepth/ColoringProblems.lean)). `MultiClique G col` asks for `x : Fin k → W` with `col (x i) = i` and `x i`, `x j` adjacent for `i ≠ j`. `NumberListColorable H L h` asks for a proper coloring with `f v ∈ L v` in which every color `c` has exactly `h c` vertices. `ListEquitable H L` asks for a proper list coloring whose classes, over all colors, differ by at most one. `EquitableAtMost H r` is the question of Fellows et al.: a proper coloring by `Fin r` in which any two colors that are used have classes differing by at most one. The audit checks `MultiClique` and `EquitableAtMost` by `Iff.rfl`.
* **The chain.** [SelectionGadget.lean](lean/MathProofs/HasseTreedepth/SelectionGadget.lean) builds the gadget trees of height two and proves that, with the helper targets, a coloring that meets all targets selects exactly one gadget per group (`numberList_iff`). It also proves that the gadget forest has treedepth at most three. [CliqueGadget.lean](lean/MathProofs/HasseTreedepth/CliqueGadget.lean) makes the darts of `G` the gadgets and adds channel colors, numbers and targets. It proves `multiClique_iff_numberList` for `k ≠ 1`. [ListEquitable.lean](lean/MathProofs/HasseTreedepth/ListEquitable.lean) pads to List Equitable Coloring (`numberList_iff_listEquitable`). It joins a clique on the colors (`listEquitable_iff_equitable`) and bounds the treedepth by the number of colors plus the treedepth of the forest (`treedepthLE_listJoin_pad`). The construction involves no choice: vertices are numbered by their rank in the linear order.
* **Departures from the paper.** The construction follows *Inform. Comput.* 209 (2011), §2.2, with five repairs, each documented in the module docs and in §6 of the paper:
  1. The gadgets of group `(a, b)` also serve the class `a` itself through `τ_a[a, b]` or `τ_a[b, a]`, which are not colors, and the paper counts `k Z0` grandchildren. Without them there are `(k − 1) Z0`, and the target of `σ'[a, b]` becomes `(M − 1) + (Z1 + 1) + (k − 1)(M − 1) Z0`.
  2. The paper's numbers `v[up] ∈ [n²+1, n²+n]` and `e[up] ∈ [2n²+1, 2n²+m]` exceed its example `Z0 = n³` when `n = 2`. Here vertices are numbered below `n`, edges below `n²`, and `Z0 = n²`.
  3. Instead of equal class and edge-set sizes from `k!` copies of `G`, the targets of each group use its own number of darts.
  4. For `k = 1` the output is empty while a clique needs a vertex, so the equivalence assumes `k ≠ 1`; the corollary handles `k ≤ 1` directly.
  5. The paper pads with isolated one-color vertices without fixing the class size. Here every class is padded to `|V|`, with one more vertex with an empty list when the targets do not sum to `|V|`. The padding step is then correct for every instance of Number List Coloring.

### The corollary

[Parameterized.lean](lean/MathProofs/HasseTreedepth/Parameterized.lean), [Circuits.lean](lean/MathProofs/HasseTreedepth/Circuits.lean), [CliqueReduction.lean](lean/MathProofs/HasseTreedepth/CliqueReduction.lean) and [Hardness.lean](lean/MathProofs/HasseTreedepth/Hardness.lean) prove:

```lean
HasseTreedepth.Param.fpt_of_w1 (M : CostModel)
    (hcount : FPTComputable M posets fun P : Poset => P.code.count) :
    ∀ P, W1 M P → FPT M P
```

`fpt_of_w1_td` is the same with `posetsTd`, whose parameter is the treedepth alone. `fpt_of_w1_tree` states it for the tree machine `treeModel`. `fpt_of_w1_mcc` takes the W[1]-hardness of Multicolored Clique instead; `fpt_of_w1` derives it from that of Clique by `w1Hard_mcc`, and Clique is W[1]-hard in every cost model (`w1Hard_clique`, [BuildWeftCliqueWide.lean](lean/MathProofs/HasseTreedepth/BuildWeftCliqueWide.lean)). The only input is `hcount`, the premise of the corollary.

* **Codes** ([Codes.lean](lean/MathProofs/HasseTreedepth/Codes.lean)). Running times are measured on binary trees with natural numbers at the leaves. `Code α` fixes an injective encoding: a number is a leaf, a pair a node, and a list a chain of nodes ending in the leaf `0`. Posets, graphs, circuits and Multicolored Clique instances are coded through injective maps to tuples of numbers and Boolean matrices. `csize a` counts every node and leaf of the code of `a`, a leaf `n` as `n + 1`.
* **Cost models.** A `CostModel` has a predicate `Runs f t`, read as "`f` is computable within `t a` steps on input `a`", for functions between types with codes. Its laws are fields of the structure, not axioms:
  * larger time bounds, and dependence on the output code only;
  * identity, constants, composition with added times, pairing and projections;
  * branching on a Boolean;
  * mapping and filtering a list with an environment, in the sum of the times plus the length;
  * disjunction of a list in linear time, and the list `[0, …, n − 1]` in polynomial time;
  * the length of a list in polynomial time, concatenation of a list of lists in linear time, and the entry of a list at an index in time polynomial in the index;
  * folding a list from the left with an environment and an accumulator, in the sum, over the elements, of the time of the step on the accumulator it receives, plus the length;
  * the operations `+`, truncated `−`, `·`, `/`, `mod`, `<`, `≤` and `=` in time `(size a + size b + 1)^2`, where `size` is the bit length.

  Negation, conjunction, disjunction and conjunction of a list, comparisons and divisibility are derived, and so is a fold in the sum of bounded step times (`PT.foldl`). `PT M f` says that `f` runs in time polynomial in `csize`. `SizePoly f` says that its results have code size polynomial in that of its arguments, and `PTS` is both. The closure lemmas of `PT`, `SizePoly` and `PTS` compose such functions. The audit builds the model with `Runs` always true to show that the laws are consistent. That model makes every problem FPT and is only a consistency check.
* **The tree machine** ([TreeMachine.lean](lean/MathProofs/HasseTreedepth/TreeMachine.lean)). A program is built from these pieces: the identity, constants, the two halves of a node, pairing, composition, branching on whether a tree is the leaf `0`, a while loop, and an arithmetic operation on a node of two leaves. `Eval P x y n` says that `P` maps `x` to `y` in exactly `n` steps; by `Eval.det`, `y` and `n` are unique. Every combinator costs one step, and an arithmetic operation costs `(size a + size b + 1)^2`. `treeModel` sets `Runs f t` when one program maps the code of every `a` to the code of `f a` within `c * (t a + 1)` steps, and it proves every law. The three list laws added in the fourth tranche are proved by loops that count the nodes of a list, push the elements of every inner list onto an accumulator and reverse it, and walk down a list (`tRuns_length`, `tRuns_flatten`, `tRuns_getD`). The law of the fold, added in this tranche, is proved by a loop whose accumulator is a value of a coded type: `foldProg_eval_code` is the loop invariant for accumulators of the form `enc acc`, and `tRuns_foldl` rearranges the input into the environment, the list and the accumulator, runs the loop, and returns the last accumulator. The audit checks this reading of `Runs` by `Iff.rfl`. Pairing shares data, so a program can build a tree with a large code in few steps. That is why `PT.comp` asks for results of polynomial size, and why reductions bound the size of their images.
* **FPT.** `FPTBound P t` says `t x ≤ f (param x) * (size x + 1)^e` for some function `f` and exponent `e`. `FPT M P` asks for a Boolean decision procedure whose `Runs` time has an FPT bound; the audit checks this by `Iff.rfl`. An `FPTReduction` is a map computable in FPT time that preserves answers. The parameter of the image is bounded by a function of the parameter, and its size is FPT-bounded. A `TTReduction` asks FPT-many queries, computed in FPT time with bounded parameters and FPT-bounded sizes. It combines their answers by a function that runs in polynomial time. `FPTReduction.fpt` and `TTReduction.fpt` prove that FPT is closed under both. `FPTReduction.trans` composes two FPT reductions; the parameter bound of the composite applies a monotone majorant of the second bound to the first.
* **W[1]** ([Circuits.lean](lean/MathProofs/HasseTreedepth/Circuits.lean)). A `Circuit` has `n` inputs, the nodes `0, …, n − 1`, and a list of and, or and not gates. Gate `i` is node `n + i` and reads a list of nodes, and the last node is the output. A circuit is well formed when all of these hold:
  * it has a gate;
  * every gate reads only earlier nodes;
  * a not gate reads exactly one node;
  * an and gate or an or gate reads at least one node.

  A gate is large when it reads more than two nodes. `depth` and `weft` are the largest numbers of gates and of large gates on a path from an input to the output, computed node by node. `wcs d` asks three things about a circuit and a number `k`: the circuit is well formed, it has weft at most one and depth at most `d`, and it is satisfied by an assignment with exactly `k` true inputs. The parameter is `k`. `W1 M P` holds when `P` has an FPT reduction to `wcs d` for some `d`. This is the definition of Downey and Fellows, *Fundamentals of Parameterized Complexity* (Springer, 2013), also used by Cygan et al., *Parameterized Algorithms* (Springer, 2015), Chapter 13. `W1Hard M Q` holds when every problem of `W1 M` has an FPT reduction to `Q`. It passes along FPT reductions (`W1Hard.trans`), and it holds iff every `wcs d` has an FPT reduction to `Q` (`w1Hard_iff`). The audit checks these definitions by `Iff.rfl`. It also decides `wcs` on small circuits, among them one of weft two that is rejected. `w1_wcs` shows that every `wcs d` is in W[1].
* **The problems** ([Problems.lean](lean/MathProofs/HasseTreedepth/Problems.lean)). A `PosetCode` is a Boolean matrix on `Fin N`. Its `count`, `td` and `height` are its number of linear extensions, the least treedepth of its Hasse diagram and its height. A `Poset` is a code whose relation is a strict order. `posets` has size `N` and parameter `td + height`. `mcc` is Multicolored Clique on a Boolean adjacency matrix with `n` vertices and a class map to `Fin k`, with size `n + k` and parameter `k`. `divExt` asks whether `p` divides `count` for a pair `(P, p)`, with size `N + p` and parameter `td + height`.
* **The queries** ([Enumerate.lean](lean/MathProofs/HasseTreedepth/Enumerate.lean), [Queries.lean](lean/MathProofs/HasseTreedepth/Queries.lean)). Every step is an explicit function, and none uses choice. `FinEnum` enumerations number the vertices of the instance of Fellows et al. and the elements of the gadget poset. Decision procedures decide adjacency and order. `fellowsCode x` and `gadgetCode g r p` are the resulting matrices. `window D` lists the primes of `(D, cutoff D]` by trial division (`isPrimeB_iff`).
  * For `k ≥ 2`, let `m` be the number of vertices of `fellowsCode x` and `r = 2k^3 + 4k^2`. `mccQueries x` asks, for every prime `p` of the window of base `(m + r + 1)^4`, whether `p` divides the extension count of `gadgetCode (fellowsCode x) r p`.
  * For `k ≤ 1` it asks one trivial query or none.

  `mccQueries_correct` proves that `x` is a yes-instance if and only if some query has answer no. The parameters are at most `r·max(r+3, r−1) + 2r + 6 + 3r + 9`. The sizes are at most `sizeQ (n + k)`, and the number of queries is at most `sizeP (n + k) + 1`, where `sizeQ` and `sizeP` are polynomials. The audit evaluates the construction: the gadget poset of one edge for `r = 1` and `p = 5` has 42 elements, and trial division agrees with `Nat.Prime` below 200.
* **Clique** ([CliqueReduction.lean](lean/MathProofs/HasseTreedepth/CliqueReduction.lean)). `clique` asks whether the graph of a `GraphCode` with `m` vertices has a clique of `k` vertices, as a Mathlib `IsNClique`; its parameter is `k` and its size `m + k`. `cliqueMCC (g, k)` is the instance of Multicolored Clique with `m k` vertices: vertex `k v + i` is the copy of `v` in class `i` (`Fin.mkDivMod`), and `(v, i)`, `(w, j)` are adjacent when `i ≠ j` and `v`, `w` are adjacent. `clique_iff_mcc` proves that the answers agree, for every `k`, including `k = 0`. `pt_cliqueMCC` builds the code from the rows of the adjacency matrix by `range`, `map`, division, remainder and `getD`. `cliqueReduction M` is an `FPTReduction M clique mcc` with parameter `k` and image size `m k + k`, in every cost model. `w1Hard_mcc` derives the W[1]-hardness of Multicolored Clique from that of Clique.
* **The two matrices** ([Programs.lean](lean/MathProofs/HasseTreedepth/Programs.lean), [Matrices.lean](lean/MathProofs/HasseTreedepth/Matrices.lean), [BuildGadget.lean](lean/MathProofs/HasseTreedepth/BuildGadget.lean), [BuildFellows.lean](lean/MathProofs/HasseTreedepth/BuildFellows.lean)). `pt_fellowsCode` proves that `fellowsCode` runs in time polynomial in `csize x`, and `pt_gadgetCode` the same for `gadgetCode` on `(g, r, p)`, in every cost model. The proofs share one method:
  * `Programs.lean` states the closure lemmas of `PTS` pointwise, and its tactic `pts` proves `PTS M F` along the syntax of an explicit `F`. Other files add lemmas for their own functions through the extension point `pts_ext`.
  * `Matrices.lean` lists the elements of sums, products, sigma types, subtypes and `Fin n` in the order of their Mathlib `FinEnum` enumerations. `GraphCode.toData_ofGraph_eq` and `PosetCode.toData_ofEnum_eq` show that the code of an enumerated matrix is the matrix of a Boolean relation on a list of descriptors, short tuples of numbers that stand for the elements injectively, and `PTS.matrixOf` builds such a matrix in polynomial time.
  * For the gadget poset, a descriptor is five numbers: a tag for the kind of element, the numbers of a vertex or of the ends of an edge, and two indices. `precD_gdesc` decides the order by the explicit description `prec_iff`, through `down`, `up` and `Loc`. The descriptor list `gadgetL` is computed from `m`, `r`, `p` and the edges of the padded graph, which are read off the adjacency matrix (`map_gdesc_toList`).
  * For the instance of Fellows et al., a descriptor is six numbers: a tag, the two ends of a dart, the index of a child, and up to two colors, those of the vertex's list or the color itself for a color vertex. Colors are numbered injectively by nested pairing (`cnum`). `adjF_fdesc` decides adjacency through parent pointers and the color rules. The descriptor list `fellowsL` is computed from the data of the instance: the darts are read off the matrix and the classes, and the numbers of grandchildren, the targets and the padding are computed on numbers (`map_fdesc_toList`).

  The audit states both theorems with the running times written out.
* **Running time of the queries** ([Hardness.lean](lean/MathProofs/HasseTreedepth/Hardness.lean)). The sizes of both matrices are proved polynomial (`sizePoly_fellowsCode`, `sizePoly_gadgetCode`). From `pt_fellowsCode`, `pt_gadgetCode` and the laws, `pts_mccQueries` proves that `mccQueries` runs in polynomial time with results of polynomial size. Each step comes from the laws:
  * the projections of the codes, and `r` and the window base by arithmetic;
  * trial division and the window by `range`, `map`, `filter` and `any`;
  * one query per prime by `map` with an environment;
  * the case split on `k` by branching.

  `divExt_fpt` turns the counting algorithm into an FPT algorithm for `divExt`, and `mccReduction M` is a `TTReduction M mcc divExt` in every cost model.

### The weft-one normal form

[WeftOne.lean](lean/MathProofs/HasseTreedepth/WeftOne.lean) formalizes the normal-form lemma of Downey and Fellows (*Theoret. Comput. Sci.* 141 (1995), Lemma 2.1), the prerequisite for the reduction of weighted weft-one satisfiability to Clique. A profile (`Prof`) is a conjunction of disjunctions of leaves (`cnf`) and a disjunction of conjunctions of the same leaves (`dnf`), with a flag `pure` saying that no genuine large gate occurs; a leaf is a literal or a large gate (`Big`, a product of sums or a sum of products of literals). The function `prof d C v` computes the profile of node `v` with depth budget `d` by one recursion, and:

```lean
HasseTreedepth.Param.prof_ok : prof d C v = (p, true) →
    v < C.n + C.gates.length ∧ (C.levels (fun _ => 1)).getD v 0 ≤ d ∧
    (C.levels (fun g => if g.large then 1 else 0)).getD v 0 ≤ 1 ∧
    (C.values xs).getD v false = p.eval (fun j => (C.values xs).getD j false) ∧ p.NodeOK d C.n
HasseTreedepth.Param.prof_total : v < C.n + C.gates.length →
    (C.levels (fun _ => 1)).getD v 0 ≤ d → (C.levels (fun g => if g.large then 1 else 0)).getD v 0 ≤ 1 →
    (∀ i (_hi : i < C.gates.length), gateOK C.n i (C.gates.getD i Gate.dflt) = true) →
    ∃ p, prof d C v = (p, true)
HasseTreedepth.Param.prof_output (hne : 0 < C.gates.length) (hall : ∀ i _, gateOK …)
    (hw : C.weft ≤ 1) (hd : C.depth ≤ d) :
    ∃ p, prof d C (C.n + C.gates.length - 1) = (p, true) ∧ p.NodeOK d C.n ∧
      ∀ x : Fin C.n → Bool, p.eval (fun j => (C.values (List.ofFn x)).getD j false) = C.output x
```

`Prof.NodeOK d n` carries the balance of the two halves, the size bound `Prof.Good (2^d)` (at most `2^(2^d)` clauses and terms, each of at most `2^d` leaves whose large gates have width at most `2^d`), purity, and that all variables are inputs. Thus `prof_output` gives, for every well-formed weft-one circuit of depth at most `d`, a bounded-size normal form computing the output under every assignment. The profile of a large gate is a single large-gate leaf; this is possible only because its inputs are pure (weft zero below them), so two large gates never lie on one path.

### From the normal form to Clique: the circuits of depth at most two

The second step of the reduction, from the normal form to a Clique instance, is proved here for the circuits of depth at most two, a special case in which the graph has fewer vertices; the graph for every depth is the next section. [WeftBounds.lean](lean/MathProofs/HasseTreedepth/WeftBounds.lean) shows that the normal form of such a circuit is *narrow*, [WeftClique.lean](lean/MathProofs/HasseTreedepth/WeftClique.lean) constructs a graph for every narrow normal form and proves its correctness, and [WeftReduction.lean](lean/MathProofs/HasseTreedepth/WeftReduction.lean) composes the two, bounds the images and states the reduction.

```lean
HasseTreedepth.Param.prof_le_two_output {d : ℕ} (hd : d ≤ 2) (C : Circuit) (hne : 0 < C.gates.length)
    (hall : ∀ i (_hi : i < C.gates.length), gateOK C.n i (C.gates.getD i Gate.dflt) = true)
    (hw : C.weft ≤ 1) (hdep : C.depth ≤ d) :
    ∃ p : Prof, prof d C (C.n + C.gates.length - 1) = (p, true) ∧ p.cnf.length ≤ 2 ^ 4 ∧
      (∀ cl ∈ p.cnf, cl.length ≤ 4) ∧ (∀ cl ∈ p.cnf, ∀ z ∈ cl, z.g.width ≤ 2) ∧
      (∀ cl ∈ p.cnf, ∀ z ∈ cl, z.g.lits.length ≤ 4 * maxIn C) ∧
      (∀ cl ∈ p.cnf, ∀ z ∈ cl, (z.isBig = false → z.l.v < C.n) ∧
        ∀ ρ ∈ z.g.lits, ∀ l ∈ ρ, l.v < C.n) ∧
      ∀ x : Fin C.n → Bool, cnfEval (fun a => (List.ofFn x).getD a false) p.cnf = C.output x

HasseTreedepth.Param.wcGraph_iff {k n W R : ℕ} (hR : 1 ≤ R) {cnf : List (List Leaf)}
    (hW : ∀ cl ∈ cnf, cl.length ≤ W) (hRw : ∀ cl ∈ cnf, ∀ z ∈ cl, z.g.lits.length ≤ R)
    (hnarrow : ∀ cl ∈ cnf, ∀ z ∈ cl, z.g.width ≤ 2)
    (hbelow : ∀ cl ∈ cnf, ∀ z ∈ cl, (z.isBig = false → z.l.v < n) ∧
      ∀ ρ ∈ z.g.lits, ∀ l ∈ ρ, l.v < n) :
    (∃ x : Fin n → Bool, (univ.filter fun i => x i = true).card = k ∧
        cnfEval (fun a => (List.ofFn x).getD a false) cnf = true) ↔
    ∃ s : Finset (Fin (wcGraph k cnf n cnf.length W R).m),
      (wcGraph k cnf n cnf.length W R).graph.IsNClique
        (k + cnf.length * (1 + k * k + (k + 1))) s

HasseTreedepth.Param.wcsMap_correct {d : ℕ} (hd : d ≤ 2) (q : Circuit × ℕ) :
    (wcs d).Yes q ↔ clique.Yes (wcsMap d q)
HasseTreedepth.Param.wcsMap_param_le {d : ℕ} (hd : d ≤ 2) (q : Circuit × ℕ) :
    (wcsMap d q).2 ≤ wcsParamBound q.2
HasseTreedepth.Param.wcsMap_size_le {d : ℕ} (hd : d ≤ 2) :
    FPTBound (wcs d).toParameterized fun q => clique.size (wcsMap d q)

HasseTreedepth.Param.pts_wcsMap (M : CostModel) (d : ℕ) : PTS M (wcsMap d)
HasseTreedepth.Param.fptComputable_wcsMap (M : CostModel) (d : ℕ) :
    FPTComputable M (wcs d).toParameterized (wcsMap d)
HasseTreedepth.Param.wcsReduction (M : CostModel) {d : ℕ} (hd : d ≤ 2) :
    FPTReduction M (wcs d) clique
HasseTreedepth.Param.w1Hard_clique_of_three (M : CostModel)
    (h3 : ∀ d, 3 ≤ d → Nonempty (FPTReduction M (wcs d) clique)) : W1Hard M clique
```

* **Narrowness.** A *narrow* normal form is a conjunction of clauses whose leaves are literals or large gates with at most two literals in every row. `maxIn C` is the largest number of inputs of a gate. `prof_one_big` and `prof_two_big`: a profile with flag true at budget one, or two, has large-gate leaves of width at most two and at most `maxIn C`, or `4 * maxIn C`, rows. A gate of three or more literal profiles is a product or a sum of single literals, one per input. `prof_le_two_output` gathers this for the output of a well-formed weft-one circuit of depth `d ≤ 2`: a flag-true profile at budget `d` with at most `2^4` clauses of at most four leaves, narrow, with all variables below `n`, computing the output under every assignment.
* **The graph.** `wcG k cnf n m W R` is a graph on four kinds of vertices, and a clique has one vertex on each *level*. There are `k` levels of *slots* `(s, u)`: the `s`-th smallest true variable is `u`. Two slots are adjacent only in increasing order, so a clique lists the true variables. For each clause `i` there is a *selection* level, a *certificate* level for each pair `(s, s')` of slots, and each of the `k + 1` *gaps* between consecutive slots.
  * A selection `(i, j, r, p₁, p₂)` says that clause `i` is made true by its leaf `j`, by its row `r` if that leaf is a sum of products. It is valid when the leaf exists, the row can be selected, and each required positive variable has a pointer. A slot `(t, v)` is adjacent to it when a pointer to slot `t` holds a required variable.
  * A product of sums is true only if all its rows are. A row of at most two literals is false in three ways. A row of negative literals is false when its variables are all true: the certificate `(i, s, s', j, r, u, u')` exists only if no set of variables falsifying the leaf lies within the two values `u`, `u'`, and a slot is adjacent to it only if it is one of the two and holds that value. A row of positive literals is false when its variables are all false, so they lie in a gap: a gap `(i, g, j, lo, hi)` exists only if no such row lies in it, and two gaps are adjacent only if no such row spans both. A row `x_a ∨ ¬x_b` is false when `b` is true and `a` false: a gap is adjacent to the slot holding `b` only if no such row has `a` in the gap.
  * Two selections are never adjacent, nor two certificates of one clause and pair of slots, nor two gaps of one clause and index. A selection and a certificate of one clause are adjacent when they name the same leaf and row, a selection and a gap of one clause when they name the same leaf, and a certificate and a gap are always adjacent.

  `wcGraph` is the code of this graph. The vertices are described by eight numbers (`NDesc`) and adjacency is decided from the descriptors (`adjD`), so that a later module can build the matrix from a list of descriptors, as `BuildGadget.lean` and `BuildFellows.lean` do.
* **Correctness.** `clique_of_cnfEval` builds a clique from a satisfying assignment of weight `k`: the slots are its true variables in increasing order, each clause selects a leaf that it makes true, with pointers to the slots holding the required variables. `cnfEval_of_clique` reads a satisfying assignment of weight `k` off a clique: the true variables are the slots, and `goodSel_of_cert` shows that the selected leaf of each clause is true. `wcGraph_iff` states the equivalence for every narrow normal form whose variables are below `n`.
* **The map.** `nfOf d C` is the normal form of `C` at budget `d`, the clauses of the profile of its output. `wcsOKN d C` checks that `C` is well formed and that this profile has flag true. For a well-formed circuit the flag says exactly that the depth is at most `d` and the weft at most one (`outProf_facts`, from `prof_ok`, and `prof_total`), so the check does not compute the levels. `wcsMap d (C, k)` returns the graph of `nfOf d C` with the clique size `wcsK (nfOf d C).length k = k + |nfOf d C| (1 + k² + (k + 1))` when the check passes, and the graph without vertices with `k = 1`, a no-instance, otherwise. `wcsMap_correct` proves `(wcs d).Yes (C, k) ↔ clique.Yes (wcsMap d (C, k))` for every `d ≤ 2`.
* **The bounds.** `card_Vert_le` bounds the number of vertices by the number of slots and, for each clause, of selections, certificates and gaps, each the product of the ranges of its indices. In the case that passes the check the normal form has at most `2^4` clauses (`wcsOKN_facts`). So the parameter of the image is at most `wcsParamBound k = k + 16 (k² + k + 2)` (`wcsMap_param_le`), and the size of the image at most `1000 (k + 1)² (csize + 1)³` (`wcsMap_size_le`), from `maxIn C ≤ csize C` and `C.n ≤ csize C`.
* **The running time of the map** ([BuildWeftClique.lean](lean/MathProofs/HasseTreedepth/BuildWeftClique.lean)). `pts_wcsMap d`: `wcsMap d` is computed in polynomial time in every cost model, for every budget `d`, so it is computable in FPT time (`fptComputable_wcsMap d`). The proof uses the laws of the cost model only. One law is added to `CostModel` for it, the law of a fold from the left, and the tree machine proves it. Beyond the closure lemmas of `Programs.lean`:
  * *Fields.* The fields of the coded structures (circuits, gates, literals, large gates, leaves, profiles, graph codes and the descriptors of vertices) are read from the codes in polynomial time, and the structures are built in polynomial time from their fields.
  * *The largest number of inputs.* `maxIn C` is a fold of the maximum over the gates (`pt_maxIn`, by `PT.foldl`).
  * *Sizes.* `csize_profGate`: the profile of a gate has size at most four times the square of eight more than the sum of the sizes of the profiles of its inputs. From it, `csize_profsAt_succ` bounds the size of the profiles at the next budget by a polynomial of the size of the circuit and of their size at the current budget, and `polyIn_csize_profsAt` the size at every budget by a polynomial of the size of the circuit.
  * *The profiles of all the nodes.* `profsAt d C` lists the profile of every node at budget `d`: at budget zero the inputs are literals and the gates have none; at the next budget each node has the profile of `profNodeAt` with the profiles at the smaller budget. `profsAt_getD`: the entry for a node is its profile under `prof`, for every node and budget, well formed or not. The operations on profiles (`profGate`, the negation, the conjunction, the disjunction and the large gates), the check of a gate, the profile of a gate (`pts_gateProf`), of a node, the profiles at every budget (`pts_profsAt`) and the profile of the output (`pts_outProf`) are computed in polynomial time.
  * *The graph.* The vertices are described by eight numbers (`NDesc`, `WeftClique.lean`). `ndescL` lists the descriptors of the slots and of the valid selections, certificates and gaps from ranges of numbers, and `map_numD_toList` proves that this is the order of the enumeration. `adjD_refl` (no descriptor is adjacent to itself) and `adjD_numD` give `toData_wcGraph`: the code of the graph is the matrix of `adjD` on that list. The validity of a selection, a certificate or a gap is decided in polynomial time from its clause and its leaf (`pts_selValidD'`, `pts_negValidD'`, `pts_gapValidD'`), so is the adjacency of two descriptors (`pt_adjD`), the list of descriptors (`pts_ndescL`) and the graph (`pts_graph`, whose code is that of `wcGraph` by `enc_wcGraph`).
  * *The map.* The check of the circuit (`pts_wcsOKN`), the normal form (`pts_nfOf`), the bound on the rows (`pts_nfR`) and the size of the clique (`pts_wcsK`) are computed in polynomial time, and so is the map, by branching on the check (`pts_wcsMap`).
* **The reduction.** `wcsReduction M hd` is an `FPTReduction M (wcs d) clique` for `d ≤ 2`, in every cost model. `w1Hard_clique_of_three` derives `W1Hard M clique` from an FPT reduction to Clique for every `wcs d` with `d ≥ 3`; the next section proves these reductions, so that hypothesis is discharged.

### From the normal form to Clique: every depth

The second step of the reduction of Downey and Fellows is proved for the circuits of every depth in [WeftCliqueWide.lean](lean/MathProofs/HasseTreedepth/WeftCliqueWide.lean), [WeftReductionWide.lean](lean/MathProofs/HasseTreedepth/WeftReductionWide.lean) and [BuildWeftCliqueWide.lean](lean/MathProofs/HasseTreedepth/BuildWeftCliqueWide.lean): a graph for rows of any width, its correctness, the map at every budget with its bounds, and the running time of its map.

```lean
HasseTreedepth.Param.wGraph_iff {k n W R w : ℕ} (hR : 1 ≤ R) (hw : 1 ≤ w) {cnf : List (List Leaf)}
    (hW : ∀ cl ∈ cnf, cl.length ≤ W) (hRw : ∀ cl ∈ cnf, ∀ z ∈ cl, z.g.lits.length ≤ R)
    (hwide : ∀ cl ∈ cnf, ∀ z ∈ cl, z.g.width ≤ w)
    (hbelow : ∀ cl ∈ cnf, ∀ z ∈ cl, (z.isBig = false → z.l.v < n) ∧
      ∀ ρ ∈ z.g.lits, ∀ l ∈ ρ, l.v < n) :
    (∃ x : Fin n → Bool, (univ.filter fun i => x i = true).card = k ∧
        cnfEval (fun a => (List.ofFn x).getD a false) cnf = true) ↔
    ∃ s : Finset (Fin (wGraph k cnf n cnf.length W R w).m),
      (wGraph k cnf n cnf.length W R w).graph.IsNClique (k + cnf.length * (1 + (2 * k + 1) ^ w)) s

HasseTreedepth.Param.wcsMapW_correct (d : ℕ) (q : Circuit × ℕ) :
    (wcs d).Yes q ↔ clique.Yes (wcsMapW d q)
HasseTreedepth.Param.wcsMapW_param_le (d : ℕ) (q : Circuit × ℕ) :
    (wcsMapW d q).2 ≤ wcsParamBoundW d q.2
HasseTreedepth.Param.wcsMapW_size_le (d : ℕ) :
    FPTBound (wcs d).toParameterized fun q => clique.size (wcsMapW d q)

HasseTreedepth.Param.pts_wcsMapW (M : CostModel) (d : ℕ) : PTS M (wcsMapW d)
HasseTreedepth.Param.fptComputable_wcsMapW (M : CostModel) (d : ℕ) :
    FPTComputable M (wcs d).toParameterized (wcsMapW d)
HasseTreedepth.Param.wcsReductionW (M : CostModel) (d : ℕ) : FPTReduction M (wcs d) clique
HasseTreedepth.Param.w1Hard_clique (M : CostModel) : W1Hard M clique
```

* **Places.** A *place* is a slot or one of the $k+1$ gaps between consecutive slots, so there are $2k+1$ places. A literal is false through a slot place when it is negative and its variable is the value of the slot, and through a gap place when it is positive and its variable lies in the gap (`LitFalseAt`).
* **The graph.** `wG k cnf n m W R w` is a graph on three kinds of vertices, and a clique has one vertex on each *level*. There are `k` levels of slots `(s, u)`, adjacent only in increasing order, as in the graph for depth at most two. For each clause `i` there is a selection level `(i, j, r)`, as before but without pointers, and one *certificate* level for each `w`-tuple of places, `m (1 + (2k+1)^w)` levels in all. A certificate `(i, j, r, P, U, LO, HI)` names the selected leaf and row; `P` is a number whose digits in base $2k+1$ are the places of the `w` positions of a row, and `U`, `LO` and `HI` are numbers whose digits in base $n+1$ are the value that each slot place claims for its slot and the lower and upper end that each gap place claims for its gap. The first gap has lower end `0` and the last upper end `0`, an open end.
* **Validity.** A certificate is valid when its leaf exists, its row can be selected, its open ends are as they should be, and it does not show the selected leaf false (`WCertValidP`): no row of a product of sums has all its literals false through their places, and no literal of the selected row of another leaf, which is the literal itself for a literal leaf (`Leaf.selRow`), is false through its place (`certFalseD`).
* **Adjacency.** A certificate is adjacent to a selection of its clause only when both name the same leaf and row, and to a slot `(t, v)` only when every slot place for `t` claims the value `v` and the ends that the gap places claim are those that the slot forces, the end of a gap being one above the slot at that end of the gap (`slotGapP`). Two certificates are adjacent only on different levels.
* **Correctness.** `clique_of_cnfEval_w` builds a clique from a satisfying assignment of weight `k`: the slots are its true variables in increasing order, each clause selects a leaf that it makes true, and for every tuple of places the certificate of the real data of the slots is valid (`WCertValidD_certOf`), since a literal false through a place of real data is false (`Lit.eval_eq_false_of_cert`). `cnfEval_of_clique_w` reads a satisfying assignment of weight `k` off a clique. If the selected leaf of a clause were false, a row of a product of sums would have all its literals false, or the selected row of another leaf would have a false literal; each false literal has a place, the slot holding its variable or a gap containing it (`placeOf`), and the certificate of that tuple of places would be a valid certificate showing the leaf false (`litFalseAt_of_place`), which it is not. So the selected leaf is true. The digit of a number below the base to the `w` is the entry of its tuple (`digit_numOf`), which is what makes the certificate of the witness tuple the one on that level.
* **The map.** `nfRows cnf` is the largest number of rows of a leaf of the clauses, or one (`lits_length_le_nfRows`); it is polynomial in the size of the clauses (`polyIn_nfRows`). `wcsMapW d (C, k)` returns the graph of `nfOf d C` with `w = 2 ^ d` and clique size `wcsKW (nfOf d C).length k (2 ^ d) = k + |nfOf d C| (1 + (2k+1)^{2^d})` when the check passes, and the graph without vertices with `k = 1` otherwise. `wcsMapW_correct` proves `(wcs d).Yes (C, k) ↔ clique.Yes (wcsMapW d (C, k))` for every `d`: `wcsOKN_factsW` gathers from `prof_output` that the normal form of a circuit that passes the check has at most `2 ^ (2 ^ d)` clauses of at most `2 ^ d` leaves whose large gates have width at most `2 ^ d`, with all variables below `n`, and computes the output.
* **The bounds.** `card_WVert_le` bounds the number of vertices by $kn + mWR + mWR(2k+1)^w(n+1)^{3w}$. So the parameter of the image is at most `wcsParamBoundW d k = k + 2 ^ (2 ^ d) * (1 + (2 * k + 1) ^ (2 ^ d))` (`wcsMapW_param_le`), and the size of the image at most a function of `k` times `(csize (C, k) + 1) ^ (e₀ + 3 · 2 ^ d + 1)`, where `e₀` is the exponent of the polynomial bound on the size of the profiles at budget `d` (`wcsMapW_size_le`). Both hold for every `d`; the functions may depend on `d`, which is fixed in each statement.
* **The running time of the map** ([BuildWeftCliqueWide.lean](lean/MathProofs/HasseTreedepth/BuildWeftCliqueWide.lean)). `pts_wcsMapW d`: `wcsMapW d` is computed in polynomial time in every cost model, for every budget `d`. The cost model gains no law. The numbers of a certificate are read through their digits: `digits w b a`, the `w` digits of `a` in base `b`, is computed in polynomial time (`pts_digits`), and the digit `t` of a number below `b ^ w` is its `t`-th digit (`digits_getD_eq_digit`). The functions of the graph that read the places and the data from the numbers equal those that read them from the lists of digits, on numbers below their bases (`slotCertD_eq_digits`, `WCertValidD_eq_digits`, `certFalseL_eq`), and the latter are decided in polynomial time (`pts_slotCertL`, `pts_WCertValidL`, `pts_certFalseL`). The adjacency through the digits, `wAdjL`, equals the adjacency on the descriptors of the vertices, whose numbers are below their bases (`wnumD_bounds`, `wAdjL_numD`), and is decided in polynomial time (`pts_wAdjL`). `nfRows` is a fold of the maximum (`nfRows_eq_foldl`, `pt_maxRows`, `pts_nfRows`). The descriptors of the vertices are listed from ranges of numbers in the order of the enumeration (`ndescWL`, `map_wnumD_toList`), the code of the graph is the matrix of the adjacency on that list (`toData_wGraph`), and the graph and the map are computed in polynomial time for every budget (`pts_graphW`, `pts_wcsMapW`).
* **The reduction.** `fptComputable_wcsMapW d`, `wcsReductionW M d` is an `FPTReduction M (wcs d) clique` for every `d`, in every cost model, and **`w1Hard_clique M`** derives `W1Hard M clique` by `w1Hard_iff`. [Hardness.lean](lean/MathProofs/HasseTreedepth/Hardness.lean) states `fpt_of_w1`, `fpt_of_w1_td` and `fpt_of_w1_tree` without the hypothesis `hW1` of the earlier records.

The audit restates the map at every budget, its correctness, `wGraph_iff`, its running time and the reduction at every budget with the definitions written out, states `w1Hard_clique` and the corollary without hypothesis, and checks that the circuit of one positive literal read by an and gate passes the check at budget three, has a normal form of one clause with row bound one, and gives a graph of clique size `1 + (1 + 3 ^ 8) = 6563` for `k = 1` (the graph itself has too many vertices to be evaluated), while the circuit without gates gives the graph without vertices.

The audit restates the map, its correctness, `wcGraph_iff` and its running time with the definitions written out, states `w1Hard_clique_of_three` with its hypothesis, queries the axioms of the new theorems, and evaluates the map on a circuit of one positive literal read by an and gate: with `k = 1` a graph of six vertices and clique size five; with `k = 0` one vertex and clique size two, so a no-instance. A circuit without gates gives the graph without vertices, and a circuit of weft two fails the check.

## Remaining gaps

The headline of the note is: if counting linear extensions were fixed-parameter tractable in the treedepth of the cover graph, even together with the height, then FPT = W[1]. Given the theorems above, these inputs remain.

**G1 (closed). Hardness of Clique.** W[1] is defined in Lean, and Multicolored Clique is reached from Clique by a formal FPT reduction (`cliqueReduction`), with composition of FPT reductions (`FPTReduction.trans`) giving `w1Hard_mcc`. What remained was the W[1]-hardness of Clique. By `w1Hard_iff` it says that every `wcs d` has an FPT reduction to `clique`. This is the W[1]-completeness of Clique of Downey and Fellows, *Fundamentals of Parameterized Complexity* (Springer, 2013), for W[1] defined by weighted satisfiability of circuits of weft one, as here. Its proof has two steps: the weft-one normal form (Lemma 2.1 of *Theoret. Comput. Sci.* 141 (1995)) and the construction of a Clique instance from the normal form. Both are now proved for every depth. The first step is in [WeftOne.lean](lean/MathProofs/HasseTreedepth/WeftOne.lean) (`prof_ok`, `prof_total`, `prof_output`). The second step is in [WeftCliqueWide.lean](lean/MathProofs/HasseTreedepth/WeftCliqueWide.lean), [WeftReductionWide.lean](lean/MathProofs/HasseTreedepth/WeftReductionWide.lean) and [BuildWeftCliqueWide.lean](lean/MathProofs/HasseTreedepth/BuildWeftCliqueWide.lean): for every `d`, `wcsReductionW M d` is an `FPTReduction M (wcs d) clique` in every cost model, with the map computed in polynomial time from the laws of the cost model (`pts_wcsMapW d`), and `w1Hard_clique M` is `W1Hard M clique`. The circuits of depth at most two are covered by the same construction, and separately by the graph with fewer vertices of the earlier tranches. The earlier gap for the circuits of depth at least three, `∀ d, 3 ≤ d → Nonempty (FPTReduction M (wcs d) clique)`, is closed. No input of the corollary is cited any more; the counting algorithm is its premise.

The previous record took the W[1]-hardness of Multicolored Clique as its hypothesis. Fellows et al., [On the complexity of some colorful problems parameterized by treewidth](https://doi.org/10.1016/j.ic.2010.11.026), *Inform. Comput.* 209 (2011), §2.2, cite it from Fellows, Hermelin, Rosamond and Vialette, [On the parameterized complexity of multiple-interval graph problems](https://doi.org/10.1016/j.tcs.2008.09.065), *Theoret. Comput. Sci.* 410 (2009), 53–61. The [author copy](https://sites.cs.ucsb.edu/~daniello/papers/EqColoring.pdf) of Fellows et al. lists that reference under the title "On the fixed-parameter intractability and tractability of multiple-interval graph properties", with the same journal, volume and pages. The proof in the literature goes through the W[1]-completeness of Clique and a reduction from Clique to Multicolored Clique; this tranche formalizes the second step. Belmonte, Kim, Lampis, Mitsou and Otachi, [Grundy distinguishes treewidth from pathwidth](https://arxiv.org/abs/2008.07425), §1.1, remark that the reduction of Fellows et al. gives W[1]-hardness for tree-depth, "though the result is claimed only for treewidth". The treedepth bound `r + 3` is proved in Lean.

**G2 (closed). Running time of the two matrices.** The previous record took two hypotheses, `BuildsFellows M` and `BuildsGadget M`. They said that the adjacency matrix `fellowsCode x` of the instance of Fellows et al. and the order matrix `gadgetCode g r p` of the gadget poset are built in polynomial time. Both are now theorems for every cost model, `pt_fellowsCode` and `pt_gadgetCode`, and the hypotheses are removed. The proofs express the `FinEnum` enumerations of the vertices and elements as lists of descriptors computed from the codes, as described above. For this the cost model gained three laws on the length, concatenation and entries of lists, and the tree machine proves all three. The code sizes of the two matrices remain proved at most `5221 (csize x + 1)^22` and `19 (csize (g, r, p) + 1)^10`.

**G3 (closed). A concrete machine model.** The tree machine satisfies every law of `CostModel` (`treeModel`), and `fpt_of_w1_tree` states the corollary for it. It is a pointer machine on binary trees with numbers at the leaves. Arithmetic is charged quadratically in the bit lengths, as on a logarithmic-cost RAM. Its polynomial equivalence with Turing machines is the standard simulation and is not formalized.

Outside the headline and not checked: the order-dimension corollary of the note through Joret et al., and the note's structural and residue replays, which were not run because they are fetched scripts.

## Provenance and integration

Incoming draft [#191](https://github.com/derekblair/math-proofs/pull/191) at `485de82d747b3485aa4777e4d701fa2de5404df8` adds one directory, [research/reports/2026-11-29-hasse-treedepth-hardness](research/reports/2026-11-29-hasse-treedepth-hardness/), with the note, 11 Lean files, `check.sh` and two Python replays. Merge `0599d5d5e911f7366550cd4fb8c2889a0c0f6922` first brought in master `b7622164213055638ac43ca57889c26d41ce7f3c` without conflicts. That directory is unchanged, with tree `d20e748dd76bd7301377befc8ac4cd4d81b2d409` at the draft head and after this verification. The note records no checksums. Its Lean files are outside the Lake build and take Claims 14–15 of Eiben et al. as given. By the note's own account they are "supporting theorems, not a formal proof of the original band decomposition for every linear extension, its configuration residues, the query-prime existence or the W[1] class reduction".

The first verification tranche (`6906def0559f433c74765724caf017bac9b5a9b1`) added 17 modules for the counting reduction, the umbrella, one import in `lean/Mathproofs.lean`, the audit, the proof map, the paper and one entry in `CONTENTS.md`. The second (`30ef774dc67f35a0e312180b9be5ea726884e403`) added seven modules for the reduction of Fellows et al. and the corollary, imported `FellowsReduction` and `Hardness` in the umbrella, and extended the audit, the proof map, the paper and the `CONTENTS.md` entry.

The third (`9b700ca37254e7fb68ad8c9a0921b333ed0e743c`) added six modules: `Codes`, `Circuits`, `TreeMachine`, `Problems`, `Enumerate` and `Queries`. It rewrote `Parameterized` and `Hardness`, replacing the hypothesis `BuildsQueries` by `BuildsFellows` and `BuildsGadget`. It added window versions with any larger base to `Reduction` and `Main`, added `padCount_le` to `Padding`, and dropped the hypothesis `0 < r` from the size bounds.

The fourth tranche (`8930fb05db61bb57a04e18a2a321d9b8a1df6fa1`) makes these changes under [lean/MathProofs/HasseTreedepth/](lean/MathProofs/HasseTreedepth/):

* It adds five modules. `Programs` and `Matrices` give polynomial-time programs and matrices of enumerated relations. `BuildGadget` and `BuildFellows` build the two matrices, and `CliqueReduction` reduces Clique to Multicolored Clique.
* It adds three laws to `CostModel` in `Parameterized`: the length of a list, concatenation of a list of lists and the entry of a list at an index. They come with their `PT`, `SizePoly` and `PTS` closure lemmas, and with `FPTReduction.trans`. `Codes` gains the code-size lemmas they need, and `TreeMachine` proves the three laws for the tree machine.
* It adds `W1Hard.trans` and `w1Hard_iff` to `Circuits`.
* In `Hardness` it removes `BuildsFellows`, `BuildsGadget` and the hypotheses that used them. It adds `fpt_of_w1_mcc`, and makes the W[1]-hardness of Clique the hypothesis of `fpt_of_w1`, `fpt_of_w1_td` and `fpt_of_w1_tree`.

The headline statement is unchanged. The audit, the proof map, the paper, its README and the `CONTENTS.md` entry are updated. This tranche adds no names to Mathlib's namespaces: its lemmas about `FinEnum` and `List` are in the namespace `HasseTreedepth`.

The tranche formalize4 added one module, [WeftOne.lean](lean/MathProofs/HasseTreedepth/WeftOne.lean), the weft-one normal form of Downey and Fellows (Lemma 2.1): the literals, large gates, leaves and profiles, the recursion `prof`, and the correctness theorems `prof_ok`, `prof_total` and `prof_output`. It repairs and completes the draft left by the capped predecessor lane, whose `prof_total` did not compile. It imports `WeftOne` in the umbrella and extends the audit with axiom queries for the normal-form theorems, raising the project module count from 36 to 37. The headline statement and the hypothesis `hW1` are unchanged; the normal form is the formalized first step of the cited reduction, and the graph construction from it to a Clique instance remains cited. Its list lemmas are in the namespace `HasseTreedepth`, and it adds no root-level name.

Master moved during this tranche. After the tranche commit `8930fb05db61bb57a04e18a2a321d9b8a1df6fa1`, merge `0c8343527a8ac7f04babeb0f0caaeb8e698fbcc7` brought in master `f981c9505d270ebe0f08ed74f3a2032320ecf2c6`, which adds PR #186. Its only conflicts were the two new entries of `CONTENTS.md` and the two new imports of `lean/Mathproofs.lean`; both keep the lines of both sides, in merge order. The merge changes no file of this development and no pin file. After it, the 40 inputs of the fresh build below were again byte-identical to the verified copies, so the build and replay cover the development at the merged head. The modules of PR #186 were not rebuilt here.

Before this tranche, master moved again: the merge `60596f9b6d` brought master `5833581e9c`, which adds PR #192 and PR #193, into the branch at `ba58f92506`. The only overlap was the two new entries of `CONTENTS.md`, which git merged, and the new imports of `lean/Mathproofs.lean`, which keep the lines of both sides in merge order, those of master first. The merge changes no file of this development and no pin file. The modules of PRs #192 and #193 were not rebuilt here.

This tranche (formalize5) adds three modules under [lean/MathProofs/HasseTreedepth/](lean/MathProofs/HasseTreedepth/):

* `WeftBounds`: the narrowness of the normal form at depth two. The earlier session of this tranche, which the coordinator was closing on 17 December, left the file untracked as an uncompiled draft; it was rewritten.
* `WeftClique`: the graph of a narrow normal form and its correctness. The earlier session left it in five WIP commits (`fca87edbf9` to `b550eced51`), complete and compiling. This session changed no proof: it replaced the import of `WeftOne` by `WeftBounds`, moved two list lemmas to `WeftBounds` (they were declared in both files), renamed `IsNClique.map'` to `IsNClique_map'`, and corrected the module docstring.
* `WeftReduction`: the map at every budget `d ≤ 2`, its correctness, the bounds on the images, the reduction modulo the running time of the map, and `w1Hard_clique_of_three`. New.

In [Hardness.lean](lean/MathProofs/HasseTreedepth/Hardness.lean) it adds `fpt_of_w1_three`. The umbrella imports the three modules, and the audit is extended: twelve axiom queries, four restatements and an evaluation of the map. The project module count rises from 37 to 40. The headline statement and the hypothesis `hW1` of `fpt_of_w1` are unchanged. Every declaration of the three modules is inside `namespace HasseTreedepth`; the one that was in `SimpleGraph.IsNClique` is now `HasseTreedepth.Param.IsNClique_map'`, so this tranche adds no name to a namespace of Mathlib.

This tranche (formalize6) proves the running time of the map. It adds one module, [BuildWeftClique.lean](lean/MathProofs/HasseTreedepth/BuildWeftClique.lean) (2,053 lines, 400 declarations, 320 theorems), and changes four others:

* `CostModel` in [Parameterized.lean](lean/MathProofs/HasseTreedepth/Parameterized.lean) gains one law, `foldl`: folding a list from the left with an environment and an accumulator, in the sum, over the elements, of the time of the step on the accumulator it receives, plus the length. `foldAccs` lists the accumulators of a fold, and `PT.foldl` is the derived form with a bound on the time of every step. `CostModel.all`, the conjunction of a list, is derived from `any`. [TreeMachine.lean](lean/MathProofs/HasseTreedepth/TreeMachine.lean) proves the law by a loop with a typed accumulator (`foldProg_eval_code`, `tRuns_foldl`); the loop invariant `foldProg_eval` of the earlier tranches is unchanged.
* [Matrices.lean](lean/MathProofs/HasseTreedepth/Matrices.lean) gains `GraphCode.ofRows`, the graph code of a list of rows (`rowsOf_getD`, `GraphCode.ofRows_toData`, `GraphCode.ofRows_matrixOf`, `PTS.ofRows`).
* [WeftReduction.lean](lean/MathProofs/HasseTreedepth/WeftReduction.lean) loses `wcsReductionOf` and `w1Hard_clique_of_three`, which had the running time as a hypothesis; they are replaced in `BuildWeftClique` by `wcsReduction` and `w1Hard_clique_of_three` without it.
* [Hardness.lean](lean/MathProofs/HasseTreedepth/Hardness.lean): `fpt_of_w1_three` loses its hypothesis `hmap` and takes only the cited hardness for the circuits of depth at least three. `fpt_of_w1` and its hypothesis `hW1` are unchanged.

The umbrella imports the new module, and the audit is extended: two restatements (the running time with `FPTBound` written out, and the reduction for every budget `d ≤ 2` without hypothesis), thirteen axiom queries, and the module count 41. The project module count rises from 40 to 41. Every declaration added in this tranche is inside `namespace HasseTreedepth`, so it adds no root-level name and no name to a namespace of Mathlib.

This tranche (formalize7) closes the last input of the corollary. Master did not move: `origin/master` is still `5833581e9c`, an ancestor of the head, so no merge was needed. It adds three modules under [lean/MathProofs/HasseTreedepth/](lean/MathProofs/HasseTreedepth/) and changes two:

* `WeftCliqueWide`: the graph of a normal form whose rows have at most `w` literals, for every `w ≥ 1`, and its correctness. The levels are the `k` slots and, for each clause, a selection level and one certificate level for each of the `(2k+1)^w` tuples of places; a certificate carries its places and their data as the digits of four numbers. `wGraph_iff`: a clique of `k + m (1 + (2k+1)^w)` vertices iff some assignment with exactly `k` true variables satisfies the clauses. The choice lemmas of the clique and the lemma on the code of a graph, which `WeftClique.lean` stated for its own graph, are now stated for any graph with levels (`exists_choice_of_clique_of_lv`, `adj_of_choice_of_lv`, `clique_iff_ofGraph`); the earlier statements are kept as consequences. New.
* `WeftReductionWide`: the bound `nfRows` on the rows of a normal form, the map `wcsMapW d` at every budget `d`, its correctness for every `d`, and the bounds on the parameter and the size of its images. New.
* `BuildWeftCliqueWide`: the map at every budget is computed in polynomial time in every cost model, through the digits of the numbers of a certificate, which gives the reduction `wcsReductionW M d` from the circuits of depth `d` to Clique in every cost model and `w1Hard_clique M`. The cost model gains no law. New.
* `WeftClique`: the three generic lemmas above; its graph and proofs are unchanged (2635 lines, 379 declarations, 222 theorems; was 2615, 376, 219).
* `Hardness`: `fpt_of_w1`, `fpt_of_w1_td` and `fpt_of_w1_tree` lose their hypothesis `hW1`, the cited W[1]-hardness of Clique; `fpt_of_w1_three`, which narrowed it, is removed (217 lines, 28 declarations, 26 theorems; was 232, 29, 27).

The depth-two construction of the earlier tranches (`WeftBounds`, `WeftClique`, `WeftReduction`, `BuildWeftClique`) is kept as it was, with `wcsReduction M hd` and `w1Hard_clique_of_three`; the construction for every depth covers the same circuits.

The umbrella imports the three modules, and the audit is extended: the map at every budget, its correctness, `wGraph_iff`, its running time and the reduction at every budget, `w1Hard_clique` and the corollary without hypothesis are restated; twenty-one axiom queries are added and one, for the removed theorem, is dropped; the module count is 44. Every declaration added in this tranche is inside `namespace HasseTreedepth` (most also inside `Param`), so it adds no root-level name and no name to a namespace of Mathlib.

| Module | Lines | Declarations | Theorems | Content |
|---|---:|---:|---:|---|
| `ColoringProblems` | 95 | 8 | 3 | Multicolored Clique, Number List Coloring, List Equitable Coloring, at most `r` colors |
| `SelectionGadget` | 639 | 98 | 80 | gadget trees, selection by the helper targets, treedepth three |
| `CliqueGadget` | 675 | 174 | 117 | Theorem 3 of Fellows et al.: channels, numbers, targets |
| `ListEquitable` | 493 | 108 | 78 | padding, the clique on the colors, treedepth (Theorem 4) |
| `FellowsReduction` | 157 | 29 | 23 | the composed reduction, at-most-`r` agreement, `r + 3`, size |
| `Codes` | 225 | 190 | 101 | codes as trees, code sizes, arithmetic operations and their costs |
| `Parameterized` | 963 | 296 | 195 | cost models, polynomial time, FPT, many-one and truth-table reductions |
| `Programs` | 149 | 27 | 23 | pointwise closure lemmas and the tactic `pts` |
| `TreeMachine` | 724 | 237 | 119 | the tree machine, its semantics and the laws (`treeModel`) |
| `Circuits` | 174 | 89 | 20 | circuits, weft and depth, weighted satisfiability, W[1], hardness transfer |
| `Problems` | 523 | 169 | 85 | codes of posets, graphs and Multicolored Clique, `divExt_fpt` |
| `Enumerate` | 135 | 94 | 60 | explicit enumerations and decision procedures |
| `Matrices` | 226 | 31 | 30 | enumeration orders, matrices of relations on descriptor lists |
| `Queries` | 336 | 81 | 64 | the two matrices, the window of primes, the queries and their bounds |
| `BuildGadget` | 282 | 80 | 65 | the gadget matrix in polynomial time (`pt_gadgetCode`) |
| `BuildFellows` | 567 | 159 | 111 | the matrix of Fellows et al. in polynomial time (`pt_fellowsCode`) |
| `CliqueReduction` | 160 | 26 | 19 | Clique and its FPT reduction to Multicolored Clique |
| `Hardness` | 217 | 28 | 26 | polynomial time of the queries, the reduction, the corollary without hypothesis |
| `WeftOne` | 2177 | 430 | 303 | the weft-one normal form: profiles, `prof_ok`, `prof_total`, `prof_output` |
| `WeftBounds` | 429 | 44 | 42 | narrow profiles at budgets one and two, the output at a budget below three |
| `WeftClique` | 2635 | 379 | 222 | the graph of a narrow normal form and its correctness (`wcGraph_iff`); the choice lemmas for any graph with levels |
| `WeftReduction` | 359 | 43 | 35 | the map at `d ≤ 2`, correctness, bounds |
| `BuildWeftClique` | 2,053 | 400 | 320 | the map in polynomial time: fields, sizes, the profiles at every budget, descriptors, adjacency, `fptComputable_wcsMap`, `wcsReduction` |
| `WeftCliqueWide` | 1,584 | 217 | 150 | the graph of a normal form with rows of at most `w` literals and its correctness (`wGraph_iff`) |
| `WeftReductionWide` | 489 | 56 | 52 | the map at every budget, correctness, bounds |
| `BuildWeftCliqueWide` | 1,074 | 129 | 98 | the map at every budget in polynomial time, through digits: `fptComputable_wcsMapW`, `wcsReductionW`, `w1Hard_clique` |

The construction of Fellows et al. was read from the author copy linked above, as a downloaded PDF converted to text locally. The prime-window lemmas are ported from the note's `TreedepthPrimeExistence.lean`, and the generators follow its `Arc` list. The definitions of weft, depth and W[1] follow the standard definition, checked against the Wikipedia article [Parameterized complexity](https://en.wikipedia.org/wiki/Parameterized_complexity). The book of Cygan et al. was not reachable from this machine. The reduction from Clique to Multicolored Clique is the standard one, with a copy of every vertex in every class. Everything else was written for this verification, including the graph for rows of any width, its reduction and its running time, which follow the two steps of Downey and Fellows. Master entries and imports are unchanged.

## Fresh build, audit and replay

Verified on nibbles, 19 December 2026 UTC, from 13:59:49 to 14:08:03, on the sources at head `8fc284339125271353b9fcd65ab5fa4c526f0bde`; the commits made after the run change no Lean input. **Lock.** The global `/tmp/math-lean-build.lock` was free when the run started. The run acquired it at 13:59:50 UTC without waiting; the fresh build, the audit and the replay held it from 13:59:50 to 14:08:03 UTC and released it, and it was free at the next probe. Other lanes were building concurrently; before each step this run waited for at least 8 GiB of available memory, since other lanes hold swap full and available memory is the guard. The smallest sample of available memory at a check was 20,121,387,008 bytes; the gate never waited. The free space on the root filesystem was 201,804,886,016 bytes when the lock was acquired and 201,549,340,672 bytes at the end, above the 100 GiB floor. Build outputs went to session scratch. No fetched scripts or hooks ran; the note's `check.sh` and Python replays were not executed. Local verification was independent of GitHub Actions. The development compiles of the changed modules, one process at a time, ran before this without the lock.

1. Used elan Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The dependency libraries came read-only from an existing project checkout on nibbles. All nine of its dependency checkouts matched `lean/lake-manifest.json` and were clean. The SHA-256 list of all 9,049 dependency `.olean` files was identical before and after the run; its digest (per-file SHA-256, then the SHA-256 of the sorted list) was `213829b866cbfd62800672dc8ec64c488dac73a7fe04e19f95f4ddd9fd3cd7e3`, as in the earlier records.
2. Copied the 43 modules, the umbrella, the audit and the pin files into a fresh directory. Compiled from an empty output tree in import order, in 44 invocations, with only that tree added to `LEAN_PATH`. Each invocation used `lean -j2 --trust=0 -s 65536 -DwarningAsError=true -R . -o OUT/MODULE.olean -i OUT/MODULE.ilean MODULE.lean`. All 44 module logs were empty, and the 44 modules took 148.4 seconds in total. The slowest module, `Hardness`, took 12.80 s; the largest peak memory was that of `BuildGadget`, 3,330,380 KB. The new modules `WeftCliqueWide`, `WeftReductionWide` and `BuildWeftCliqueWide` took 3.58 s, 8.39 s and 2.41 s, with peaks of 2,097,332 KB, 2,035,584 KB and 2,065,560 KB. Every copied input was compared byte for byte with the worktree after the run.
3. Ran `lean --trust=0 -s 65536 -DwarningAsError=true HasseTreedepthAudit.lean`. Build and audit passed at 14:02:21 UTC. The audit makes 102 explicit `#print axioms` queries:
   * 98 returned exactly `[propext, Classical.choice, Quot.sound]`, among them the new `w1Hard_clique`, `wcsReductionW`, `fptComputable_wcsMapW`, `pts_wcsMapW`, `wcsMapW_correct`, `wcsMapW_param_le`, `wcsMapW_size_le`, `wGraph_iff`, `clique_of_cnfEval_w`, `cnfEval_of_clique_w`, `digits_getD_eq_digit`, `pts_digits`, `pts_certFalseL`, `pts_WCertValidL`, `pts_slotCertL`, `pts_wAdjL`, `wAdjL_numD`, `pts_nfRows`, `map_wnumD_toList`, `toData_wGraph` and `pts_graphW`;
   * `isPrimeB_iff`, `Eval.det` and `foldProg_eval` use only `propext` and `Quot.sound`;
   * `gen_of_covers` uses no axioms.

   The audit also runs `collectAxioms` on every declaration of the 44 modules, private ones included, and rejects any axiom outside this list. Its computability check printed `gadget poset of one edge, r = 1, p = 5: 42 elements, 611 order relations; depth-two instance of one positive literal, k = 1: 6 vertices, clique size 5; the same circuit at budget three, k = 1: clique size 6563`. Its checks of the trial division, the number of queries for `k = 1`, the Clique instance of one edge, the depth-two instances for `k = 1` and `k = 0`, the circuit without gates, the circuit of weft two, and the circuit without gates at budget three passed.
4. Ran `leanchecker --fresh -v MathProofs.HasseTreedepth`. It imports the umbrella and replays every constant of its import closure, Mathlib included, into an empty kernel environment. The replay passed at 14:07:59 UTC with exit 0, after 5 minutes 33.34 seconds, with peak resident memory 3,323,856 KB. A replay of the nonexistent module `MathProofs.HasseTreedepth.Missing` was refused with exit 1.

| Project modules in the import graph | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| Counting reduction, with the umbrella | 18 | 1,370 | 1,092 |
| Fellows et al. | 5 | 417 | 301 |
| The corollary, with the normal form, the reductions to Clique at every depth and their running times | 21 | 3,246 | 2,169 |
| `HasseTreedepth` in all | 44 | 5,033 | 3,562 |

```text
modules=44 declarations=5033 theorems=3562 axioms=#[propext, Classical.choice, Quot.sound]
```

The 43 modules, the umbrella and the audit (23,223 lines) contain no `sorry`, `admit`, `native_decide` or `unsafe`, and no `axiom` declaration; the word `axiom` occurs in the audit's `#print axioms` queries and its error message, and in docstrings. Every declaration added in this tranche is inside `namespace HasseTreedepth` (most also inside `Param`), so it adds no root-level name and no name to a namespace of Mathlib; the three first-tranche names that repeat root-level Mathlib names (`HasseTreedepth.Rel`, `HasseTreedepth.Balanced`, `HasseTreedepth.rank_le`) are unchanged. A check on the environment of the run found that every one of the 5,033 project declarations is in the namespace `HasseTreedepth` or has an internal name. The verification changes pass `git diff --check`.

#### The record of the earlier verification (tranche formalize6, head `0640e84bfc`)

The following is the record of 18 December. It is superseded for the current head by the run above.

Verified on nibbles, 18 December 2026 UTC, from 10:01:03 to 10:06:51, on the sources at head `0640e84bfc4e8905f08b9219202f2c9a2813f3e0`; the commits made after the run change no Lean input. **Lock.** The global `/tmp/math-lean-build.lock` was held by another lane when the run was ready at 09:22:48 UTC. The run waited for it, without a private fallback, and acquired it at 10:01:03 UTC, after 38 minutes 15 seconds. The fresh build, the audit and the replay held it from 10:01:03 to 10:06:51 UTC and released it; it was free at the next probe. Other lanes were building concurrently; before each step this run waited for at least 8 GiB of available memory, since other lanes hold swap full and available memory is the guard. The smallest sample of available memory at a check was 21,714,456,576 bytes. The free space on the root filesystem was 217,945,899,008 bytes when the lock was acquired and 217,874,731,008 bytes at the end, above the 100 GiB floor. Build outputs went to session scratch. No fetched scripts or hooks ran; the note's `check.sh` and Python replays were not executed. Local verification was independent of GitHub Actions. The development compiles of the changed modules, one process at a time, ran before this without the lock.

1. Used elan Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The dependency libraries came read-only from an existing project checkout on nibbles. All nine of its dependency checkouts matched `lean/lake-manifest.json` and were clean. The SHA-256 list of all 9,049 dependency `.olean` files was identical before and after the run; its digest (per-file SHA-256, then the SHA-256 of the sorted list) was `213829b866cbfd62800672dc8ec64c488dac73a7fe04e19f95f4ddd9fd3cd7e3`, as in the earlier records.
2. Copied the 40 modules, the umbrella, the audit and the pin files into a fresh directory. Compiled from an empty output tree in import order, in 41 invocations, with only that tree added to `LEAN_PATH`. Each invocation used `lean -j2 --trust=0 -s 65536 -DwarningAsError=true -R . -o OUT/MODULE.olean -i OUT/MODULE.ilean MODULE.lean`. All 41 module logs were empty, and the 41 modules took 93.7 seconds in total. The slowest module, `BuildGadget`, took 8.47 s; the largest peak memory was also that of `BuildGadget`, 3,346,064 KB. The new module `BuildWeftClique` took 7.50 s with a peak of 2,237,792 KB. Every copied input was compared byte for byte with the worktree after the run.
3. Ran `lean --trust=0 -s 65536 -DwarningAsError=true HasseTreedepthAudit.lean`. Build and audit passed at 10:02:44 UTC. The audit makes 82 explicit `#print axioms` queries:
   * 78 returned exactly `[propext, Classical.choice, Quot.sound]`, among them the new `fptComputable_wcsMap`, `wcsReduction`, `w1Hard_clique_of_three`, `fpt_of_w1_three`, `pts_wcsMap`, `pts_profsAt`, `pts_ndescL`, `pt_adjD`, `toData_wcGraph`, `map_numD_toList`, `tRuns_foldl` and `PT.foldl`;
   * `isPrimeB_iff`, `Eval.det` and `foldProg_eval` use only `propext` and `Quot.sound`;
   * `gen_of_covers` uses no axioms.

   The audit also runs `collectAxioms` on every declaration of the 41 modules, private ones included, and rejects any axiom outside this list. Its computability check printed `gadget poset of one edge, r = 1, p = 5: 42 elements, 611 order relations; depth-two instance of one positive literal, k = 1: 6 vertices, clique size 5`. Its checks of the trial division, the number of queries for `k = 1`, the Clique instance of one edge, the depth-two instances for `k = 1` and `k = 0`, the circuit without gates and the circuit of weft two passed.
4. Ran `leanchecker --fresh -v MathProofs.HasseTreedepth`. It imports the umbrella and replays every constant of its import closure, Mathlib included, into an empty kernel environment. The replay passed at 10:06:49 UTC with exit 0, after 4 minutes 4.99 seconds, with peak resident memory 3,330,772 KB. A replay of the nonexistent module `MathProofs.HasseTreedepth.Missing` was refused with exit 1.

| Project modules in the import graph | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| Counting reduction, with the umbrella | 18 | 1,370 | 1,092 |
| Fellows et al. | 5 | 417 | 301 |
| The corollary, with the normal form, the reduction from depth two and its running time | 18 | 2,842 | 1,867 |
| `HasseTreedepth` in all | 41 | 4,629 | 3,260 |

```text
modules=41 declarations=4629 theorems=3260 axioms=#[propext, Classical.choice, Quot.sound]
```

The 40 modules, the umbrella and the audit (19,979 lines) contain no `sorry`, `admit`, `native_decide` or `unsafe`, and no `axiom` declaration; the word `axiom` occurs in the audit's `#print axioms` queries and its error message, and in docstrings. Every declaration added in this tranche is inside `namespace HasseTreedepth` (most also inside `Param`), so it adds no root-level name and no name to a namespace of Mathlib; the three first-tranche names that repeat root-level Mathlib names (`HasseTreedepth.Rel`, `HasseTreedepth.Balanced`, `HasseTreedepth.rank_le`) are unchanged. A check on the environment of the run found that every one of the 4,629 project declarations is in the namespace `HasseTreedepth` or has an internal name. The verification changes pass `git diff --check`.

#### The record of the earlier verification (tranche formalize5, head `d81e4106bd`)

The following is the record of 17 December. It is superseded for the current head by the run above.

Verified on nibbles, 17 December 2026 UTC, from 20:24:07 to 20:31:26, on the sources at head `d81e4106bd1729ae66cf9705c2a3baa17c6f0a18`; the record commit made after the run changes no Lean input. **Lock.** The global `/tmp/math-lean-build.lock` was free when the run started. The fresh build, the audit and the replay held it from 20:24:07 to 20:31:26 UTC and released it. No private lock, no deviation. Other lanes were building concurrently; before each step this run waited for at least 8 GiB of available memory, since other lanes hold swap full and available memory is the guard. The smallest sample of available memory at a check was 15,023,910,912 bytes. The smallest free-space sample on the root filesystem was 232,429,658,112 bytes, above the 100 GiB floor. Build outputs went to session scratch. No fetched scripts or hooks ran; the note's `check.sh` and Python replays were not executed. Local verification was independent of GitHub Actions. The development compiles of the new modules, one process at a time, ran before this without the lock.

1. Used elan Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The dependency libraries came read-only from an existing project checkout on nibbles. All nine of its dependency checkouts matched `lean/lake-manifest.json` and were clean. The SHA-256 list of all 9,049 dependency `.olean` files was identical before and after the run; its digest (per-file SHA-256, then the SHA-256 of the sorted list) was `213829b866cbfd62800672dc8ec64c488dac73a7fe04e19f95f4ddd9fd3cd7e3`, as in the earlier record.
2. Copied the 39 modules, the umbrella, the audit and the pin files into a fresh directory. Compiled from an empty output tree in import order, in 40 invocations, with only that tree added to `LEAN_PATH`. Each invocation used `lean -j2 --trust=0 -s 65536 -DwarningAsError=true -R . -o OUT/MODULE.olean -i OUT/MODULE.ilean MODULE.lean`. All 40 module logs were empty, and the 40 modules took 109.6 seconds in total. The slowest module, `Hardness`, took 12.34 s; the largest peak memory was that of `BuildGadget`, 3,399,616 KB. Every copied input was compared byte for byte with the worktree after the run.
3. Ran `lean --trust=0 -s 65536 -DwarningAsError=true HasseTreedepthAudit.lean`. Build and audit passed at 20:25:59 UTC. The audit makes 72 explicit `#print axioms` queries:
   * 68 returned exactly `[propext, Classical.choice, Quot.sound]`, among them the new `prof_one_big`, `prof_two_big`, `prof_le_two_output`, `clique_of_cnfEval`, `cnfEval_of_clique`, `wcGraph_iff`, `wcsMap_correct`, `wcsMap_param_le`, `wcsMap_size_le`, `wcsReductionOf`, `w1Hard_clique_of_three` and `fpt_of_w1_three`;
   * `isPrimeB_iff`, `Eval.det` and `foldProg_eval` use only `propext` and `Quot.sound`;
   * `gen_of_covers` uses no axioms.

   The audit also runs `collectAxioms` on every declaration of the 40 modules, private ones included, and rejects any axiom outside this list. Its computability check printed `gadget poset of one edge, r = 1, p = 5: 42 elements, 611 order relations; depth-two instance of one positive literal, k = 1: 6 vertices, clique size 5`. Its checks of the trial division, the number of queries for `k = 1`, the Clique instance of one edge, the depth-two instances for `k = 1` and `k = 0`, the circuit without gates and the circuit of weft two passed.
4. Ran `leanchecker --fresh -v MathProofs.HasseTreedepth`. It imports the umbrella and replays every constant of its import closure, Mathlib included, into an empty kernel environment. The replay passed at 20:31:22 UTC with exit 0, after 5 minutes 17.39 seconds, with peak resident memory 3,308,808 KB. A replay of the nonexistent module `MathProofs.HasseTreedepth.Missing` was refused with exit 1.

| Project modules in the import graph | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| Counting reduction, with the umbrella | 18 | 1,370 | 1,092 |
| Fellows et al. | 5 | 417 | 301 |
| The corollary, with the normal form and the reduction from depth two | 17 | 2,404 | 1,520 |
| `HasseTreedepth` in all | 40 | 4,191 | 2,913 |

```text
modules=40 declarations=4191 theorems=2913 axioms=#[propext, Classical.choice, Quot.sound]
```

The 39 modules, the umbrella and the audit (17,667 lines) contain no `sorry`, `admit`, `native_decide` or `unsafe`, and no `axiom` declaration. The word `axiom` occurs only in an error message of the audit. Every declaration added in this tranche is inside `namespace HasseTreedepth` (most also inside `Param`), so it adds no root-level name and no name to a namespace of Mathlib; the three first-tranche names that repeat root-level Mathlib names (`HasseTreedepth.Rel`, `HasseTreedepth.Balanced`, `HasseTreedepth.rank_le`) are unchanged. A check on the environment of the run found that every one of the 4,191 project declarations is in the namespace `HasseTreedepth` or has an internal name. The verification changes pass `git diff --check`.

#### The record of the earlier verification (tranche formalize4, head `fc9c6073e1`)

The following is the record of 16 December, kept for its account of the leaked lock. It is superseded for the current head by the run above.


Verified on nibbles, 16 December 2026 UTC, from 22:45:49 to 22:55:47. **Lock deviation.** The global `/tmp/math-lean-build.lock` was found leaked: `/proc/locks` showed an exclusive flock owned by PID 1975502, which is dead (`kill -0` fails, `/proc/1975502` absent, no zombie), and a definitive inode scan of every fd of every process found no live holder. After a 25-second attempt to acquire the global lock failed, this lane proceeded under a **private lock file** in its session scratch; it did not remove or force the global lock. The leak is reported in `nibbles-20261216-224400-buildlock-leak` (the designated `~/projects/fleet-harness/reports/` path was not writable from this lane's confinement, so a copy is in the lane scratch). Other lanes were building concurrently; before each step this run waited for at least 8 GiB of available memory. It did not require the earlier tranche's 4 GiB free-swap threshold, because other lanes held swap full; available memory stayed above 11.7 GiB throughout and the replay peaks near 3.2 GiB. The smallest sample of available memory at a check was 12,582,830,080 bytes. The smallest free-space sample on the root filesystem was 264,350,552,064 bytes, above the 100 GiB floor. Build outputs went to session scratch. No fetched scripts or hooks ran; the note's `check.sh` and Python replays were not executed. Local verification was independent of GitHub Actions.

1. Used elan Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The dependency libraries came read-only from an existing project checkout on nibbles. All nine of its dependency checkouts matched `lean/lake-manifest.json`. The SHA-256 list of all 9,049 dependency `.olean` files was identical before and after the run; its digest (per-file SHA-256, then the SHA-256 of the sorted list) was `213829b866cbfd62800672dc8ec64c488dac73a7fe04e19f95f4ddd9fd3cd7e3`. This differs from the earlier tranches' recorded digest only by the hashing method; the before/after identity and the 9,049 count are the invariant, and both hold.
2. Copied the 36 modules, the umbrella, the audit and the pin files into a fresh directory. Compiled from an empty output tree in import order, with only that tree added to `LEAN_PATH`. Each invocation used `lean -j2 --trust=0 -s 65536 -DwarningAsError=true -R . -o OUT/MODULE.olean -i OUT/MODULE.ilean MODULE.lean`. All 37 module logs were empty. The slowest module, `BuildGadget`, took 16.06 s, and it also had the largest peak memory, 3,329,968 KB. Every copied input was compared byte for byte with the worktree after the run.
3. Ran `lean --trust=0 -s 65536 -DwarningAsError=true HasseTreedepthAudit.lean`. Build and audit passed at 22:47:35 UTC. The audit makes 60 explicit `#print axioms` queries:
   * 56 returned exactly `[propext, Classical.choice, Quot.sound]`, among them the new `prof_ok`, `prof_total`, `prof_output` and `profGate_nodeOK`;
   * `isPrimeB_iff`, `Eval.det` and `foldProg_eval` use only `propext` and `Quot.sound`;
   * `gen_of_covers` uses no axioms.

   The audit also runs `collectAxioms` on every declaration of the 37 modules, private ones included, and rejects any axiom outside this list. Its computability check printed `gadget poset of one edge, r = 1, p = 5: 42 elements, 611 order relations`. Its checks of the trial division, the number of queries for `k = 1` and the Clique instance of one edge passed.
4. Ran `leanchecker --fresh -v MathProofs.HasseTreedepth`. It imports the umbrella and replays every constant of its import closure, Mathlib included, into an empty kernel environment. The replay passed at 22:55:47 UTC with exit 0, after 8 minutes 1.67 seconds, with peak resident memory 3,239,848 KB. A replay of the nonexistent module `MathProofs.HasseTreedepth.Missing` was refused with exit 1.

| Project modules in the import graph | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| Counting reduction, with the umbrella | 18 | 1,370 | 1,092 |
| Fellows et al. | 5 | 417 | 301 |
| The corollary, with the weft-one normal form | 14 | 1,937 | 1,221 |
| `HasseTreedepth` in all | 37 | 3,724 | 2,614 |

```text
modules=37 declarations=3724 theorems=2614 axioms=#[propext, Classical.choice, Quot.sound]
```

The 36 modules, the umbrella and the audit (14,147 lines) contain no `sorry`, `admit`, `native_decide` or `unsafe`, and no `axiom` declaration. The word `axiom` occurs only in an error message of the audit. Every declaration added in this tranche is inside `namespace HasseTreedepth` (most also inside `Param`), so it adds no root-level name; the three first-tranche names that repeat root-level Mathlib names (`HasseTreedepth.Rel`, `HasseTreedepth.Balanced`, `HasseTreedepth.rank_le`) are unchanged. A check on the oleans of the run found that every one of the 3,724 project declarations is in the namespace `HasseTreedepth` or has an internal name. The verification changes pass `git diff --check`.

## Paper

[Reproduction instructions](preprints/hasse-treedepth-hardness/README.md) give the Tectonic build. The source is LaTeX and uses only packages in Tectonic's cached bundle, so the build needs no network. Two fresh builds with Tectonic 0.17.0, `--only-cached --untrusted`, `SOURCE_DATE_EPOCH=1797379200` and an empty fontconfig file, on 19 December 2026 at 09:59 UTC, produced identical ten-page PDFs, and the committed file is that PDF. As in the earlier tranches, these light builds used the recipe's `LOCK` parameter with a private lock file in the session scratch; only the Lean build above used the global lock. The builds used the existing Tectonic 0.17.0 binary of the local tool cache, with no install or download. Poppler parsed the PDF 1.5 file and rendered the pages without errors. All 21 fonts are embedded Type 1C subsets. Tectonic reported no warnings on standard output or standard error, and its log has no overfull or underfull boxes. The pages carrying changed text (the first, second, eighth, ninth and tenth) were inspected. The page count stays at ten: the abstract was reworded, the introduction and Section 6 were changed where they described the hypothesis, and Section 6 gained the paragraphs "From the normal form to Clique: every depth" and "The running time of the map at every depth"; the date of the preprint is 19 December 2026.

| Artifact | SHA-256 |
|---|---|
| [paper.tex](preprints/hasse-treedepth-hardness/paper.tex) | `bb9659f341437ea8b0e55efb89df9d059ff8dcb9aa75a155602181efade87d1f` |
| [paper.pdf](preprints/hasse-treedepth-hardness/paper.pdf) | `84d0af2cc4ac81e9279824af4fe9a3f92ff7ad9f2e85bff3628e91e07da10fa8` |

## Scope

The theorem is the full counting reduction for every finite simple graph and every `r ≥ 1`; it does not assume that `r` divides the number of vertices. Its height bound `3r + 9` improves the note's `3r + 11`. The treedepth bound equals the note's `2r + 6 + r·d'` with `d' = max(d, r − 1)`, the treedepth after padding. The reduction is a Turing reduction with polynomially many queries and is not parsimonious.

The corollary is stated for the uniform notion of fixed-parameter tractability: the functions `f` in the time bounds and the parameter bounds of reductions are arbitrary, and Lean does not track whether they are computable. Its conclusion is the inclusion of W[1] in FPT within the cost model, the nontrivial half of FPT = W[1]. No claim is made about #W[1]-hardness, feedback vertex set, or treedepth of the comparability graph.

The reduction from the circuits of weft at most one to Clique is proved at every depth; its correctness, its bounds and the polynomial running time of its map hold in every cost model. For the circuits of depth at most two a graph with fewer vertices is proved as well. So Clique is W[1]-hard in every cost model and `fpt_of_w1` has no input besides the counting algorithm, the premise of the corollary. The reduction is the one of Downey and Fellows in its two steps, the weft-one normal form and a Clique instance built from it; the graph for the second step is the one described here, with a certificate level for each clause and each tuple of places. Its size is a function of `k` and `d` times a power of `n` whose exponent grows with `d`, `3 · 2 ^ d` and more, so it is FPT for each fixed depth and not practical.
