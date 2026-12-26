# PR #181 · Exact polynomial-space directed TSP with a structured core

**PARTIAL.** Lean proves an attained optimum for every supplied core size. The main and overlay schedules now start from variable-length bit strings. Lean checks their time estimates and polynomial storage with Boolean programs and assigned control costs. Every stored program, the signed matcher included, is now generated from one set of gate constructions, from widths or from label and port orders, and has compiled code. One command on Boolean cells decodes the binary depth and budget, runs the recognition search and, on success, passes the found mask through the detector and the interface circuit to the ports of the optimization schedule. Another cell command runs the midpoint evaluator of that schedule at every depth, from a packed price table, a letter mask and two endpoints, within a polynomial multiple of the number of calls of its recursion. A third continues after the search. It counts the found core, chooses between the optimization schedule and the one-path fallback by chains of tests, and runs the fallback on cells. The one-path fallback now fills every depth slot. This gives unconditional recovery at fallback cost when a core fits. The faster structured schedule remains incomplete on cells. The five rates apply to schedule ticks up to polynomial factors. Without a supplied core, types or tables, Lean now recognizes a one-sided typed core with at most $a$ row types from the prices alone, proves its failure case and its call bounds, and composes it with one optimization on the original prices. It also proves the common estimate of the three more restrictive tables, their pre-overhead bases at 90% core, the count of profile tables, and the after-slack bases $1.85/1.875/1.995$ for the leading sum times the profile count and the recursion overhead. Uniform bit complexity, the outside-parameter method and the restricted cover/matching/transport/color specializations remain open. For a fixed type map the rectangle and triangle tests are a generated program; for an unknown type map the agreement test of each guess is one too, and the deletion search with it runs once per guess inside one enumeration level per component of the guess on the cell machine, within the number of guesses times the steps of one search plus one overhead per level. That search fails exactly when the abstract search over guesses fails. Where the target has at most $2a$ labels the recognizer enumerates exact-size sets and type maps; on cells this enumeration is a search over candidates, each a choice of $k$ positions and one type per position tested by a generated Boolean program, run inside one enumeration level per position and per type. It fails exactly when the abstract enumeration fails, otherwise returns a typed core of exactly $k$ labels, and takes at most $(n+1)^k(a+1)^k$ times the steps of one candidate plus one overhead per position. The composition of the typed recognizers with the optimization on cells remains open. A construction model now charges the construction of a program from its blueprint on cells: a command fixed by the instruction bound and two widths writes the dense code of the program, one block per bit of its image, within the fifth power of the largest dimension plus two and no cell besides blueprint and code; a written code store determines the program; and the candidate test, the fixed-map engine, the walk oracle, the detector, the interface circuit, the matcher, the guard, the sum and minimum programs, the selection step and the engine of one guess are constructed within the time of their gate bounds. The construction of a command tree is charged in the same model: a cell command fixed by a bound on the nodes, two widths and a room of cells writes the image of a command, one slot per node in preorder, from its blueprint in one block per bit and no other cell; the written cells determine the command among those of at most that many nodes, loop bounds below $2^v$ and cells in the room; and each of the seven cell commands lies in a room of cells bounded in its dimensions and is laid out within its code bound and a width of its dimensions and constructed within the fifth power of the largest of the room bound, that code bound and that width plus two. The blueprints are now written on cells as well. A command fixed by a program, the instruction bound, the two widths and the input order writes the numbers of the inputs, then the blueprint of the program in one gate per bit, then, by the emitter, its image, from every store, within the sixth power of the largest dimension plus two, and the written cells determine the program. A second writer is fixed by the two types, the instruction bound, the two widths and the input order alone and writes the blueprint from a description of the program on cells, one gate per tag, table and register bit and one per input per bit of an input's number, within three steps per bit more than there are inputs. A command fixed by a command tree, the node bound, the two widths, the layout and the numbering writes the numbers of the lines of a room, then the blueprint of the nodes in one gate per bit, then its image, from every store within the sixth power of the largest of the room's size, the node bound and the width plus two; each of the seven cell commands is assembled from its room within the sixth power of the largest of its room bound, code bound and width plus two. A binary arity now drives a fold image writer. Binary loop bounds and one-hot addresses drive a fixed command template. Individual gate instructions and command nodes can be fetched from a stored image by binary address. A bounded binary selector now writes arithmetic images by width, numbered candidate tests by position count and relocated commands of varying shape. The candidate port table now uses one maximum rank sequence and the same decoder as the relocated gates. A second writer shifts the stored payload in place from a binary dimension for any affine port count. A bounded table also selects the numbered candidate image from five binary dimensions sharing one decoder workspace. Uniform generation from dimensions and execution from images for the full solver remain open. A stored form with calls now keeps the net of the search, of the guess search, of the front end and of the recovery once per body instead of once per level: its main command has no gate of that net and calls one stored body per net, bound to the level's cells, and inlining the calls gives the command exactly, so the earlier simulations apply. An extension of the cell machine now executes calls directly, with one additional step per dynamic invocation. The compact recovery stores one fallback for all depth slots and the direct branch. An inner representation shares two arithmetic bodies across the midpoint recursion and all fallback predecessors. Keep the draft open.

[Paper](preprints/atsp-additive-core/paper.pdf) · [Source](preprints/atsp-additive-core/paper.tex) · [Proof map](lean/docs/atsp-additive-core.md) · [Library](lean/MathProofs/ATSPCore.lean) · [Audit](lean/ATSPCoreAudit.lean) · [Dossier](research/reports/2026-11-29-additive-core-tsp/README.md)

## Statements checked against the claim

The primary [factor report](research/reports/2026-11-29-additive-core-tsp/minplus-factor-core-tsp.md) has SHA-256 `7331e583979955b00b26c5abc3a1117f3a57a725153913ccb4d82d5c9f6e6259`. It asks for the optimum cost of a single Hamiltonian directed cycle in a complete loopless graph. All input weights are signed binary integers. Only internal arcs of the supplied core are constrained. The core has $p$ labels, the outside has $m$ and $n=p+m$. The factor width is $a$. Forbidden entries are allowed, with a finite attaining option on each physical arc. Any row and column shifts must also be applied to the crossing arcs. Neither unrestricted TSP nor general factor discovery is claimed.

For $n\ge 2$, $a\ge 1$ and $p\ge 2m$, the main target is deterministic time $\binom{p}{m}36^m 2^{O(\log^2(m+1))}(n+a+1)^{O(a)}\operatorname{poly}(N)$ and polynomial space in the input bit length $N$. The separate fixed-width $2^{O(m)}\operatorname{poly}(N)$ claim has no lower bound on the core fraction. In both cases the factor eligibility of a pair at a port must be the conjunction of row and column eligibility. Arbitrary independent prohibitions on individual pairs at the same port could invalidate the swap proof.

The [overlay report](research/reports/2026-11-29-additive-core-tsp/minplus-dag-core-tsp.md) permits an exceptional price on a supplied directed acyclic graph of depth $L$. Its SHA-256 is `f99dc91611a197752936050e976e3c659258ce40d07855952d9ab40d656b26f3`. The verification uses the equivalent walk condition that no walk of $L+1$ edges exists. Positive-length walks can repeat labels. A directed cycle would admit walks of arbitrary length. For a unit base with zero exceptional prices on a directed matching between disjoint sets, `matching_rank` gives a lower bound of one pure factor per matched pair. It assumes no direct option on the submatrix, zero matched prices and crossed prices at least one. The lower bound follows by adding the two crossed inequalities for a hypothetical shared factor.

### Original formal scope

The original modules establish diagonal and tilt estimates, selected strict rational comparisons, balance of typed margins, pair and triple costs at a concatenation, a shift count, triangle and rectangle identities, and local deletion arguments. In particular, `factorCost_witness` assumes an attaining factor at every position and chooses them simultaneously. `factorCost_lowerBound` assumes each available cost dominates the original charge. Neither concludes the existence of a connected optimum, a solver or a resource bound. The original files have no complete tour theorem.

### Main conclusion and hypotheses

The new entry point is [Dispatch](lean/MathProofs/ATSPCore/Dispatch.lean). For finite label and port types, `Answer w x` requires `x = some 0` at $n\le 1$. At $n>1$ it requires an actual integer, a single-cycle permutation whose sum of original prices is that integer, and a lower bound on every single-cycle permutation. It specifies the optimum **cost**. It does not return a tour.

- `factor_dispatch` assumes just the off-diagonal `Factors` promise on the supplied core. `dispatch_correct` instead assumes the supplied overlay represents the prices and has no internal walk of $L+1$ steps. Neither theorem needs an optimization oracle or an additional promise of feasible guesses.
- For $p>(L+1)m$ the streamed solver uses physical covers and signed assignment. `Stream.overlay_optimum` proves the result in this regime. `Stream.plain_optimum` directly covers $p\ge2m$, including $m=0$. `Fallback.optimum` handles arbitrary signed prices for $n>1$ using the same path recursion with one anchor and one guessed predecessor. `Fallback.calls` bounds the word calls by $(n-1)4^{n-1}(1+8n)^{\lceil\log_2 n\rceil}$. This fallback alone gives no fixed-width single-exponential bound in $m$ for large cores.
- `clamp_walks` proves that capping a binary depth at $n-1$ preserves the walk test on every subset. `clamped_failure` and `clamped_nodes` transfer the decision and search bound. `recover_spec` first tests for a core obtainable within the deletion budget when factors are supplied globally. Failure returns `none`. Success invokes one optimization on **all** labels and gives `Answer`.
- `Typed.recoverCore` needs no supplied core, type map or tables. It recognizes a one-sided typed core with at most $a$ row types from the prices alone within the deletion budget and runs one optimization on all labels. `Typed.recoverCore_spec` proves the optimum when such a core fits and `none` otherwise. The recognition results count calls of an abstract search; no bit cost is charged for one call.
- For a fixed type map the rectangle and triangle tests are the generated engine `typedNet`, with at most `typedCost n b` instructions, a polynomial in the labels and the price width. `cell_typed` runs the deletion search with it on Boolean cells: the answer agrees with `Typed.recognize`, after at most $(7n+7)(d+1)4^d(g+8n+12)+n+1$ steps for $d=\min(m,n)$ and $g$ the instruction bound, with the code and cells of the search command.
- With an unknown type map the agreement test of one guess is the generated engine `guessNet`, with at most `gOracleCost n (guessCost n a b)` instructions, a polynomial in the dimensions. `cell_guess` runs the deletion search for one guess on cells, and `cell_guessSearch` runs it once per guess inside one enumeration level per component of the guess. After at most `guessTime n a b m` steps, with at most `guessCmdCode n g a` commands and `guessCells n g d a` cells besides the inputs, the hit cell is clear exactly when `Typed.guessSearch` fails, and otherwise the result cells hold a typed core within the deletion budget. For $2a+m<n$ this is `Typed.recognizeCore` exactly. For $n\ge1$ the steps are at most $(n+1)^{2a+2}$ times `searchTime n a b m` plus one overhead per level.
- Where the target has at most $2a$ labels the recognizer enumerates exact-size sets and type maps. On cells this is a search over candidates: `TypedSmall` turns a set of $k$ labels with a type map into a candidate of $k$ positions and $k$ types and back, `TypedSmallGates` builds the candidate test `candNet`, with at most `candCost n k a b` instructions, a polynomial in the dimensions, and `cell_smallSearch` runs it once per candidate inside one enumeration level per position and per type. After at most `smallTime n k a b` steps, with at most `smallCode n k a b` commands and `smallCells n k a b` cells besides the inputs, the hit cell is clear exactly when `Typed.smallSearch` fails, and otherwise the result cells hold a typed core of exactly $k$ labels. For $2a+m\ge n$, with $k=n-m$ the labels outside the core, `cell_smallSearch_decides` proves the hit cell clear exactly when `Typed.recognizeCore` fails. For any $k$ the steps are at most $(n+1)^k(a+1)^k$ times the body plus one overhead per position, and for $k\le2a$ at most $(n+1)^{2a}(a+1)^{2a}$ times that much.

### Proof of exact costs

1. **Tour and assignment.** `Tour` is a permutation with only trivial invariant cuts. `tour_iff_reaches` proves the single-cycle condition. The off-diagonal minimum in `Network.represents` includes a lower bound for every available option as well as an attaining option. For a finite nontrivial vertex type and every integer $z$, `exact_relaxation` equates the existence of a tour costing at most $z$ with the existence of a connected assignment charged at most $z$. It permits nonminimizing port choices in the reverse direction. Switching the heads of two arcs at the same port preserves price and eligibility. Cutting across two cycles strictly reduces the number of invariant cuts. The resulting tour has no physical loop. `shifts` gives the constant price correction.
2. **Pinned links.** An assignment is covered if every label lies on a segment starting at a marked emitter. `small_witness` extracts at most $|A|-1$ directed links spanning the active ports $A$ of a marked tour. `pinned_connected` applies to *any* covered assignment with the same active set and witnessed links. It allows different physical choices on the remaining links. The coverage requirement rules out separate all-direct cycles. With $p>(L+1)m$, `count_direct` and `factor_exists` exclude a mark-free permutation. `certified_iff` proves exact threshold equivalence with the resulting existential certificate. In the plain case $L=0$ and the exceptional relation is empty.
3. **Recognition.** With factors supplied globally, a retained price above a feasible factor price forces an endpoint deletion. A price strictly below all available factor prices forces an overlay arc, including when no factor is available. `Network.admits_iff` proves these tests sufficient and necessary. `Network.failure` and `Network.success` certify failure or a returned core within budget. `search_size` bounds the number of recursive calls by $(m+1)(L+2)^m$. `recognized_iff` gives the tour equivalence on the original full matrix after a successful search, subject to the same core size condition. It does not optimize on the smaller retained matrix.
4. **Midpoint recursion.** `Word.correct` is a two-way comparison for arbitrary finite-state transitions with signed integer charges and forbidden steps. A run visits every letter exactly once between its two boundary states. Given $q\le 2^k$ it equates the returned threshold decision with literal run feasibility. `Word.calls_bound` proves $4^q(1+4R)^k$ for the full recursion count with $R$ states. This isolates the combinatorial recursion from the specific encoding of paths.
5. **Physical branches.** `physical_cut` takes the rows leading to the marked core prefixes and their image columns. Their differences identify exits and sinks. The remaining core columns form the suffix set. The cut satisfies $d\le m$, $d+s\le(L+1)m$ and $2d+s\le p$. `pin_tree` and `signal_support` retain each spanning link using at most one pinned path and at most $L+3$ prescribed assignment rows. `split_exact` and `combine_components` prove both extraction from a tour and recombination of independently priced solutions. A compatible pair has additive cost, covers every label and preserves the required links.
6. **Physical word.** `Packing.encode` and `Packing.decode` remove and restore successive rows and columns of rooted paths, including the final sink and the empty cover. Costs and prescribed endpoint pairs are preserved in both directions. `Packing.state_bound` gives at most $(d+1)(q+1)$ states for $q=m+s$ letters. `Packing.solve_iff` applies the midpoint theorem to the concrete transitions.
7. **Signed assignment.** A branch prescribes the target and option of every support row, plus an emitter for each active port. Unused ports are forbidden. `matching_iff` proves that taking the cheapest eligible remaining option for each row-column pair is exact. The square assignment permits missing edges and signed costs. `Hungarian.correct` proves the threshold specification for an alternating-tree solver, including detection of an empty boundary and exact optimality from tightness and dual feasibility. This formulation needs no throughput guesses or port copies.
8. **Streaming.** `Stream.optimize_eq` identifies the depth-first evaluations with the nested finite minima. It covers fixed-size physical subsets, active port subsets, sparse sequences of links, pins and locked rows, and recursive midpoint splits. `visible_iff` and `joins_iff` justify the bounded reachability tests for link support and connectivity. `Stream.choose_eq` and `Stream.choices_eq` are value equalities. Bounds on stack frames and counts below use separate recurrences.

### Resource estimates proved in Lean

Write $h=(L+1)m$ and $k=\lceil\log_2\max(1,(L+2)m)\rceil$. `Stream.total` counts matching invocations and recursive word calls, including repeated guesses. `Stream.total_bound` aggregates over $d,s$. Its explicit multiplier on a uniform bound for the branch term is

$$
H=(m+1)(h+1)\,2(n+a+1)^{17a(L+1)}\,2^{(2k+5)k}.
$$

For each $(d,s)$, `branch` is $\binom p{d+s}\binom{d+s}d\binom md4^{m+s}$. For $2h\le p$, $d+s\le h$, $d\le m$, `tilt` proves the symbolic inequality in any linearly ordered field for any $t>0$, including real tilts. `Stream.overlay_calls` uses rational $t>0$ and gives $\binom ph4^{m+h}(1+t)^h(1+1/(4t))^m H$. `Stream.plain_calls` gives $\binom pm36^m H$ for $p\ge2m$. `depth_one` gives $\binom p{2m}(14872/75)^m$ before overhead.

| Case | Minimum core | Base on the branch term | Eventual base on the two call counts including $H$ |
|---|---:|---:|---:|
| Plain | 90% | 1.959 | 1.960 |
| Plain | 75% | 3.950 | 3.951 |
| Plain | 74.7% | 3.995 | 3.998 |
| Depth one | 85% | 3.840 | 3.841 |
| Depth one | 94% | 1.967 | 1.968 |

`Stream.reported_calls` gives each bound as a rational base raised to $n$. Write $x=\lceil\log_2(n+1)\rceil$. A sufficient condition `Room` is $x\ge 2^{20}$ and $2^{20}ax\le n$. This is a conservative asymptotic threshold. `fixed_room` proves the condition eventually for every fixed width. `eventual_room` proves it under the quantified little-o condition that for each natural $C$, eventually $C a(n)x\le n$. For $L\le1$ the overhead is then bounded by $(1+1/4096)^n$, which fits the slack in each row.

- `Stream.nodes_bound` gives $1+2n\binom nk$ for a size-$k$ subset enumeration, counting pruned calls. `Stream.traversal_bound` gives $(2+2q)4^q(1+4R)^k$ for word recursion with subset traversal and $R\ge1$ states. `Stream.word_depth` bounds the corresponding sequential depth by $1+k(q+2)$.
- If every input price and factor entry has magnitude at most $B$, `edge_bound` allows $2B$ for the matching table. `packing_bound` and `word_bound` bound a successful word result by $qB$. `tour_bound` bounds the optimum by $nB$ when the original off-diagonal prices are bounded by $B$. Missing entries use separate availability flags.
- For $r$ rows and $u$ columns, `Hungarian.history_length` bounds the number of boundary scans by $r(u+1)$, also on failure. `Hungarian.scan_bounds` bounds the absolute value of each scanned dual label, pair sum and candidate slack by strictly less than $2^{2r(u+1)+u+b+3}$ for a table bounded by $2^b$. `Hungarian.edge_scans` applies this with one extra magnitude bit for the actual matching instance. The history is a mathematical trace for the proof.

### Boolean and storage refinements

**Model.** A program `Makes G k D` is a finite ordered instruction list of at most $k$ instructions, each with a Boolean truth table and two sources (input, prior register or constant), together with a proof that its outputs compute the wires of the bank $D$ from those of $G$. `Makes.compiled` evaluates it on the encoding of its domain. Truth functions of the whole instance are wire specifications. Each gate's operation and addresses are independent of that instance. `issue_exact` and `fire_exact` charge one tick and one retained register for each gate, then one tick and one register per output copy. The depth-first controller also charges bit tests and copies. `Run.seq` adds times and takes the maximum of the first peak and the second peak plus the retained bits. These are fixed-layout bounds with read-only inputs and code separate. They do not measure compilation, address arithmetic in a uniform simulator, or the work of Lean's evaluator.

**Global recognition.** Each class of input integers has $b+1$ bits, representing $[-2^b,2^b)$. `inputBits` counts the immutable input, including payloads at unavailable ports. `witness_spec` removes labels one at a time while failure persists. The final support is inclusion-minimal. The existing small-obstruction lemma therefore bounds its size by $L+2$ even on a repeated walk. `oracleNet` implements all comparisons, walk layers and deletions on bits for the label and port orders of `Enum`, as described below. Put $t=\min(L,n-1)$ with truncated subtraction, $d=\min(m,n)$ and let $g$ denote `obstructionGates n a b t`. `generated_recognition` proves that the controller with the generated program for these types, signed width and depth works for all input values and budgets, returning a feasible retained mask exactly when one exists. `recognition_resources` restates it for the canonical orders. It gives

$$
\text{ticks}\le (d+1)(t+2)^d(g+8n+12),\qquad
\text{peak bits}\le g+(d+1)(4n+10).
$$

The bound includes the unsuccessful branches. `after_search` proves correctness on the full matrix. `compose_search` charges one test and, only on success, a single optimization. Given time and peak bounds $u,q$ for that continuation on feasible masks, the composite time is at most the search bound plus $1+u$ and the peak is at most the maximum of the search bound for space and $n+1+\max(1,q)$. The recovery schedule below supplies concrete continuation charges for the actual mask, including the cost of producing a tagged result on failure.

**Recognition on cells.** `Cells.Cmd` is a command language over a type of Boolean cells: a gate applies a two-input truth function to two cells and writes a third, commands run in sequence, a test branches on one cell, and a loop with a numeric bound repeats while a cell is set. `Cells.Runs` is its semantics. It charges one step per gate, test and loop test, and `Runs.det` proves it deterministic. `net_run` executes any instruction list of the Boolean model on cells. Register $t$ of `execute` is a fixed cell and an operand that counts back from the newest register names a fixed cell. Each instruction is therefore one gate and each output copy one more, the charge of `fire`. `traverse` now takes its scan order as an argument, and every recognition statement holds for all scan orders. `Cells.searchCmd` writes the depth-first search of `traverse` as one command. Each depth owns a static frame of five rows of $n$ cells, for the retained mask, the engine's answer, the pending labels, a one-hot cursor and a conjunction, and four flags. A scan step marks the first pending label, so the child search occurs once, inside the loop. `search_sim` starts from any store with a clear zero cell and the data on the input cells. The command stops with the success flag and returned cells encoding the value of `traverse` from the full mask, after at most $7n+7$ steps per tick plus $n+1$. For an engine with $|c|$ instructions, `search_code` bounds the code by $(d+1)(2|c|+24n+43)+2n+4$ commands and `search_room` bounds the cells mentioned besides the input by $|c|+n+2+(d+1)(5n+4)$. `cell_recognition` combines these with `generated_recognition`. For the generated engine the final store gives a feasible retained mask exactly when one exists, after at most $(7n+7)(d+1)(t+2)^d(g+8n+12)+n+1$ steps, with $g+n+2+(d+1)(5n+4)$ cells besides the input. The command names its cells directly, so no address arithmetic arises. `level_into` shows that the search at depth $j$ writes only registers, shared cells and the frames of depths up to $j$, never an input cell. Constructing the command and the engine is not charged.

**Front end on cells.** `Cmd.rename` moves a command to a larger store along an injective map of cells. `Runs.rename` gives the same run in the same number of steps on the renamed cells and leaves every other cell unchanged. `binaryCmd` decodes a little-endian word held in $j$ cells into a row of $k$ cells holding the saturated prefix $i<v$ of its value $v$. It clears the row, then for each bit from the most significant rewrites the row in place from the top position down, so each gate reads only positions that still hold the old prefix. `binary_run` gives the row after at most $k+2kj$ steps, and no register holds the number itself. `pickCmd` tests the first $k$ positions of such a row and runs the command for the first unset position, or for position $k$ when all are set. By `pick_run` this runs the command for $\min(v,k)$ after at most $k+1$ further steps. For word lengths $J$ and $K$, `Cells.frontCmd` decodes the depth into $n-1$ cells and the budget into $n$ cells and runs `searchCmd` with the generated engine for $t=\min(L,n-1)$ and $d=\min(m,n)$ through two chains of tests. If the success flag is set, it then runs `detectNet` and `Emit.wiring` on cells, reading the data and the found mask where the search left them. `front_run` starts from any store with a clear zero cell and the data on the input cells. The final store gives the value of `searchBits` for the decoded parameters, hence a feasible retained mask exactly when one exists. On success its ports decode to the packet and prices that `dispatchBits` passes to the optimization schedule for that mask. The zero cell, the data and the decoded depth row are unchanged at the end, so a continuation on cells can select its kit by the same chain of tests. The run takes at most $(7n+7)(d+1)(t+2)^d(g+8n+12)$ steps plus `frontFee`, which adds $n+2nJ$ and $n+2nK$ for the decodings, $2n+2$ for the tests, $n+2$ for the search outside its ticks and the success test, and `lowFee` $+\,n^2+$ `Emit.prep` for the detector, its output copies and the interface circuit. `front_code` bounds the code by `frontCode`: the two decoders, at most $(n+1)^2$ search commands in the two chains, each within the bound for depth $n$, and the two circuits. `front_room` bounds the cells besides the data and the two words by `frontCells`: shared registers within the sum of the three gate bounds, the shared cells and frames of the search, the two rows, a carry, $n^2$ arc cells and one cell per port. Both bounds are polynomial in the dimensions, and the code is linear in $J$ and $K$. `cell_front` combines the three. The command is fixed by the dimensions and the word lengths, and its construction is not charged.

**Midpoint evaluator on cells.** `CellScalar` holds a packed signed scalar of $b+2$ lanes in fixed cells. `unit_run` runs the generated sum and minimum programs of `Arithmetic b` on two such blocks with one gate per instruction and per output copy. `CellCounter` proves invariants for the counted loop and builds a binary counter on the letters of a mask. By `tick_run`, `visit_inj` and `visit_cover`, its passes visit distinct subsets of the mask and every subset. `count_run` writes the size of a subset in unary and `half_run` compares two such rows, which tests $|A|=\lfloor|S|/2\rfloor$. `pow_le_central` gives $2^q\le(q+1)\binom{q}{\lfloor q/2\rfloor}$, so the counter makes at most $q+1$ times as many passes as there are balanced subsets. `CellWord` lays out `WordCell`: the packed price table, shared registers and work cells, and for each depth a letter mask, one-hot endpoints, a packed result, a subset row, a row of pending midpoint states, a one-hot cursor, two unary rows and two flags. `evalCmd` at depth $0$ writes $0$ for the empty mask when the endpoints agree and the absent value otherwise. For a nonempty mask it reads the packed price of each single step from the table through the one-hot endpoints and keeps the minimum with the minimum program. At depth $j+1$ it runs the counter over the subsets of the mask and keeps the balanced ones. For each midpoint state, in the order of the states, it copies the arguments of both halves into depth $j$, runs depth $j$ on each, adds the two answers and folds the sum into the result. `eval_sim` starts from any store with a clear zero cell, the table holding `encodeStep b w` and the arguments of depth $j$. For $|S|\le n$, $|S|\le 2^j$ and a step bound $M\ge 0$ with $nM<2^b$, the command writes the packed value of `Word.solve w j S x y`. It changes only the shared work cells and the cells of depths up to $j$, never the zero cell, the table or its own arguments, and takes at most `cellTime` steps. By `cell_time` and `cell_time_pow` this is at most `callFee` times `Word.calls`, hence, for $|Q|\ge 1$, at most `callFee` $\cdot\,4^q(1+4|Q|)^j$ steps for $q=|S|$, where `callFee` is a polynomial in $|V|$, $|Q|$, $b$ and $n$. Each depth contains two copies of the depth below. `size_eval` bounds the code of depth $j$ by $2^j$ times a polynomial, which is polynomial at the least depth with $n\le 2^j$. `eval_room` bounds the cells besides the table by `wordCells`, linear in the depth. The command is fixed by the orders of letters and states, the arithmetic programs, $n$ and $j$, and its construction is not charged. The fallback below loads a table and the arguments of the evaluator on cells. Loading them for the optimization schedule from the ports that `cell_front` prepares, and the rest of that schedule, do not yet run on cells.

**Fallback and dispatch on cells.** `Fallback.hop` is the word of the fallback with the current label as the state: reading a label moves to it at the price of the arc. Unlike the packed word of `Fallback`, its transition table does not depend on the guessed predecessor. For each predecessor $v$ of the anchor $a$, `hop_feasible` shows that the hop word from $a$ to $v$ over the other labels admits exactly the costs that the packed word admits for the cut at $v$. Hence `path_hop` gives the same value `path w a v` at every depth $j$ with $n-1\le 2^j$, and `hopSolve_eq` and `hop_minimum` give the fallback optimum for every anchor. `minimum_unique` shows that the optimum value does not depend on the anchor. `Cells.fallCmd` loads the table of `encodeStep` for the hop word once, with one gate per lane of each entry. Lanes of an entry that moves to the label read copy the price digits and repeat the sign digit in the wider lanes. All other entries are cleared to the absent value. For each label $v\ne a$ it sets the arguments, runs `evalCmd` on the renamed word cells, adds the closing price $w(v,a)$ and keeps the minimum. `fall_run` starts from any store with a clear zero cell and the price digits on the price cells. For prices in $[-2^b,2^b)$, $n2^b<2^e$ and $n-1\le 2^j$ it writes the packed value of the hop fallback, which `hopSolve_eq` identifies with `Fallback.solve`. It takes at most `fallTime` steps: $n^3(e+2)$ for the table, $e+2$ to clear the kept value, and $n$ times the charge of one predecessor. That charge is $3n$ for the arguments, the evaluator's `cellTime`, and $2\,$`scalarGates`$\,+4(e+2)$ for the closing price, the two scalar programs with their output copies and the copy of the minimum. `fall_optimum` gives an attained minimum for $n\ge 2$. `fall_time_pow` bounds `fallTime` by a polynomial plus $n$ times `callFee`$\,\cdot\,4^{n-1}(1+4n)^j$. `fall_code` bounds the code by the table and one copy of the evaluator per label, and `fall_room` bounds the cells besides the prices by `fallCells`: those of the evaluator, the table and four scalar blocks.

`CellDispatch` places the front end, the fallback and a few selection cells in one store. `recoverCmd` runs `frontCmd`, then the continuation if a core was found. Otherwise it clears the answer block, which is the packed absent value. With at least two labels the continuation counts the found mask into a unary row with `countCmd`. Two chains of tests on the decoded depth row and that row write into a flag whether $(t+1)(n-|S|)<|S|$ for $t=\min(L,n-1)$, the test of `dispatch`. On the flag a chain of tests on the depth row runs the optimization kit for $t$. Otherwise the fallback runs with the first label of the order as anchor and reads the price digits from the data cells of the front end. With at most one label the continuation writes the literal zero. The generic command assumes the value and time contract `Optimizes`. Take an instance with $n\ge 2$ on the input cells and a mask $S$ that fits at depth $L$ with $(t+1)|V\setminus S|<|S|$, whose packet and prices are on the ports. From any such store the kit for $t$ must write the packed value of `Stream.optimize` for $S$ and $t$ into the answer block within $T(t)$ steps. Under this hypothesis `recover_run` starts from any store with a clear zero cell and the data on the input cells. The answer block then holds the packed value of `optimizeAfter` for the search answer of the decoded depth and budget. That value is optimal if a core fits and absent otherwise. The run takes the steps of `front_run` plus `contFee` and $T(t)$, where `contFee` adds $2n^2+4n+e+8$ for the count, the tests and the literal or absent value, and the fallback's `fallTime`. `recover_code` bounds the code by `frontCode`, the counter, the tests, $n$ kits of at most $C$ instructions and `fallCode`. `recover_room` bounds the cells besides the inputs by `frontCells`, `fallCells`, $3n+e+6$ selection cells and the cells of the kits. `cell_recover` combines the three for $e=b+\lceil\log_2 n\rceil+1$, $j=\lceil\log_2(n-1)\rceil$ and the generated arithmetic programs. The commands are fixed by the dimensions, the word lengths and the kits, and their construction is not charged.

**Concrete kit at fallback cost.** In `CellFallbackKit`, `fallback_optimizes` uses `fallFirst` at every capped depth. The fit gives a clean canonical overlay, and clamping preserves its walk condition. The core inequality then gives the streamed minimum. Both minima are for the original prices, so uniqueness identifies their packed values. The kit reads the loaded prices directly and ignores the prepared ports. Initializing the zero cell adds one step and two code nodes including sequencing. For $C=$ `fallCode n e n j + 2`, `fallFirst_size` bounds each kit by $C$ and `Cmd.card_cells_le_size_mul` bounds its cells by $3C$. With no kit hypothesis, `cell_recover_fallback` gives `recoverCode` with this $C$, at most $3nC$ extra cells in the recovery bound, and at most `1 + fallTime n e j` steps beyond the front end and `contFee`. This conservative sum counts both branches. In `CellShareFallbackKit`, `sLaidOut_recover_fallback` gives the shared layout with $W=3C$ and $v=$ `evalWidth o.items.length n`. The room is common to all kit depths. This earlier stored main repeats the fallback code. Neither the structured running time nor generation from encoded dimensions follows.

**Guards.** `Guard.guardNet` computes the two predicates `Stream.treeTest` and `Stream.linkTest` on the domain of bounded-sequence guesses, for the label and port orders of `Enum`. By `guard_program` it charges at most `guardFee n a` ticks and peak bits on every such input, including rejection. The ports carry the physical masks, links, pins and row prescriptions. Three cardinality tests are redundant on this domain by `small_size` and `setting_size`. The remaining tests include row visibility, jumps through a pin, active-port connectivity, emitter checks and pin endpoints. `reachBits` proves that unrolling to the ambient vertex count suffices even when the allowed mask changes. The guard theorem does not charge constructing or enumerating its inputs.

**Assignment.** `Chip.matchNet` takes the original network data and a square row/column guess, the active-port mask and locked-row prescription. The bound `Bounded N (2^b)` includes all stored entries, even padding. `port_count` counts the input bits. The circuit computes eligibility and each cheapest available charge, then chooses the least boundary slack with deterministic ties. `reduce_correct` justifies the padded $n(n+1)$ rounds, including frozen rounds on failure. The circuit stores equality tables for the matching and every re-rooted alternative. A factor sum costs at most $2^{b+1}$ in magnitude. From a $2^k$ bound a round preserves a $2^{k+2}$ bound on all dual labels. Differences of candidate slacks have magnitude at most $6\cdot 2^k$. The signed width parameter is $B=b+1+2n(n+1)+4$. The result has $B+1$ payload bits and a separate availability bit. The upper bound `matchFee n a b` on both ticks and peak bits includes edge-table construction, all pivot and owner selections, updates, final signed accumulation and result copies. Its definition is an explicit polynomial obtained by charging all the Boolean instructions. `match_size` bounds the instructions and `match_program` proves the contract. No assignment oracle is assumed.

**Path price and combination.** `evaluation` uses a bit-valued transition table and Boolean programs for signed addition and minimum. `packed_inj` gives unique decoding on the safe range. `path_resources` constructs the entire tagged table from direct prices, flags and pins for a fixed physical cut $P$. With $q$ letters, $R$ states and $q\le 2^k$, the table occupies $nR^2(n+b+2)$ bits. Setup and retention are included. In addition to setup, `path_bill` charges at most `visits P k * pathFactor n b` ticks and `(k+1)*pathFrame n b` live bits. `path_decision` connects the result to physical routing for proper pins. `price_pair` constructs a common program for a fixed cut, with the path and matching data supplied on Boolean ports. It bounds the time and storage for summing the two prices by `pairTime` and `pairSpace`, including sign extension, addition and simultaneous storage. This prices one prescription. The midpoint control uses abstract masks with a declared `maskFee n = 6*n+6` for each local control step. The single-step result below covers the selection predicates and updates on prepared ports. The rest of the controller still needs a bit implementation.

### From a prescribed cut to the whole schedule

The next results are in `ATSPCore.Meter`. For a run $r$ with a tagged signed output, `FitsRun r z w p` asserts correct packing of $z$, safety of its width, at most $wp$ ticks and at most $p$ working bits. Thus an exponential weight need never appear in a register. All sizes in the following estimates are bounds on mathematical observations of the run.

1. **Enumeration.** `sequence_bound` pays for all skips and updates on an alphabet of size $u$ to depth $j$, with weight $(u+1)^j$ even when multiple sequences produce the same object. `all_bound` uses $2^a$ for the active sets. `pick_bound` uses the binomial weight and includes the pruned nodes. `shape_iff` reduces validity on every generated cut to $2d+s\le p$ inside the numeric ranges. `skipped` proves the value of an entire failed layer is missing. `Pick.one_step` runs the program `Pick.stepProgram` for the zero and supply checks, the union with the pivot mask and the decremented unary demand within `maskFee`, given the masks and unary counters. It assumes prepared inputs, including the pivot.
2. **Actual guard sites.** `Kit` contains eight programs shared across all cuts. The first guard bit controls the row minimum and a single path calculation. The second gates the signed matcher at each prescription. `assign_ok`, `pricePins_ok` and `price_ok` include the failed guards, scalar minima, repeated settings, sign extension, summation and output storage. `ledger n a L` is the assigned charge for local control and storing a frame of masks and settings. It is $8((n+a+1)^2+n(a+1)n+a+a(L+3)+1)$.
3. **Transition layout.** Every exit is a column and every letter lies outside the columns. Thus the previous label at the head of a nonempty pending list distinguishes the unused exit from a previous letter. The length identifies the cursor. `slots` proves a bijection, with a single empty slot. `state_count` gives exactly $1+d(q+1)$ states. `layout_ok` tabulates by these positions. `read_ok` checks the two state keys, direct availability and pin condition, including the empty state. `route_ok` retains the current table while pricing its paths. There is no per-cut instruction list in `Kit`.
4. **Summation.** `visit_ok` handles the three physical selections and the word bound. `optimize_ok` covers the numeric loops, even when $m=0$. Put $G=$ `workCap n a b L k`, with $k$ as above. For any $B$ bounding `branch` for all $d\le m$, $d+s\le (L+1)m$, `resources` gives the packed value of `Stream.optimize` with
$$
 \mathrm{ticks}\ \le B\cdot\mathrm{extras}(n,a,L)\,2^{(2k+5)k}G,\qquad
 \mathrm{peak}\ \le G.
$$
The common maximum in `max_leading` is only used in the proof. `five_rates` bounds these ticks in each of the five rows by the final base to the power $n$ times $G$ under `Room`.
5. **Program storage.** `image_unique` encodes an ordered net with $i$ inputs, $o$ outputs and at most $g$ instructions in $g(5+2(i+g))+o(i+g)$ bits. The false pin uses the zero address, inputs and registers use one-hot addresses, and each occupied slot has a presence bit and a four-bit truth table. `program_size` gives an injective encoding of the whole kit in `programSize n a b` bits. The proof counts the eight programs separately from the working peak. Encoding capacity alone does not construct the programs.
6. **Quantifiers and input size.** `polynomial` bounds `budget` by $(N+2)^e$ with one exponent for all $n,a,b\le N$ and $m,L\le n$. This covers $G$ plus program storage and the fallback polynomial. For $n\ge2$ the padded size $N_0=n^2(b+1)+2na(b+2)$ majorizes $n,a,b$. Here $b$ is a magnitude parameter with absolute values at most $2^b$ for every stored charge, including padding. Internal signed inputs can use an extra sign-extension bit. `structured_time` chooses $e$ before the types and a kit before the core, factors and prices. For nontrivial labels, the plain promise and $2m\le p$, `PricedRun` certifies an attained minimum, safe packed output and
$$
 \mathrm{ticks}\le \binom pm36^m(n+a+1)^{17a}2^{(2k+5)k}(N_0+2)^e,\qquad
 \mathrm{peak}+\mathrm{programSize}\le (N_0+2)^e .
$$
For $2h\le p$, $L\le n$ and a representing overlay of depth at most $L$, `overlay_run` uses the same polynomial, replaces the leading factor by $\binom ph4^{m+h}(1+t)^h(1+1/(4t))^m$ for rational $t>0$, and uses exponent $17a(L+1)$ on $n+a+1$.

### Instruction generation and input preparation

Every program is built in the gate calculus of `Gates`. A bank is a family of available wires. `Makes.chain`, `both`, `pair`, `weaken` and `out` compose programs and keep stored wires available. `make`, `any` and `every` visit an index type in the order of `Enum`, so each instruction list is explicit. Constructions recurse only through `iterate` and `foldList`. Their motives are type families, so the specification data that they mention, such as integer tables and Hungarian states, is erased from compiled code. `Order.indices` uses numeric labels. Products, sums and optional labels have explicit orders. The abstract finite-type statements can also use an arbitrary enumeration. The separate formula language and its nine generator modules were removed. The audit checks that twelve named programs have compiled code: the arithmetic units, the guard, the matcher, the search engine and its bank, the detector, the interface circuit, the selection step, the kit and the cell commands of the recognition search, of the recovery front end and of the midpoint evaluator.

- `Circuit.arithmetic` constructs both programs at every width. The carry chain uses one copy of the preceding carry. The widened comparison, tag and selection gates handle absent operands, strict inequalities and ties. `unit_performs` proves the required semantics. The three arithmetic pairs in `Kit` are required to be these programs.
- `Meter.detectNet` tests $F_{ui}+K_{iv}-w_{uv}-1$ at sign position $b+2$ for each ordered pair. This is nonnegative exactly when the original price is strictly lower. Missing endpoints make a comparison vacuous. Conjunction over an empty port list accepts and the diagonal test then excludes loops. `generated_detector` gives the mandatory arcs and the gate bound used by `detector`.
- `Guard.guardNet` runs a connectivity flood over the ports and a visibility flood over port and label pairs, storing each round once, then evaluates the remaining tests on the stored rounds. `reachBits` saturates the floods at the ambient size. `guard_program` bounds the instructions and the two output copies by `guardFee n a`. A `Kit` requires its guard and its matcher to be `Guard.guardNet` and `Chip.matchNet` for some label and port orders, in addition to the generated arithmetic programs. `kit` builds one for the orders of `Enum` and `toolkit` uses the canonical orders. The orders are not stored, so `program_size` is unchanged.
- `Chip.matchNet` first stores the table of cheapest available charges, one election per row and column pair, then runs the padded schedule of `Rounds` and `Rows` on it. The rounds recurse through `iterate` and the rows through `foldList`. `tableSolve` sums the chosen prices and issues the missing tag.
- `oracleNet` decides cleanness of a retained set, storing each walk layer once. It then shrinks a failed set one label at a time in the order of `Enum` and reports the shrunken set unless the original set is clean. `oracle_run` gives the greedy witness for that deletion order and `oracle_size` keeps the bound `obstructionGates`. `witnessIn_spec` extends the obstruction properties to every deletion order listing all labels. `Implements` therefore asks for some such order, `oracle_implements` supplies it and `implements_of` recovers the previous form.
- `Emit.wiring` takes original prices, factor fields, a mask and exceptional flags and prices. `Rewired` specifies each output bit. The circuit disables each factor endpoint outside the mask, enables direct arcs off the core or at exceptions, extends signed fields, and retains the original matrix for fallback. `wired` gives its values and `prepare_ok` charges at most seven operations per output bit including copies. `dispatch_bits` uses those outputs directly. `optimize` consumes a packet of bit functions, and the fallback reads matrix bits even for the closing arc. The specification still uses integer networks.
- `Pick.stepProgram` is the selection step with prepared ports. `Circuit.tableProgram` builds the transition table of a fixed cut for `price_pair` with the same constructions. Its cells are indexed by the path states of the cut, a classical finite set, so it is the one program without compiled code. It is not among the stored programs: kits store no per-cut instruction list.

### Serialized inputs

For label and port orders $v,a$, `Tape.writeTable` uses $n$ mask slots, $n^2$ matrix slots, $na+an$ factor slots and $n^2$ exception slots. A zero means absent. A one introduces a sign bit followed by zero or more pairs of a one and a low bit, least significant first, then a terminating zero. The sign repeats beyond the payload. Absence disables a factor or exception and supplies numerical zero. Only presence matters in a mask slot. The original matrix is always numerically defined. Unneeded entries can use the absent code. Dimensions and the indexing orders are fixed before the data.

`Signed.represent` covers every integer fitting a given signed width. `Signed.correct` identifies all bits including sign extension. `read_ok` leaves any suffix untouched and `parse_all` gives the table back. Let $N$ be the serialized length and $R$ the length with a presence flag per slot and one sign plus low bits for each present field. `input_length` gives $R\le N\le 2R$. At $n>0$, `input_size` gives $n,a\le N$ and every field fits at width parameter $b=N$.

`collect_ok` proves that repeated sequential reads with one-hot key tests fill the original input ports. For $M=n+2n^2+2na$ slots and $J=$ `inletCount n a b`, time and peak are each bounded by
$$
 C=1+J\bigl(b+1+M(4M+2b+7)+2\bigr).
$$
`Tape.plain_time` and `Tape.overlay_time` give the same rates as above with $(N+2)^e$ in place of the padded polynomial, including $C$, preparation, and code storage for the kit and interface circuit. The exponent is common to the dimensions. The premises are the respective representation and size conditions on the decoded data. The plain case has no active exceptions. Theorems concern valid encodings. A check for malformed inputs is outside the statement.

### Recovery and dispatch

`decode_ok` scans little-endian bits from the most significant end, doubling a saturated prefix mask and adding the next bit. For cap $u$ and length $j$ its charge is at most $4u+2+j(3u+1)$ ticks and $4u+2$ peak bits, independent of the decoded integer. `encoded_generated` uses the generated family `generatedBank`, indexed by capped depth, and `encoded_search` restates it. Its time adds both decoding bounds and one step to the search estimate. The peak adds at most $6n+6$ bits. Search still answers the original, unclamped question.

`dispatch_ok` prices the exact full-label size split, including the zero and singleton conventions and `fallback_ok` for small cores. Its time is `scale` times `dispatchCap`, with peak at most `dispatchCap`. The fallback weight is $4^{n-1}(1+8n)^{\lceil\log_2 n\rceil}$, with the predecessor loop in the polynomial. `detector` and `overlay_ok` include the comparison of original prices with global factors to recover the mandatory exceptions. For search time and peak bounds $t,p$ and the actual result mask, let $(u,q)$ be `resumeBill`. Failure only copies a missing scalar. Success pays `lowFee`, `Emit.prep` and one dispatch in both measures. `recover_ok` gives the correct tagged answer with time at most $t+1+u$ and peak at most $\max(p,n+2+q)$. These are working charges.

`family_size` counts the detector and all $n+1$ pairs of search program and optimization kit. `all_code` adds the interface circuit, giving `resident`. `compute` retains the saturated depth index through search to select the continuation kit. `continuation` proves identical output and ticks with at most $n+1$ additional live bits. The unbounded decoded integer occurs only in the specification. `full_recovery` chooses one exponent, then the family for each dimension, before the input fields or either binary parameter. It proves the search answer, tagged optimum or failure, additive time bound and polynomial storage including the family. The family satisfies `Shelf.Generated` for the canonical orders. The detector is `detectNet`, each search program is `oracleNet`, each guard is `Guard.guardNet` and each matcher is `Chip.matchNet` for these orders. The kits fix the arithmetic programs.

`Tape.recovery` for $n>0$ adds at most $C$ ticks and $C$ live bits to that schedule. Its runtime inputs after the orders and programs are the table bit list and two arbitrary binary lists for depth and budget. The search uses only the matrix and global factor fields. It ignores the supplied core and exceptional entries. The combined peak and resident code are polynomial in the serialized table length. All three input lists are read-only. Its family is again generated, matchers included.

### Typed recognition without supplied tables

**Fixed type map.** `Typed.OneSided r w U` says that on `U`, off the diagonal, every price is a row potential plus a column table chosen by the type of its row. `Rect` is a violated rectangle: two rows of one type, two further columns, four distinct labels and unequal crossed sums. `Tri` is a violated triangle: three distinct labels of one type whose two directed triangles have different prices. `Clear r w U` excludes both inside `U`. `oneSided_iff` proves that the retained prices have the required form exactly when `Clear` holds. `single` builds the potential and the table for the rows of one type from the rectangle and triangle identities. A violated rectangle or triangle has at most four labels by `witness_card`. `violation r w S` picks one inside `S`, and `violation_spec` proves the three obstruction laws of `Search`. `recognize r w m` is the deletion search, `failure` and `success` prove its two outcomes, and `fixed_nodes` bounds its calls by $(m+1)4^m$.

**Unknown types.** `Typed.Core a U` asks for a type map into at most `a` types with `OneSided` on `U`. A guess in `Guess V a` names an anchor column $c$, a second label $d$ and, for each type, an optional pair of representatives. The prototype of type $i$ at column $v$ is $w(p_2,v)-w(p_2,c)$ when $v$ is the first representative and $w(p_1,v)-w(p_1,c)$ otherwise. The shift of a row $u\ne c$ is $w(u,c)$; the anchor row has the shift $w(c,d)-\mathrm{proto}(i,d)$. `Agrees` compares a row with a prototype, `Consistent` requires each row of `U` to agree with some represented type at every other column, and `Stuck` is its negation on a set $S$. `conflict w g S` is a stuck row of $S$ together with one disagreeing column per represented type, so at most $a+1$ labels by `conflict_card`, and `conflict_spec` proves the obstruction laws: a consistent subset keeps the stuck row with some type and so avoids that type's column. `core_of_consistent` turns agreement on `U` into a typed core. `consistent_of_core` reads a guess off any typed core with more than $2a$ labels: its representatives occupy at most $2a$ labels, so the anchor lies outside them. No label needs protection. `guessSearch` tries every guess with the conflict search; `guess_found` and `guess_rejected` prove the outcomes. When the target size is at most $2a$, `smallSearch` enumerates exact-size sets and type maps and tests `Clear` for each, which `small_iff` equates with a typed core. `recognizeCore` uses the enumeration when $n\le 2a+m$ and the guesses otherwise. `core_success` and `core_failure` prove that it returns a typed core within the budget exactly when one exists.

`recognitionCalls` counts the conflict-search calls of all guesses, or the candidate maps of the enumeration. `recognition_calls` bounds it by $(n+1)^{2a+2}(m+1)(a+1)^m+(n+1)^{2a}(a+1)^{2a}$: there are at most $(n+1)^{2a+2}$ guesses by `guess_count`, each search makes at most $(m+1)(a+1)^m$ calls, and $\binom nk a^k\le(n+1)^{2a}(a+1)^{2a}$ for $k\le2a$. For $a\le8$ and $10m\le n$, `eight_types` gives $(a+1)^m\le(5/4)^n$.

**Composition.** `portNet` gives one port per type: a row emits only to its own type and every column accepts. `portNet_factors`, `fixedNet_factors` and `coreNet_factors` prove the factor promise of [Optimum](lean/MathProofs/ATSPCore/Optimum.lean) from a decomposition. `recoverFixed` and `recoverCore` follow one recognition by `dispatch` on all labels. `recoverFixed_spec` and `recoverCore_spec` prove `Answer` when a core fits and `none` otherwise. `core_composition` proves the factor promise, the budget and the sum of the recognition calls and the optimization calls `Stream.total (Fin a) U 0`. `eight_type_rates` bounds the recognition factor by $(5/4)^n$ and the optimization by $1.96^n$ once `Room` holds and at most a tenth of the labels lie outside. These are call counts. The searches and the exact-size enumeration are charged on cells below.

**The fixed type map on bits.** The obstruction oracle is now generic. `Serves` states that an engine reports an obstruction map `bad` for every retained set. `node_value`, `traversal_bill_of`, `traverse_found`, `traverse_rejected` and `search_answer_of` hold for any such map with the three obstruction laws of `Search`, by the obstruction count alone, and `cell_search_run` runs the same cell command for it. The generated walk oracle is one instance. The greedy witness is generic as well: `witnessOf_spec` states it for any downward-closed predicate and `witnessOf_card` bounds it by any obstruction map, and `witnessIn_spec` is the walk instance. `CleanTest` is a cleanliness test that rebuilds on any extended bank and mask bank at a fixed gate cost, and `prune_gates`, `shrink_gates` and `oracle_gates` build the oracle for any such test.

`TypedGates` tests cleanness for a fixed type map on the price digits. `WordBits.equal` tests two signed words for equality with two sign tests, neither difference exceeding the other. `typedClean` evaluates `Clear r` on the members of a mask: every four retained labels satisfy `noRect` and every three satisfy `noTri`, each a literal label condition in disjunction with one equality of two sums of prices, read as words of $b+3$ bits for the rectangles and $b+4$ bits for the triangles. `typedCleanTest` rebuilds the test on any extended bank and mask bank, so `oracle_gates` yields the typed engine `typedNet` for the map `r`, with at most `gOracleCost n (typedCost n b)` instructions. `typed_poly` bounds `typedCost n b` by $(N+2)^e$ for one exponent $e$ and all $n,b\le N$. `typed_run` shows that the engine returns the greedy typed witness `typedIn r l a S`, which is `witnessOf (Clear r a.w) l S`.

`TypedRecognition` charges the fixed-map recognizer. `clear_obstructions` turns `violation` into an obstruction map for cleanness, and `typed_obstructions` and `typed_card` show that the greedy typed witness is such a map with at most four labels. `typed_recognition` bounds the schedule by `time n g 2 (min m n)` ticks and `live n g (min m n)` live bits. `cell_typed` runs `searchCmd` with the typed engine from the data cells. After at most $(7n+7)(d+1)4^d(g+8n+12)+n+1$ steps for $d=\min(m,n)$ and $g=$ `gOracleCost n (typedCost n b)`, with at most $(d+1)(2g+24n+43)+2n+4$ commands and $g+n+2+(d+1)(5n+4)$ cells besides the input, the answer agrees with `Typed.recognize r a.w m` by `typed_agrees`: it fails exactly when that search fails, and otherwise returns a set `S` with `OneSided r a.w S` and $n\le|S|+m$. The type map is a parameter of the engine.

**One guess on bits.** `TypedGuessGates` builds the agreement test of one guess. `selWord` selects one of `r` words by one-hot wires, at `r(k+2)+1` gates per bit for words of cost `k`; `WordBits.sub` subtracts at `subCost n k l = addCost n (addCost n k 1) (l+1)` gates; `WordBits.mux` chooses between two words of one width by one wire at `muxCost kc kA kB = 2kc+kA+kB+4` gates. `GuessBits` puts a guess on a bank: one wire per label for the anchor column and for the second label, and one wire per type and option for the pair of representatives. The guess enters as the cells `GuessSlot.anchor v`, `second v` and `reps i t`, indexed by the type, and `guessBits g` holds their bits. `guessClean` evaluates `Typed.Consistent` on the members of a mask: each retained row agrees with some represented type at every other retained column, where the prototype of a type is a difference of two selected prices normalized at the anchor column, the shift of a row is its price to the anchor column, through the second label for the anchor row, and agreement is one equality of two signed words (`WordBits.equal`). `agreeCost`, `shiftCost`, `protoCost`, `protoAtCost`, `repAtCost` and `repCost` charge the gates and `guessCost n a b` is their sum, a polynomial expression (`Poly.guess`) bounded by $(N+2)^e$ for one $e$ and all $n,a,b\le N$ (`guess_poly`). `guessCleanTest` rebuilds the test on any extended bank and mask bank, so `oracle_gates` yields the engine `guessNet` with at most `gOracleCost n (guessCost n a b)` instructions (`guess_size`), and `guess_run` and `guess_serves` show that it returns the greedy consistency witness `guessIn w l g S = witnessOf (Typed.Consistent w g) l S`.

`TypedGuessRecognition` charges the search for one guess. `guess_obstructions` and `guess_card` show that this witness is an obstruction map with at most $a+1$ labels. `guess_recognition` bounds the schedule by `time n g (a-1) (min m n)` ticks, which is $(m+1)(a+1)^m$ nodes of $g+8n+12$ ticks for $a\ge1$, and `cell_guess` runs `searchCmd` with this engine from the data and guess cells. After at most $(7n+7)(d+1)(a+1)^d(g+8n+12)+n+1$ steps for $d=\min(m,n)$, with the code and cells of the search command, the answer fails exactly when the abstract conflict search `Typed.search (Typed.conflict a.w g) m univ` of that guess fails, and otherwise returns a typed core within the budget (`guess_agrees`).

**Enumeration levels.** `CellEnumerate` adds one enumeration level to the cell machine. `Level.run L k l hit body` marks every element of a list `l` pending and runs `body` once for each pending element in the order of the list while nothing has been found. `pick` marks the first pending element in a one-hot cursor over the cells `L.cur`, so the body reads the current element from the cursor cells and no address arithmetic arises; `retire` clears the cursor's pending cell and `again` decides whether to continue. The body may set a hit cell, which stops the level and every level around it. `Level.Apart` keeps the cells of the level apart from each other, from the hit cell and from every cell the body writes. `Level.run_sim` proves the pass for any body that stops with a hit or a rejection, preserves a store predicate `R` and leaves the level's cells alone: every cell outside the level, the body's writes and the hit cell keeps its value, and when the body finds something the final store agrees with the body's end store outside the pending row and the two flags, so what the body established (`W`) survives the enclosing levels. The run takes at most $(|l|+1)(T+5|l|+5)+2|l|+3$ steps for a body of at most $T$ steps, counting the rejected elements. `Level.wrap_sim` is the form used below: a level around a body whose contract refers to the store the level starts from, with cells the body keeps (`Keep`), a predicate on the data cells (`Base`) and a predicate on the answer cells (`W`). `Level.run_size` bounds the code by the body's plus $12|l|+23$, and `Level.run_writes` and `Level.run_uses` bound the written and mentioned cells by the level's own and the body's.

**The guess search on cells.** `TypedGuessSearch` runs the deletion search with `guessNet` once per guess. `guessSearchCmd` nests it inside one `Level` per component of the guess: one level per type over `Option (V × V)`, the highest type outermost and type $0$ innermost; then the second label and the anchor column, each over `Enum.items V`. The cursor of each level is the search's input cells for that component, `repCell i t`, `secondCell v` and `anchorCell v`, so the innermost search reads the current guess where it lies, and the levels enumerate the guess space as a mixed-radix product with code and cells linear in each factor. A search that finds a core raises the hit cell, which stops every level, and leaves the core on the success flag and the result cells (`GuessFound`). Each level is apart from its body (`repsLevel_apart`, `secondLevel_apart`, `anchorLevel_apart`): its body writes only its own search cells, the representative cells of the types below it, the scratch of their levels and the hit cell (`Written`), never the zero cell, the data or the cursor cells of the levels around it (`GuessFixed`).

`searchAt_sim` proves the innermost body from a store whose guess cells hold a guess, by `Runs.rename` of the run of `cell_guess` to the larger store and one more gate: after at most `searchTime n a b m` $=(7n+7)\,$`time n g (a-1) (min m n)`$\,+n+3$ steps the hit cell is set and the result cells hold a core within the budget, or the guess is rejected. `typeLevels_sim` proves the levels of the types by induction on their count with `Level.wrap_sim`: the body of the level of type $k$ sees the guess of the start store with the representatives of type $k$ replaced by the cursor's element (`Matches.put`), and a rejection of every guess agreeing with the store from type $k$ on follows from a rejection of the guess on its cells, since a guess is determined by its bits (`Matches.ext`). `secondRun_sim` and `guessSearchCmd_sim` add the second-label level and the anchor level in the same way. From any store with a clear zero cell, the data and a clear hit cell, `guessSearchCmd_sim` gives a run of `guessSearchCmd` that stops with the hit cell and a core within the budget, or has rejected every guess. `guessSearchCmd_run` identifies the second outcome with `Typed.guessSearch a.w a m = none`, and `guessSearchCmd_decides` proves that for $2a+m<n$, where `Typed.recognizeCore` is the guess search, the hit cell is clear exactly when the recognizer fails.

`cell_guessSearch` collects the charges for the canonical orders. With $g=$ `gOracleCost n (guessCost n a b)` and $d=\min(m,n)$, `guessSearchCmd` has at most `guessCmdCode n g a` $=(n+1)(2g+24n+43)+2n+6+a(12(n^2+1)+23)+24n+46$ commands: one search and a linear term per level. It mentions at most `guessCells n g d a` $=g+n+2+(d+1)(5n+4)+(2n+a(n^2+1))+2a+5$ cells besides the inputs: the cells of the search, one pending cell per guess cell, two flags per level and the hit cell. It takes at most `guessTime n a b m` steps, the nesting of `levelTime` over the levels. For $n\ge1$, `guessTime_closed` bounds this by $(n+1)^{2a+2}$, the bound `Typed.guess_count` on the number of guesses, times `searchTime n a b m`$\,+(7n^2+15)a+14n+16$; the estimate `nest_le` behind it charges each level its factor on the body and one overhead per level. For $a\ge1$, `searchTime_le'` writes the search of one guess as $7n+7$ steps for each of at most $(m+1)(a+1)^m$ nodes of `localTicks n g` $=g+8n+12$ ticks, and `guessTime_nodes` combines the two. The command is fixed by the label count, the types, the width and the orders, and its construction is not charged.

**Small targets as candidates.** `TypedSmall` turns the exact-size enumeration into a search over candidates. `RectS`, `TriS` and `ClearS` are the rectangle, the triangle and cleanness for a same-type relation `S` in place of a type map; `clearS_map` identifies the relation $r u = r u'$ with the map $r$ and `clearS_congr` shows that cleanness depends only on the relation inside the set. A candidate names `k` positions and one type per position; its set `candSet pos` is the image of its positions and its same-type relation `SameType pos ty` pairs two positions of one type. `core_of_cand` shows that a clear candidate with distinct positions is a typed core: its map `candMap pos ty a`, the type of each position and $a$ elsewhere, assigns every member its type through `candMap_pos`, and `card_candSet` gives the size. In the other direction `exists_candSet` enumerates every finset by its cardinality and `cand_of_clear` turns every set of `k$ labels with a type map on it into a clear candidate with distinct positions, `extend_eq` giving the extension of the map at a member whichever membership proof is used. Hence `cand_iff`: a typed core of $k$ labels exists exactly when some candidate with distinct positions is clear; `smallSearch_none_iff` states when `Typed.smallSearch` fails and `smallSearch_none_iff_cand` that it fails exactly when every candidate is rejected.

**The candidate test on bits.** `TypedSmallGates` builds the test. `noRectS` and `noTriS` are the rectangle and the triangle condition for a same-type relation given as wires, and `sameClean` evaluates `Typed.ClearS` on the members of a mask from a program for "two labels are of one type": each rectangle costs `rectSCost c b` $=c+\mathrm{pairEqCost}\,b+4$ gates and each triangle `triSCost c b` $=2c+\mathrm{tripleEqCost}\,b+6$, where $c$ bounds the same-type wires, through the shared rectangle and triangle identities `rectEq` and `triEq` of `TypedGates` on the price digits; `sameCost n c b` is their sum over the mask and `sameCleanTest` rebuilds the test on any extended bank and mask bank. `Cand` is the domain of the candidate program, an instance with `k` positions and `k` types, `CandPin` its input pins and `candLoad` its bits. `candSetWires` computes the set of the candidate, one disjunction over the positions per label at `candSetCost n k` $=n(k+1)$ gates, and `candTypeWires` its type wires, one disjunction per label and type at `candTypeCost n k a` $=na(2k+1)$ gates; `candBase` is both. `candDistinct` tests that the positions are distinct, for each two positions the negation of a disjunction over the labels in a disjunction with a literal, at `distinctCost n k` $=k^2(2n+6)+2$ gates. `candSame` recovers "two labels are of one type" from the type wires at $2a+1$ gates and `candClear` is the cleanness of the set for that relation at `sameCost n (2a+1) b` gates. `candProgram` chains the base program with the two tests and keeps the set, the distinctness and the cleanness as its outputs; `candCost n k a b` is their sum, `cand_poly` bounds it by one power of $N+2$ for all dimensions below $N$, `cand_size` bounds the instructions, and `cand_compiled_set`, `cand_compiled_distinct`, `cand_compiled_clear`, `cand_compiled_clear'` and `cand_run_set` state the meaning of its outputs.

**The enumeration of small targets on cells.** `TypedSmallSearch` charges the enumeration. `smallSearchCmd` nests `smallBody` inside one `Level` per position, the first position outermost, and one level per type, each level around the level of its type: the cursor of the level of position $i$ is the program's input cells `smallPosCell i v` for that position and the cursor of the level of its type the input cells `smallTyCell i t`, so the innermost body reads the current candidate where it lies and the levels enumerate the candidates as a mixed-radix product with code and cells linear in each factor. The body runs `candNet` once, its set copied to the result cells, and raises the hit cell when the positions are distinct and the set is clear, which stops every level. `smallBody_sim` proves the body from a store whose cursor cells hold a candidate (`CandMatch`) and whose hit cell is clear. `smallLevels_sim` proves the levels by induction on the count of positions with `Level.wrap_sim`, twice per position: the body of the level of type $j$ sees the candidate of the start store with the type of position $j$ replaced by the cursor's element and that of the level of position $j$ the candidate with the position $j$ replaced (`CandMatch.putTy`), and a rejection of every candidate agreeing with the store from position $j+1$ on follows from a rejection of the candidate on its cells, since a candidate is determined by its bits (`CandMatch.ext`). From any store with a clear zero cell, the data and a clear hit cell, `smallSearchCmd_sim` gives a run that stops with the hit cell and a typed core of exactly $k$ labels on the result cells, or has rejected every candidate; `smallSearchCmd_run` identifies the second outcome with `Typed.smallSearch a.w a k = none`, and `smallSearchCmd_decides` proves that for $2a+m\ge n$, with $k$ the labels outside the core, the hit cell is clear exactly when `Typed.recognizeCore` fails.

`cell_smallSearch` collects the charges for the canonical orders. `smallSearchCmd` has at most `smallCode n k a b` commands: the body's `smallBodyCode n k a b` $=2\,\mathrm{candCost}\,+2n+13$ and, per position, $12n+23$ for its level and $12a+23$ for the level of its type. It mentions at most `smallCells n k a b` $=\mathrm{candCost}\,+n+4+k(n+a+4)$ cells besides the inputs: the registers, the zero cell, the result cells, the two flags and the hit cell, and per position one pending cell per position cell, one per type cell and two flags per level. It takes at most `smallTime n k a b` steps. `smallTime_le` bounds this for any $k$ by $(n+1)^k(a+1)^k$ times `smallBodyTime n k a b` $=\mathrm{candCost}\,+n+5$ plus $7n+7a+16$ per position, charging each level its factor on the body and one overhead per level, and `smallTime_closed` bounds it for $k\le2a$ by $(n+1)^{2a}(a+1)^{2a}$ times that much, the bound of `Typed.recognition_calls` on the exact-size case. The cell enumeration visits every ordered choice of $k$ positions with a type each, so it charges within the closed form of the abstract count and not within $\binom nk a^k$ itself. The command is fixed by the label count, the positions, the types, the width and the orders, and its construction is not charged. The composition of this recognizer with the optimization on cells does not yet run on cells.

**The construction model.** `ATSPCore.Build` charges the construction of a program on the cell machine. The code cells of a net `c` with at most `k` instructions over `I` and `O` are its dense image (`Build.Code` is `Meter.image`'s domain), so by `Meter.image_unique` a store holding the image of `c` holds no other net with at most `k` instructions (`loaded_unique`). Its *blueprint* `blueprint enc c k q w` names each operand by two tag cells (`isLow`, `isInput`) and a binary index: the input's number under `enc` in `q` cells, or the register's offset in `w` cells; an empty slot carries the constant pin. `CellBlocks` supplies the blocks: `andLits` clears a cell and conjoins into it the literal tests `s (src b) = lit b` (`run_andLits`), so a test needs no cell beyond its target, and `each_blocks` composes a list of blocks on mutually disjoint cells, each running from any store within `τ` steps and fixing its own cells from cells no block writes, into a run within `τ` steps per element that leaves every block's values. `emitter enc k q w` is `each (Enum.items (Atom I O k)) (atomCmd enc k q w)`: one block per code bit in the order of `Enum`, a copy of a blueprint bit or one address line `addrCmd`, which tests the bits of the index against the binary code of the line in the code cell itself and conjoins the tags; the emitter has compiled code. `cell_emit` proves that for `enc` injective with values below $2^q$ and $k\le 2^w$, from any store whose blueprint cells hold the blueprint of `c` with `c.ops.length ≤ k`, the emitter runs, ends with `image k c` on the code cells and leaves every cell that is not a code cell unchanged, in at most `Fintype.card (Atom I O k)` times `max (w+3) (q+2)` steps. `atom_count` makes the count `netSize (card I) (card O) k`, the number of bits of the image; `emitter_code` bounds the code of the emitter by that count times a term linear in the two widths; `emitter_cells` shows that it mentions only blueprint and code cells. With `index` the number of an input under `Fintype.equivFin` (a noncomputable definition, as `Fintype.equivFin` is, while `Build.emitter` itself has compiled code), `emitTime i o k` is `netSize i o k` times the wider block bound, `emitTime_le` proves it at most $(\max(i,o,k)+2)^5$, `Constructed c k` says that from every store holding the blueprint of `c` the emitter writes its image within `emitTime` and touches no other cell, `constructed_of_size` proves it for every net with at most `k` instructions, and `constructed_unique` that the cells the emitter wrote determine the program among the nets with at most `k` instructions. `constructed_cand`, `constructed_typed`, `constructed_oracle`, `constructed_detect`, `constructed_wiring`, `constructed_match` and `constructed_guard` charge the candidate test `candNet`, the fixed-map engine `typedNet`, the walk oracle `oracleNet` (the generated bank), the detector `detectNet`, the interface circuit `Emit.wiring`, the matcher `Chip.matchNet` and the guard `Guard.guardNet` within `emitTime` of their proved instruction bounds; `card_candPin` and `card_candOut` count the candidate's inputs and outputs. The emission works for any net with an instruction bound. `Constructed.fifth` states the time as $(\max(i,o,k)+2)^5$. The arithmetic programs and the selection step are constructed within their named instruction bounds (`sumSize b` $=(b+2)\,\mathrm{sumCost}\,b$ and `minSize b` $=(b+2)\,\mathrm{minCost}\,b$ with `plus_size` and `least_size`, hence `constructed_plus` and `constructed_least`; `constructed_arithmetic` for any arithmetic pair within `scalarGates b`, the three pairs of a kit included; `stepSize n` $=4n+3$ with `constructed_step`, `card_lane`, `card_port` and `card_out`). In `Circuit.GuessSlot` a guess cell is its index `V ⊕ V ⊕ Fin a × Option (V × V)` (`toSum`, `ofSum`, `equiv`, `card`: $2n+a(n^2+1)$ cells); its `Fintype`, `DecidableEq` and `Emit.Enum` instances are scoped to `Circuit.GuessSlot`, so the construction model, which opens that scope, decides the guess cells while the decidability instances of the statements about guess cells in the search modules are unchanged. `constructed_guess` charges the guess engine `guessNet` within `gOracleCost n (guessCost n a b)` and `card_guessPin` counts its inputs. The model does not charge producing a program or a description of it from encoded dimensions, the gate constructions; writing the blueprint from the one or the other is charged below. There is no continuation to construct, since the kits are not built.

**The construction of the command trees.** `ATSPCore.Build` in `CellTree` charges the construction of a command tree on the cell machine in the same way. `Cmd.top` is one above the largest loop bound of a command, bounded through the combinators (`top_each`, `top_each_gate`, `top_each_flat`, `top_tape`, `top_net`, `top_rename`, `top_andLits`, `top_orInto`); `Cmd.Flat` recognises the commands without loops (`Flat.top`, `put`, `copy`, `each`, `orInto`, `andLits`, `tape`, `net`, `rename`), and `Level.run_top` gives the top of an enumeration level as the maximum of its loop bound and of its body. A *node* of a command tree (`Node`) carries an opcode tag, the table and cells of a gate, or the cell and bound of a test or a loop, with its cell in each of three operand positions (`cellAt`, `Pos`). `nodes p` lists the nodes of a command in preorder and has `p.size` of them (`nodes_length`, `nodes_top`, `nodes_cells`), and `rebuild` reads a command back from its nodes (`rebuild_nodes`, `nodes_inj`). The *image* of a command on a layout `lay : Fin r → A` of `r` lines (`treeImage`; `NodeBits v r`, `TCode k v r`) has one slot per node in preorder holding the opcode, the four table bits, the dense addresses of the three operand positions with one line per cell of the layout, and the `v` bits of the loop bound; a free slot is clear. Its *blueprint* (`treeBlueprint`; `NodeCells q v`, `TBp k q v`) names each operand by a binary cell number of width `q`, zero where the node has no cell. `nodeBits_inj`: a node with a loop bound below $2^v$ whose cells are lines of the layout is determined by its bits; `image_unique`: so is a command among the commands of at most `k` nodes, loop bounds below $2^v$ and cells on the layout. The emitter `treeEmitter k q v r num` is one block per code cell: a copy of a blueprint bit, or an address line `idxLine`, which tests the `q` blueprint bits of a cell number against the bits of the line's number and accumulates the conjunction in the code cell itself; each block runs from any store within $q+1$ steps and touches only its own code cell (`idxValue`, `idxValue_bits`, `idxLine_run`, `treeAtom_run`, `treeAtom_block`). `treeEmitCmd_run` and `cell_tree` prove that when the numbers of the lines are positive, separate the lines and are below $2^q$, from any store whose blueprint cells hold the blueprint of a command, the emitter runs, ends with the image on the code cells and leaves every other cell unchanged, within `treeTime r k q v` $=k(9+3r+v)(q+1)$ steps; `treeEmitter_code` bounds its code by `treeCount r k v (2q+4)+1` and `treeEmitter_cells` shows that it mentions only blueprint and code cells. With `lineCell` the cell of a line of a finite set and `cellIndex` its positive number below $2^{\mathrm{clog}\,2(\mathrm{card}+1)}$ (`lineCell_mem`, `lineCell_surj`, `lineCell_injective`, `cellIndex_pos`, `cellIndex_lt`, `cellIndex_injective`; `lineCell` and `cellIndex` are noncomputable, as `Finset.equivFin` is, while `Build.treeEmitter` has compiled code), `TreeConstructed p S k v` says that the cells of `p` lie in the *room* `S`, a finite set of cells, and that from every store holding the blueprint of `p` on the blueprint cells of the room on the layout of `S` the emitter writes its image within `treeTime S.card k q v` and touches no other cell; `tree_constructed_of_size` proves it for every command and every room that holds its cells, `tree_constructed_unique` that the written cells determine the command among the commands of at most `k` nodes, loop bounds below $2^v$ and cells in the room, and `treeTime_le` and `TreeConstructed.fifth` bound the time by $(\max(|S|,\max(k,v+1))+2)^5$. `LaidOut p R K v` asks for a room of at most `R` cells with `p.size ≤ K` and `p.top ≤ 2^v`; `LaidOut.time` bounds the construction time by $(\max(R,\max(K,v+1))+2)^5$ and `LaidOut.unique` determines the command among the commands of at most `K` nodes, loop bounds below $2^v$ and cells in the room; `card_room_union` and `laidOut_room` lay a command out within the room bound `U + W` when it mentions at most `W` cells outside a set `T` of at most `U` cells, its room being `T` with its own cells.

`CellTreePrograms` charges the seven cell commands. The commands without loops among the counters, the decoding and the word are flat (`Flat.clearRow`, `shift`, `shiftDown`, `binaryCmd`, `top_pickCmd`, `Flat.orPairs`, `unitCmd`, `copyScalar`, `clearScalar`, `tickStep`, `tickCmd`, `bump`, `bumpDown`, `countCmd`, `halfCmd`). Their loop bounds: the recognition search has top at most $n+1$ (`search_top`, through `fireAt_top`, `reportAt_top`, `goAt_top`, `pickAt_top`, `stepAt_top`, `scanAt_top`, `nodeAt_top`, `levelAt_top`: one loop of length $n$ per depth and nothing else), the front end at most $n+1$ (`searchAt_top`, `selectCmd_top`, `detectCmd_top`, `wireCmd_top`, `front_top`: its decodings and circuits have no loop), the midpoint evaluator at most `evalTop R n` $=\max(R+1)(2^n+1)$ for `R` states (`fetch_top`, `min_top`, `leaf_top`, `first_top`, `left_top`, `right_top`, `midStep_top`, `midLoop_top`, `subsetStep_top`, `node_top`, `eval_top`: one loop of length $R$ over the midpoints and one of length $2^n$ over the subsets), the fallback the top of the evaluator (`table_top`, `close_top`, `args_top`, `fallUnit_top`, `guess_top`, `fall_top`), the recovery at most the maximum of $n+1$, the evaluator's top and the kits' tops (`tally_top`, `flag_top`, `fallFirst_top`, `continue_top`, `recover_top`), the guess search at most $n^2+2$ (`guessSearchAt_top`, `typeLevels_top`, `secondRun_top`, `guessSearchCmd_top`) and the enumeration of small targets at most $\max(n,a)+1$ (`smallBody_top`, `smallLevels_top`, `smallSearchCmd_top`). `search_size` and `eval_size` keep the node bounds `searchCode` and `evalCode`. The room of each command is the union of a set holding its inputs with the command's own cells. The input sets are `searchInputs` (the data cells), `frontInputs` (the data, the `J` cells of the depth word and the `K` cells of the budget word), `evalInputs` (the price table), `fallInputs` (the prices), `recoverInputs` (those of the front end), `guessInputs` (the data and the guess cells) and `smallInputs` (the inputs of the candidate program), and `card_searchInputs` to `card_smallInputs` bound their sizes in the dimensions. `search_outside`, `eval_outside`, `fall_outside`, `guess_outside` and `small_outside` bound the cells a command mentions outside its input set by the proved room bounds `search_room`, `eval_room`, `fall_room`, `guessSearchCmd_room` and `smallSearchCmd_room`; the room bounds of the front end and of the recovery count every input cell, so `front_uses` exports the cells the front end may mention (`FrontAllowed`), `mem_frontInputs` places an input cell it may mention on the input cells, and `front_outside` and `recover_outside` bound their cells outside the input sets by `front_room` and by the cells of the front end, of the fallback, of the selection and the room `Ω` of the kits (`continue_uses`, `found_mem`, `mem_recoverInputs`, `price_recoverInput`). The cells of a command do not depend on the equality decision (`mem_cells_congr`; `mem_biUnion_inst` for a union of indexed sets), which bridges the cells as the command modules form them, under the equality decisions of their own modules, to the cells of the construction model. `laidOut_search` lays the recognition search out within `searchCode`, the width $n$ and the room bound `searchRoomBound x n g d` $=x+g+n+2+(d+1)(5n+4)$ for `x` data cells, `laidOut_front` the front end within `frontCode`, $n$ and `frontRoomBound n a b J K`, `laidOut_eval` the evaluator within `evalCode`, `evalWidth R n` $=\max(R,n+1)$ (`eval_top_le`) and `evalRoomBound`, `laidOut_fall` the fallback within `fallCode`, that width and `fallRoomBound`, `laidOut_recover` the recovery within `recoverCode`, `recoverWidth n R v` for kits of top below $2^v$ and `recoverRoomBound n a b J K e j W` for kits whose cells lie in one room of at most `W` cells (a hypothesis for generic kits), `laidOut_guessSearch` the guess search within `guessCmdCode`, $n^2+1$ (`guess_top_bound`) and `guessRoomBound`, and `laidOut_smallSearch` the enumeration within `smallCode`, $\max(n,a)$ and `smallRoomBound`; each room bound is a polynomial in the dimensions (and `W`). So `LaidOut.time` bounds each construction time by the fifth power of the largest of a room bound in the dimensions, the node bound and the width, plus two: no cell count of the command enters it. The cell types without an equality decision (`Slot`, `Aux`, `GuessAux`, `SmallAux`) derive one and the composite cell types name theirs once, so that the cells of a command are the same finite set in its size bound, in its room and in its construction. A command's image serializes every node, so the gates of a net that a command runs at several levels are written once per level; laying a command out as a tree of references to one emitted net is not charged, and nor is producing a command from encoded dimensions.

**Writing a blueprint.** `ATSPCore.Cells` in `CellWrite` adds the writer primitive to the cell machine. A *source* of a written cell (`Sources`) is a constant or the disjunction of a list of cells, which is the constant false for no cell and a copy of one cell; `sourceCells`, `sourceValue`, `listTime` and `sourceTime` read it, `listBlock` clears, copies or disjoins into the cell, `sourceBlock` is its block, and `listBlock_run` and `sourceBlock_run` show that it runs from any store within its time (one step for a constant, a copy or no cell and three more than the list otherwise), touches only that cell and writes the source's value; `listTime_le` and `sourceTime_le` bound the time by three more than the number of cells read. `writeFrom l tgt src` writes each cell `tgt x` of a list from its source `src x`: `writeFrom_run` proves by `each_blocks` that, when the list has no duplicates, the cells are distinct and no source is a written cell, it runs within the widest source's time per cell, changes no other cell and fixes each written cell to its source's value in the store it started from; `writeFrom_uses` and `writeFrom_size` bound its cells and its code. In `ATSPCore.Build`, `pinCell num p`, `slotCell num r` and `netCell c k q w num` are the sources of the cells of the blueprint of a pin, an instruction slot and a net: the tags, the table and the register offsets are constants of the program and each bit of the number of an input is the number cell `num i b` of that input and bit; `pinCell_bits`, `slotCell_bits` and `netCell_bits` show that the written cells hold `pinBits`, `slotBits` and `blueprint` when the number cells hold the bits of the numbers of the inputs. `putPin num pc p` and `putSlot num sc r` write a pin and an instruction slot with one gate per bit (`putPin_run` and `putSlot_run`: at most $2+q+w$ and $9+2q+2w$ steps, the written cells holding the blueprint bits and no other cell changed), and `writeNet c k q w num bpc` writes the blueprint of a net with one gate per bit of the blueprint (`writeNet_run`: at most $k(9+2q+2w)+o(2+q+w)$ steps, the written cells holding `blueprint enc c k q w` and no other cell changed); `count_pinCells`, `count_slotCells` and `count_bp` count the bits, and `writeNet_uses`, `writeNet_size` and `emitCmd_size` bound cells and code.

`CellWritePrograms` assembles a program. `numbersCmd enc nc` writes the numbers of the inputs under `enc`, one constant gate per input and bit (`numbersCmd_run`, `count_numbers`). `assembleCmd enc c k q w nc bpc clc`, and `assembler enc c k q w` on its own cells `AsmRoom` (the numbers, the blueprint and the code), run the numbers, then `writeNet`, then the emitter: `assembleCmd_run` and `cell_assemble` prove that from every store the numbers, the blueprint and then the image are written within `buildTime i o k q w` $=iq+(k(9+2q+2w)+o(2+q+w))+\mathrm{netSize}\,i\,o\,k\cdot\max(w+3,q+2)$ and no other cell changes; `assembler_cells` and `assembler_size` bound its cells and its code. `Assembled c k` states this for `index` and the canonical widths; `assembled_of_size` proves it for every net with at most `k` instructions; `linear_le_pow5` ($cM+d\le(M+2)^5$ for $c\le16$ and $d\le32$), `buildTime_le` and `Assembled.sixth` bound the time by $(\max(i,\max(o,k))+2)^6$; `Assembled.unique` shows that the written cells determine the program and `Assembled.cells` that the assembler mentions only its own cells; and `assembled_cand`, `assembled_typed`, `assembled_oracle`, `assembled_detect`, `assembled_wiring`, `assembled_match`, `assembled_guard`, `assembled_plus`, `assembled_least`, `assembled_arithmetic`, `assembled_step` and `assembled_guess` apply it to the generated programs within the time of their gate bounds.

`CellWriteTree` writes the blueprint of a command. `nodeCell num n` is the source of each cell of the blueprint slot of a node: its opcode, table and loop bound are constants of the node and each bit of the number of a cell in an operand position is the number cell of that cell and bit, absent where the position has no cell (`num : A → Fin q → Option C`); `freeCell` clears a free slot and `treeCell k q v num p` reads the slots of the nodes of the command in preorder (`treeCell_slot`, `treeCell_free`). `nodeCell_bits` and `treeCell_bits` show that the written cells hold `nodeCells` and `treeBlueprint` when the number cells hold the bits of the numbers of the cells of the nodes, and `writeTree k q v num p bpc` writes the blueprint with one gate per bit (`writeTree_run`: at most $k(9+3q+v)$ steps, the written cells holding `treeBlueprint k q v idx p` and no other cell changed; `writeTree_uses`, `writeTree_size`, `count_tbp`). `lineNumbersCmd numOf nc` writes the numbers of the `r` lines of a layout, one gate per line and bit (`lineNumbersCmd_run`, `lineNumbersCmd_size`). `treeAssembleCmd`, and `treeAssembler k q v r numOf num p` on its own cells `AsmTreeRoom` (the numbers of the lines, the blueprint and the code), run the numbers of the lines, then `writeTree`, then the tree emitter: `treeAssembleCmd_run` and `cell_treeAssemble` prove that from every store the numbers, the blueprint and then the image are written within `treeBuildTime r k q v` $=rq+k(9+3q+v)+\mathrm{treeTime}\,r\,k\,q\,v$ and no other cell changes; `treeAssembler_cells` and `treeAssembler_size` bound its cells and its code. `roomNumber S q a b` names the number cells of a cell of a room by its line, none outside the room (`roomNumber_line`). `TreeAssembled p S k v` states the assembly for the canonical width of the room; `treeAssembled_of_size` proves it for every command and every room that holds its cells; `treeBuildTime_le` and `TreeAssembled.sixth` bound the time by $(\max(|S|,\max(k,v+1))+2)^6$ and `TreeAssembled.unique` determines the command among the commands of at most `k` nodes, loop bounds below $2^v$ and cells in the room. `Assembles p R K v` asks for a room of at most `R` cells from which the command is assembled within $(\max(R,\max(K,v+1))+2)^6$ (`Assembles.run`); `LaidOut.assemble` and `LaidOut.assembles` prove it for every laid-out command, and `CellWriteTreePrograms` draws the consequence for the seven cell commands: `assembled_search`, `assembled_front`, `assembled_eval`, `assembled_fall`, `assembled_recover` (the room of the kits a hypothesis), `assembled_guessSearch` and `assembled_smallSearch` assemble each from its room within the sixth power of the largest of its room bound, its code bound and its width, plus two.

`CellWriteDesc` writes a blueprint generically, from a description on cells. A *description* of a pin (`PinDesc I w`) holds its two tags, one cell per input and the bits of its register offset; of a slot (`SlotDesc I w`) its presence and four table bits; of a program (`Desc O I k w`) one slot per instruction and one pin per output. `inputIs`, `pinDesc`, `slotDesc` and `description` give the description of a pin, an instruction and a net, an input being named by its one cell. `descCell enc dc` is the source of each cell of the blueprint of a pin read from the cells of its description: the tags and the register bits are copied, and a bit of the number of the input is the disjunction of the input cells of the inputs whose number under `enc` has that bit; `slotDescCell` and `descSource enc k q w dc` extend this to slots and to the whole blueprint. `descCell_bits`, `slotDescCell_bits` and `descSource_bits` show that the written cells hold `pinBits`, `slotBits` and `blueprint` when the description cells hold the description, and `descCell_time`, `slotDescCell_time` and `descSource_time` bound each bit by three steps more than there are inputs. `writeDesc enc k q w dc bpc` is fixed by the two types, `k`, the two widths and `enc` alone: `writeDesc_run` proves that from any store whose description cells hold the description of a program it writes the blueprint within $(k(9+2q+2w)+o(2+q+w))(i+3)$ steps and changes no other cell; `writeDesc_uses` and `writeDesc_size` bound its cells and its code. `descAssembler enc k q w` on its own cells `DescRoom` (the description, the blueprint and the code) runs `writeDesc`, then the emitter: `cell_descAssemble` proves that from every store holding the description it writes the blueprint and then the image within `descTime i o k q w` $=(k(9+2q+2w)+o(2+q+w))(i+3)+\mathrm{netSize}\,i\,o\,k\cdot\max(w+3,q+2)$ and changes no other cell, and `descAssembler_cells` bounds its cells. `Described c k` states this for `index` and the canonical widths; `described_of_size` proves it for every net with at most `k` instructions by the one command that does not depend on the net; `cube_le_pow5` and `descTime_le` bound the time by $(\max(i,\max(o,k))+2)^6$, `Described.sixth` states it, and `Described.unique` determines the program. The description of a generated program is not produced from its dimensions on cells.

**Shared bodies.** `CellShare` adds a stored form with calls. A *shared command* `SCmd A ι P` has the nodes of a command and a node `call i ρ` that runs body `i`, a command on the parameters `P` and the cells `A`, with each parameter bound to the cell `ρ x`. `SCmd.inline body` replaces each call by `(body i).rename (bind ρ)`, `bind ρ = Sum.elim ρ id`, and gives the reference semantics on the original machine. `SCmd.enc ps` stores a shared command as a command on `A ⊕ (ι ⊕ P)`, a call becoming a loop of bound zero on the body's index whose body copies each bound cell to its parameter (`callCode`); `enc_inj` proves that the stored form, and with it the inlined command, is determined by its image. `size_enc` counts nodes: the stored form and the bodies once each have as many nodes as the inlined command plus $2|P|+2$ per call. `top_enc`, `uses_enc`, `Binds`, `binds_of_uses` and `uses_of_inline` relate loop bounds and cells, and `rename`, `levelRun`, `reindex` and `pick` lift renaming, enumeration levels, reindexing of bodies and chains of tests (`inline_rename`, `inline_levelRun`, `inline_reindex`, `inline_pick` with `enc_*`, `calls_*` and `binds_*`). In `ATSPCore.Build`, `SLaidOut ps m body R K v Rb Kb vb` lays out the stored main command and each body; `SLaidOut.assemble` assembles both from rooms within the sixth power of the largest of room, code and width plus two, and `SLaidOut.unique` determines the inlined command from the written cells of the main command and of the bodies.

`CellShareSearch` shares the net of the deletion search: `searchBody o c` runs the net once on its parameters, the masks and outputs of one level, and `shareSearch o d` calls it at each of the $d+1$ levels (`calls_shareSearch`). `share_search` proves that inlined it is `searchCmd o c d`; `shareSearch_size` bounds the stored main command by `shareCode n d` $=(d+1)(26n+42)+2n+4$ nodes, with no gate of the net, and `searchBody_size` the body by $2g+2n+3$ for $g$ gates; `sLaidOut_search` lays both out within `shareRoomBound` and `bodyRoomBound`, and `share_search_unique` determines the search from the written cells. `CellShareGuess` does the same for the guess search: `share_guess` inlines to `guessSearchCmd`, the engine of one guess is stored once (`guessBody`), the main command within `shareGuessCode n d a` (`shareGuess_size`, `sLaidOut_guess`, `share_guess_unique`). `CellShareFront` shares the front end: the oracle net differs with the capped depth, so `frontBody o t` stores one engine per capped depth $t\le n$, called from every level and budget of that depth (`capIdx`); `share_front` inlines to `frontCmd`, `shareFront_size` bounds the main command by `shareFrontCode`, which is `frontCode` with every `searchCode` replaced by the gate-free `shareCode n n`, and `sLaidOut_front` lays out the main command and the $n+1$ bodies. `CellShareRecover` runs the shared front end before the continuation: `share_recover` inlines to `recoverCmd`, `shareRecover_size` and `sLaidOut_recover` give the stored main command within `shareRecoverCode` and the room of the recovery plus that of the front end, under the hypotheses on the kits of `laidOut_recover`. This construction shares only the front end.

**One fallback body.** `CellCompact` extends the front-end body index by one value. `some t` selects the existing search engine and `none` selects `fallFirst` on global cells. Its unused arguments all bind to the found bit. For $n>1$ the depth chain and the direct branch use the same body. For $n\le1$ the literal answer remains. `compact_inline` expands to exactly the command of `cell_recover_fallback`. The stored main bound `compactCode` includes the front end, tally, flag, tests, calls and clearing the answer. It is independent of the fallback code and recursion depth. Each fallback call costs $4n+2$ stored nodes for the common parameter list. `sLaidOut_compact` takes three cells per node as a conservative room bound, with a common body bound equal to the larger of the fallback and engine bounds.

**Arithmetic in the standalone midpoint evaluator.** `CellShareWord` uses two bodies indexed by a Boolean. Each call passes two operands and a destination, each of $b+2$ lanes, and shares global registers and the zero cell. `share_eval` expands to `evalCmd`. For $m$ letters in the order and depth $j$, `eval_sites` and `shareEval_size` account for $2^j-1$ sum sites and $2^j(m+1)-1$ minimum sites. The stored main replaces each corresponding body by $6(b+2)+2$ nodes. These counts describe syntax, not loop iterations. The two bodies are stored separately, each within $2\,\mathrm{scalarGates}(b)+2(b+2)+3$ nodes. `sLaidOut_eval` bounds the main conservatively by the previous code bound plus the calls before subtracting the removed nodes. Both layouts admit `SLaidOut.assemble` and `SLaidOut.unique`. The recursive child code is still duplicated.

**Two stages of inlining.** `CellShareFall` reuses both arithmetic bodies across all predecessor guesses including the closing sum and the update of the minimum. `share_fall` recovers `fallCmd`, and `share_first` includes anchor selection and initialization. `nested_recovery` expands arithmetic calls inside the fallback before expanding the outer recovery calls. The resulting command is exactly the one simulated in `cell_recover_fallback`. For $C$ as above, `sLaidOut_first` bounds the stored inner main by $C(6(e+2)+3)$ using at most one call per inlined node. The inner and outer layouts are separate. There is no single nested code emitter.

**Direct execution.** `CellCall` extends the cell machine with `Exec.call`. The caller supplies a body index and a parameter map. The callee accesses the same store through its address map, which may alias arguments. A successful invocation adds one call to the callee's count. Gates, tests and loop checks retain their original charges. Under `Implements`, `exec_iff` equates inlined runs with direct runs after forgetting the call count, preserving the entire final store and ordinary step count. This also preserves failure to run when a loop exhausts its bound. `Exec.det` gives uniqueness of both counts and the store under deterministic handlers. If each invoked body uses at most $(t+1)k$ internal calls in $t$ ordinary steps, `Exec.bound` bounds dynamic calls for a command with $M$ static sites by $(u+1)M(k+1)$ in $u$ ordinary steps. A loop check pays for each repetition even when a body takes zero ordinary steps.

**Direct recovery.** `CellCallRecovery` uses leaf executions for the search and arithmetic nets. The fallback runs `shareFirst` with arithmetic calls. `recovery_implements`, `recovery_unique` and `direct_recovery` establish the reference semantics and deterministic handling. With $M$ sites in `compactRecover`, $Q$ in `shareFirst` and ordinary bound $T$ from `cell_recover_fallback`, `cell_direct_fallback` gives the same packed optimum or failure from a loaded store in at most $T+(T+1)M(Q+1)$ steps including calls. This is a big-step relation over command trees. It does not implement fetch from the emitted images or price address resolution and call frames in bits. Recursive child commands remain duplicated and the fallback rate remains unchanged.

**Binary fold arity.** In `CellFoldGen`, `fold_value` identifies the result with a right fold over positions $0,\ldots,n-1$ for any Boolean binary operation, seed and port map, including the empty fold. For capacity $k$ and $w$ little-endian arity bits representing $n\le k$, `foldGen_run` writes the whole dense image of the $n+1$ instructions, including the seed, output address and zero padding. At position $j$, the threshold $j<n$ selects an input and register gate. Otherwise $j=0$ or $j-1<n$ selects the seed. The other positions are empty. With $D=$ `netSize i 1 (k+1)` for $i$ input ports, the step bound is $(k+1)(1+2w)+D$. The code bound is $2(k+1)+1+w(4(k+1)+2)+2D+2$. The writer preserves the input bits and uses only $k+1$ thresholds and one carry besides input and image. The operation, seed, port map, enumeration, capacity and word width are fixed in the writer. The result does not identify a fold with an existing solver subprogram.

**Command parameters.** In `CellTemplate`, a loop field names a dimension and an operand names a row of a relocation table. Given the binary dimensions and one-hot rows, `templateGen_run` writes the image of the instantiated command, including nested loops, preserving all parameters. For $k$ slots, $r$ physical cells and $v$ bits per bound it takes $D=k(9+3r+v)$ steps with $2D+1$ code nodes. For a template of size at most $k$ with all dimensions below its top index limit fitting in $v$ bits, `template_exact` proves uniqueness among physical commands of size at most $k$ with bounds below $2^v$. The template shape and gate tables are fixed. The relocation need not be injective. This identifies the resulting command without asserting that aliasing preserves its behavior.

**Binary record fetch.** In `CellFetch`, `fetch_run` reads a record from $k+1$ slots, saturating an out-of-range address to $k$. It preserves the bank and address. For $B$ distinct record bits and a $w$-bit address the step bound is $2k+2kw+B+1$, the code bound $2k+1+w(4k+2)+(k+1)(2B+2)+1$, and scratch consists of $k$ threshold cells and one carry. For a valid address and a bank holding the image, `fetch_node` returns all $9+3r+v$ bits of a present command node and `fetch_gate` returns the presence, table and both dense addresses of a present instruction, $5+2(i+k+1)$ bits for $i$ input ports. These are separate reads from a supplied bank. Execution still needs control flow, operand resolution and call frames.

**Leading estimate of the restrictive tables.** `special z p m d s` is one layer of Section 8 of the paper: $d$ exits and $d$ suffix labels chosen among $m$ outside labels, $s$ singleton core labels among $p$ core labels and $z^2$ per exit. `specialSum` adds the layers with $d+s\le m$. `special_bound` proves
$$
\sum_{d+s\le m}\binom md^2\binom ps z^{2d}4^{m+s-d}\le(2t+z)^{2m}(1+4/t^2)^p
$$
over any linearly ordered field for $z\ge0$ and $t\ge1$. Each layer grows by the factor $t^{2(m-d-s)}$, both sums then run free, the outside labels give the binomial theorem in $4/t^2$ and the exits the square of the binomial theorem in $z/(2t)$. `special_zero90`, `special_two90` and `special_eight90` are the pre-overhead bases $1.84$, $1.87$ and $1.992$ at 90% core for $z=1,2,8$ with $t=6,6,29/4$, as exact rational comparisons through `proportion`. `special_rectangular` and `special_rectangular_half` bound the rectangular table $z=\sqrt{ab}$ by any nonnegative rational $z'$ with $ab\le z'^2$, the half sum in particular. `Profiles` is the type of nonnegative tables with $ab$ entries and total at most $n$, and `profiles_card` proves that there are at most $(n+1)^{ab}$. These are bounds in isolation: the cover, matching, transport and color specializations are not formalized.

**After-slack bases of the restrictive tables.** `RestrictedRates` charges the profile enumeration on top of the recursion overhead. `restrictedOverhead n m a b L` is `Fintype.card (Profiles a b n) * Stream.overhead n m a L`, and `restrictedOverhead_le` bounds it by $(n+1)^{ab}$ times the overhead. `restricted_absorb` proves that under `Stream.Room n (a*(b+1))`, with $m\le n$ and $L\le1$, the restricted overhead is at most $(1+1/4096)^n$: the profiles contribute $2^{x\,ab}$ and the overhead $2^{40x^2+68ax}$ for $x=\lceil\log_2(n+1)\rceil$, and $ab+68a\le68a(b+1)$ puts the combined exponent under the `slack` bound. `restricted_rate` composes a pre-overhead bound `specialSum z p m ≤ b0^(m+p)` with that slack: if $b0(1+1/4096)\le r$ and $n=m+p$, the leading sum times the restricted overhead is at most $r^n$. `restricted_zero90_slack`, `restricted_two90_slack` and `restricted_eight90_slack` give the after-slack bases $1.85$, $1.875$ and $1.995$ at 90% core for $z=1,2,8$, multiplying the pre-overhead bases $46/25$, $187/100$, $249/125$ by the slack. These bound the cost expression (leading sum times profile count times recursion overhead), not a built program; the specializations themselves remain written proofs.

### Remaining proof obligations

- **Uniform main and overlay resources.** Bound bit time and temporary storage for all program constructors, including the gate constructions, relocation, port enumeration, layout and code emission from encoded dimensions. The midpoint evaluator runs on cells by `eval_sim`, with its mask counters, table reads, levels and frames. Implement the rest of the controller of the optimization schedule on cells as kits that satisfy `Optimizes`, from the ports that `cell_front` prepares: the tape operations, the transition table of each physical cut, the enumeration of cuts, active ports, links, pins and sparse row prescriptions, state addresses, the matchings and the overlay levels. Prove a simulation with polynomial overhead in the input length and simultaneous storage of code, data and live frames. The gate counts, assigned charges and injective storage bounds alone do not prove this. The layout and the port enumeration of a blueprint are now charged on cells from the program, from a description of it or from the nodes of a command (`CellWrite`, `CellWriteDesc`, `CellWriteTree`); the fold, template and bounded family writers cover particular families only. The original family writer includes every alternative. CellRanks shares the candidate port table, but keeps the gate alternatives and their offsets. The gate constructions and command shapes for the full solver still need generation from dimensions.
- **Uniform recognition and composition.** For a fixed type map the rectangle and triangle tests are the generated program `typedNet` and the deletion search with it is charged on cells by `cell_typed`. With an unknown type map the agreement test of one guess is the generated program `guessNet`, and the deletion search with it is charged on cells by `cell_guess` and, once per guess inside one enumeration level per component of the guess, by `cell_guessSearch`, within the number of guesses times the steps of one search plus one overhead per level, exactly beyond $2a$ target labels. Where the target has at most $2a$ labels the enumeration of exact-size sets and type maps (`Typed.smallSearch`) is charged on cells by `cell_smallSearch` and, for $2a+m\ge n$, decided exactly by `cell_smallSearch_decides`, within $(n+1)^k(a+1)^k$ times the steps of one candidate plus one overhead per position; it visits ordered choices of positions and so is not charged within $\binom nk a^k$ itself. Still open: charging the composition of the typed recognizers with the optimization on cells, from the core on the result cells to the ports of the optimization schedule, which needs the kits of the first gap; and, now that the construction model of `ATSPCore.Build` charges the emission of a program from its blueprint (the bank, the detector, the interface circuit, the matcher, the guard, the fixed-map engine, the candidate test, the arithmetic programs, the selection step and the guess engine) the writing of the blueprint from the program and the numbers of its inputs in one gate per bit and generically from a description of the program on cells, and the emission of each of the seven cell commands from the blueprint of its nodes within its code bound, a width of its dimensions and the fifth power of the largest of a room bound in its dimensions, that bound and that width plus two, and its assembly from every store, blueprint included, within the sixth power of that largest plus two, with the written image determining the command (the room of the recovery takes the room of the kits as a hypothesis), the rest of construction: producing a program, a command or a description of a program from encoded dimensions, the gate constructions of the first gap, for the programs and for the commands (the layout and the port enumeration of the blueprint are charged from the program or from a description, not from the dimensions); a single nested emitter and execution using the separate record fetches from serialized instructions with address and frame costs charged in bits, beyond the direct call rules on command trees; and the continuation, whose structured controller remains open. `cell_recover` runs on one store of cells the decoding of both binary parameters, the bounded selection of depth and budget, the recognition search, the detector and the interface circuit, then the count of the found core, the choice of the continuation by the depth row and the count row, and the fallback. Its code and cells are polynomial apart from the kits. Its `Optimizes` hypothesis is discharged by `cell_recover_fallback` at fallback cost. The structured rate still needs the controller above. Serialized port preparation and the single continuation are checked in the schedule model.
- **Outside parameter.** Prove the streamed perfect-color construction and cost, simultaneous selection of one boundary label per bucket, the middle assignments, profile convolutions, colored-word charges and connected stitching with the claimed fixed-width $2^{O(m)}\operatorname{poly}(N)$ time and polynomial space. The sharper splitter constants in the reports require a family with $e^{k+o(k)}\operatorname{poly}(N)$ members, polynomial delay and polynomial space. The targets before the $2^{o(m)}\operatorname{poly}(N)$ factor are $(16 e^2(2a+1)^2)^m$ for factors or one-sided types and $(16(3eab)^2)^m$ for rectangular types.
- **Restricted optimization.** `Restricted` proves the leading estimate $(2t+z)^{2m}(1+4/t^2)^p$ with $z=1,\sqrt{ab},a$, where $b$ is the column type count, the bound $(n+1)^{ab}$ on the number of profile tables, and the pre-overhead bases $1.84,1.87,1.992$ at 90% core. `RestrictedRates` now proves the after-slack bases $1.85,1.875,1.995$ at 90% core for the leading sum times the profile count and the recursion overhead, under `Room n (a*(b+1))`. The additive, rectangular and one-sided cover, matching, transport and color specializations remain written proofs. Prove the rectangular streamed alternative with $2^{O(ab\log^2(n+1))}$ overhead and uniform polynomial space, and charge the profile enumeration and the specializations as actual programs rather than as a cost expression.

## Verification method

The submitted PR was `579e82f37d6b2d20c5caf16556eb92e91300eee9`. Merge `3fb701eceb5b788d47c797a884945b9e98ee49dc` first brought in master `4b9a3b5729364d9f8a7c16898f38ac9593d2bb33` through #180. During the shared build queue master advanced through #177 to `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25`, integrated in `fbf9364f43d059064661d0d8e465fc6721832788`. All 31 research files were retained unchanged. No fetched scripts or Git hooks ran.

An earlier verification head was `31f914ba29fb993e4e8896ead25507088fba4dc3`. That tranche retained master through #172 (`066c1491d3c659b209224eda7c928ea11a091087`) and #140 (`d6621b1b7d4b7cec9604f5d27c483cf2ab87bdef`) in merges `703972926fa38d3f5e89202ff63b944f0b1af80b` and `aae66e36600f28cc4ea55479f23a22f3229f954f`. The revised manuscript uses the sparse row prescriptions and signed square assignment above. Literature performance claims, priority and the separate prototype programs are outside this audit.

The preceding pass began at `e1d2c17f2d092095a271ca204b1e26ae6a6e7c16`. Merge `c8f4603215c2fecaa796e1219e82f027079348c1` retained master `b587f10d13a2a6b209d7b8a7d5fab533466c6459` through #184. The contents and Lean umbrella keep both sets of entries. The original research tree is unchanged.

The previous schedule proof began at `166a7eab8977ea9c97fe87f7d423975c5b7db7e4` with master through #184 already integrated. Master advanced to `8f73672eb43ffd53f57d53417920a7250333fcf0` through #176 during the build queue. Merge `3a7c212d4c0b3025b499717a9cf77fcc9e5d13a4` preserved both developments. That pass added the charged optimization schedule and recovery bounds.

The tape pass started at `5cbfdae6826d6357c25a50904ef6deab096b0b7b` with master through #176 integrated. Master advanced through #165 to `a2c2aa55891db534cfbf7047acb494dabe74bf93` during verification. Merge `8dc5c9182ec83c4a515ab95811fb49866c4508e2` retained both contents entries and both Lean imports. That pass added the signed tape, program constructors and recovery preparation. The paper's formal coverage paragraph distinguished the generated programs from the remaining uniformity obligations.

The previous pass started at `759f2b3dcc2a9c7a338b0940095aa765e791f729`. Merge `cd9fe26ecf8399075e4e75f4d52a6f8a42e6a58b` retained master `1494dc769529f91c7a008440a52390bc0b898447` through #189 and #183, keeping both contents entries and both Lean imports. Commit `4d1d8155f0280fc1a30c7e245d15ecb797aee00e` generates the guard and the capped search programs and constrains the recovery family. Commit `a78c48c5e024eaf375e92510a8a19149c28129af` keeps the stored kit programs unchanged. The paper's formal coverage paragraph, its README and the contents entry name the newly generated programs.

The generation and cell-search pass started at `1b993aeebf7d27a594c919232bdefb30b5871405`. Merge `71b1e74ba0bc93dc7b59ba7ba2b4ab03dd7373b8` retained master `b7622164213055638ac43ca57889c26d41ce7f3c` through #190, keeping both contents entries and both Lean imports. Commit `ebe7a01965928b4e314ab8ce03520f16104d7e81` builds every stored program, the matcher included, from the gate constructions in `Gates`. It removes the nine generator modules and the stage combinators of `Chain` that only they used. The paper's formal coverage paragraph, its README and the contents entry now count the matcher among the generated programs. The paper adds that the cost of constructing the programs is not measured. Commit `de7f420f7288546e11f270ac1a00b9c7c47dbd86` passes the scan order to `traverse` explicitly and adds `CellMachine`, `CellNet` and `CellSearch`, which run the recognition search on Boolean cells. The paper's formal coverage paragraph, its README, the contents entry and the proof map now say so.

The cell front-end pass started at `176ab1b9f9b086f91811a8efb43f3d4d7f4730af`. Master was still `b7622164213055638ac43ca57889c26d41ce7f3c` through #190, already integrated, so no merge was needed. Commit `13b4541a1d9c8376f512dbeab9d31c4eed65211d` adds `CellRename`, `CellDecode` and `CellFront`, which run the parameter decoding, the search and the hand-off of the found mask on one store of cells, and lists `frontCmd` among the compiled programs. Commit `c2a26da6a5cd5e86ed817c37ec88fe3b2d1c9442` adds `CellScalar`, `CellCounter`, `CellWord`, `CellWordSim` and `CellWordEval`, which run the midpoint evaluator on cells, and lists `evalCmd`. The audit then expected 155 modules. After each commit the paper's formal coverage paragraph, its README, the contents entry and the proof map were brought into line with it.

The fallback and dispatch pass started at `b25197b908495b3e95cce35d499faf7c4faf59fa`. Master was still `b7622164213055638ac43ca57889c26d41ce7f3c` through #190, already integrated, so no merge was needed. Commit `a37d281d9f612a282e2a6e133531d2262a44c23f` adds `CellFallback` and `CellDispatch`, which run the fallback and the choice of the continuation on cells and assume the optimization kits through `Optimizes`. It lists `fallCmd` and `recoverCmd` among the compiled programs, adds `uses_cells` to `CellMachine` and `cells_rename` to `CellRename`, and the audit now expects 157 modules. The paper's formal coverage paragraph, its README, the contents entry and the proof map were brought into line with it.

The present pass started at `a7aac84e1d87ee0409d47b5fd43f1243053a7e6e`. Master was still `f981c9505d270ebe0f08ed74f3a2032320ecf2c6` through #186, already integrated, so no merge was needed. Commit `73fe9ae5d65bcc9ec4374d949bb6fe9634f0f29c` adds `Typed`, `TypedGuess` and `TypedDispatch`, which were left uncommitted by the capped predecessor lane and are committed unchanged after review, and lists their theorems in the audit. Commit `03a15862b487a85135d9990ffe512f4316d810d7` adds `Restricted`, the common estimate of the three restrictive tables, their pre-overhead bases at 90% core and the count of profile tables. The audit now expects 161 modules. The paper's recognition paragraph now describes the recognizer without protected labels, its common-estimate paragraph and its formal coverage paragraph state the new results, and the contents entry, the README and the proof map say so.

The after-slack pass started at `523292a2a3c21d55641c65d3c606075d66f7e2e9` with master `f981c9505d270ebe0f08ed74f3a2032320ecf2c6` through #186 already integrated, so no merge was needed. Commit `fa9dbb3029c0cece44a5469f3aad28f24d8403a4` adds `RestrictedRates`, the after-slack bases of the three restrictive tables for the leading sum times the profile count and the recursion overhead, and lists its theorems in the audit. The audit now expects 162 modules. The paper's common-estimate paragraph and its formal coverage paragraph state the after-slack bases, and the contents entry, the README and the proof map say so.

The fixed-map pass started at `315c7421d9fe19f0b62b5d4322330d11af90a323`, with master `f981c9505d270ebe0f08ed74f3a2032320ecf2c6` through #186 already integrated, so no merge was needed. Seven ATSPCore files were left uncommitted by the capped predecessor lane. Commit `0de18247249eb6c0a2fa45a00a553e55f401a710` keeps them after review. The greedy witness is generic in its cleanliness predicate (`witnessOf`, `witnessOf_card`, `CleanTest`), and the depth-first search and its cell program are generic in the engine and in the obstruction map it reports (`Serves`, `AnswerOf`). The two `unfold` lists follow the new cost definitions, and the walk instance `witnessIn_spec` is proved through the generic lemma instead of a copy of its proof. Commit `f687fadfa39e4186810a8dce4bbeb20a2812d103` adds `TypedGates` and `TypedRecognition`, which charge the fixed-map typed recognizer with a generated program on cells, and two lemmas on `Typed.Clear`. The audit now expects 164 modules and lists `typedNet` among the generated programs. The paper's formal coverage paragraph states the result, and the contents entry, the README and the proof map say so.

The guess-search pass started at `25bbb63e30a8f7657e1ff11e319012c5cee436f3`. The capped predecessor lane left `CellEnumerate.lean` and `TypedGuessGates.lean` modified and `TypedGuessSearch.lean` untracked; they are preserved in commit `a7f392fac49c3e21dd17c17f8bcf7fba44e7dd5e`. Master had advanced to `5833581e9c` through #193; merge `c7609d1ea9` retains it, and the umbrella and contents keep both sets of entries. Commit `83c1d9a2f6` adds `TypedGuessGates` and `TypedGuessRecognition`, which charge the search for one guess with a generated program on cells, and commits `4f913ff7f0` and `331a92302b` add `CellEnumerate`, one enumeration level on cells. Their declarations are reviewed and kept. Commit `f913c0c491` brings the three in line with each other and adds `TypedGuessSearch`: the representative cells of a guess are again indexed by their type, so that every guess cell is one of the search's inputs and the levels of the types recurse on a bounded count; `Level.wrap_sim` runs a level around a body whose contract refers to the level's start store; `cell_guessSearch` charges the search over all guesses, `guessSearchCmd_decides` proves it exact where it is the recognizer, and `guessTime_closed` bounds its time. The new declarations carry a `guess` prefix where the names of `CellFront` and `CellFallback` would clash. Commit `04b768d2c6` states the time through the node count of one guess's search. The audit expects 168 modules and lists `guessSearchCmd` among the 17 generated programs. The paper's formal coverage paragraph, its README, the contents entry and the proof map state the result.

The small-target pass started at `878f52c20771aa7af48d8ad07229a22d06c74d26`. The lane's first session ended at its usage cap with `TypedSmall.lean`, `TypedSmallGates.lean` and `TypedSmallSearch.lean` new and `CellEnumerate.lean`, `TypedGates.lean` and `TypedGuessSearch.lean` modified, none of it compiling; the coordinator preserved that state as the WIP checkpoint `777419571d`, marked unverified. The successor session completed the work in commit `9fc12fce65`: `TypedSmall`, the exact-size enumeration as a search over candidates; `TypedSmallGates`, the candidate test as a generated program with one power of $N+2$ bounding its gates; and `TypedSmallSearch`, the enumeration on cells inside one level per position and per type, with `cell_smallSearch`, `smallSearchCmd_decides`, `smallTime_le` and `smallTime_closed`. The generic cost of a level (`levelTime`, `nest`, `nest_le`, `levelTime_le`) and the decided-bit lemmas move from `TypedGuessSearch` to `CellEnumerate`, where the level is defined, and the rectangle and triangle identities of `TypedGates` become the shared programs `rectEq` and `triEq`; `typedCost` is unchanged. The audit expects 171 modules and lists `candNet` and `smallSearchCmd` among the 19 generated programs. The paper's formal coverage paragraph, its README, the contents entry and the proof map state the result.

The construction pass started at `0573e07d6ffd6ea43f3f2fabf6de39f1867d7891`. Master `5833581e9c` had not advanced, so no merge was needed. Commit `d6afee4fb0` is the WIP checkpoint (`CellBlocks` and `CellEmit`, marked unverified in its message). Commit `33e2a7c259` adds `CellEmitPrograms` and completes the model with the checkpoint's two modules: `CellBlocks`, the literal conjunction in one cell and the composition of blocks on disjoint cells; `CellEmit`, the blueprint of a net with binary operand indices, the emitter with one block per bit of the dense image within `max (w+3) (q+2)` steps and no cell besides blueprint and code, the image on the code cells, and the uniqueness of the loaded program; and `CellEmitPrograms`, the input index, `emitTime` and its fifth-power bound, `Constructed`, `constructed_of_size`, `constructed_unique`, and the seven generated programs constructed within the time of their gate bounds. The audit expects 174 modules and lists `Build.emitter` among the 20 compiled programs. The paper's formal coverage paragraph, its README, the contents entry and the proof map state the result and name what the model does not charge.

The tranche 15 pass started at `044bfad312`. Master had advanced to `0129199622` through #191; merge `af2072625f` retains it, and the umbrella and contents keep both sets of entries. Commit `a31316d5a6` names the instruction bounds of the arithmetic programs (`sumSize`, `minSize`) and of the selection step (`stepSize`) and constructs those programs and the guess engine within them (`constructed_plus`, `constructed_least`, `constructed_arithmetic`, `constructed_step`, `constructed_guess`), the guess cells being their index with instances scoped to `Circuit.GuessSlot`. Commit `801bce82d9` adds `CellTree`, the construction model for command trees (the nodes of a command in preorder, the image on a layout of lines, the blueprint with binary cell numbers, the emitter `treeEmitter` with one block per bit, `TreeConstructed`, `tree_constructed_of_size`, `tree_constructed_unique` and the fifth-power bound), and `CellTreePrograms`, which charges the seven cell commands within their proved code bounds. Commit `cc44601ef1` bounds the loop bounds of the seven commands (`Cmd.top`, `Cmd.Flat`, the `*_top` lemmas) and lays each command out within its code bound and a width of its dimensions (`LaidOut`, `laidOut_search` to `laidOut_smallSearch`). The audit expects 176 modules and lists `Build.treeEmitter` among the 21 compiled programs. The paper's formal coverage paragraph, its resource paragraph, its README, the contents entry and the proof map state the results and name what the model does not charge.

The tranche 16 pass started at `d97b6c69ca`. Master was still `0129199622` through #191, already integrated, so no merge was needed. Commit `1e2b705a63` parameterizes the construction model of `CellTree` by a room (`TreeConstructed p S k v`, `LaidOut p R K v`, `LaidOut.time`, `LaidOut.unique`, `card_room_union`, `laidOut_room`) and gives each of the seven cell commands its room in `CellTreePrograms`: the input sets `searchInputs` to `smallInputs` with their size bounds, `mem_cells_congr` and `mem_biUnion_inst`, `front_uses`, and the seven outside lemmas, so that `laidOut_search` to `laidOut_smallSearch` bound the construction time by the room bounds `searchRoomBound` to `smallRoomBound` in the dimensions, with no cell count of a command; for the recovery the room of the kits is a hypothesis. Commit `9412c4301f` names the new theorems in the audit; it changes no library module. The audit expects 176 modules and lists 21 compiled programs, both unchanged. The paper's formal coverage paragraph, the contents entry, the README and the proof map state the room bounds.

The tranche 17 pass started at `7cd3f4cd82`. Master was still `0129199622` through #191, already integrated, so no merge was needed. The per-bit writers that the capped predecessor lane left as an unverified scratch file with mechanical errors were completed on a writer primitive for the cell machine: commit `bab2d37ea8` is the first WIP checkpoint (`CellWrite`: sources, `writeFrom`, `putPin`, `putSlot`, `writeNet`; `CellWritePrograms`: `numbersCmd`, `assembler`, `Assembled`), `37d72de255` the second (`CellWriteTree`: `writeTree`, `treeAssembler`, `TreeAssembled`) and `af075ac209` the third (`CellWriteDesc`: the generic writer `writeDesc`, `descAssembler`, `Described`); commit `5fb4119f99` adds `Assembles` and `CellWriteTreePrograms`, the seven assembled cell commands, and names the new declarations in the audit. Each piece was compiled against the development oleans with trust zero and warnings as errors before it was pushed; none was verified by a fresh build until the Lean final of this tranche. The audit expects 181 modules and lists 31 compiled programs, the ten new commands included. The paper's formal coverage paragraph, its resource paragraph, the contents entry, the README and the proof map state the results and name what is still not charged.

The tranche 18 pass started at `f2411f5357`. Master was still `0129199622`, already integrated, so no merge was needed. The job was the shared emitted net between the levels of a command. Commit `02f33f0852` is the first WIP checkpoint (`CellShare`: shared commands, their stored form and its injectivity, `SLaidOut`; `CellShareSearch`: the deletion search with one stored engine), `fb2943cb2d` the second (renaming and enumeration levels of shared commands; `CellShareGuess`), `e985b4f771` the third (reindexing and chains of tests; `CellShareFront`, one stored engine per capped depth) and `15189d01d7` the fourth (`CellShareRecover`), each naming its new declarations in the audit and its shared commands among the compiled programs. Each piece was compiled against the development oleans with trust zero and warnings as errors before it was pushed; none was verified by a fresh build until the Lean final of this tranche. The audit expects 186 modules and lists 39 compiled programs. Sharing is a property of stored and written code: the cell machine has no call instruction, so the simulations and time bounds are those of the inlined commands, which the shared commands equal. The unit nets of the midpoint evaluator and the fallback are not shared, and no smallest increment of the kits of the first gap was attempted in this tranche.

### Independent finite controls

A separate implementation serialized the absent field and every signed payload with zero through nine low bits into 38,915 bits. It recovered all 2,047 fields in sequence and checked 40,920 individual signed bit reads. For widths $b=0$ through $4$, the widened ripple comparison agreed with the integer mandatory-arc predicate on 299,584 combinations of three signed values, the two availability flags and diagonal status. These controls supplement the kernel checks.

An independent implementation checked 24,612 binary decodes at caps 0 through 11, including the integers adjacent to $2^{4096}$. It enumerated every core through eight labels for $L=0,1,2$. Across 48,384 size layers, the three physical choices produced 271,803 cuts, exactly the binomial products. The cardinality test accepted 180,461 and rejected 91,342, agreeing with the full shape predicate in each case.

The path cursor enumeration reproduced the original set of states without duplication on 33,302 ordered layouts with 281,148 states. The check covered all row and column masks up to seven labels in increasing and decreasing exit order. A separate bit calculation checked the zero and feasibility tests, decremented demand and inclusion mask at 710,672 selection nodes through nine labels. These finite controls exercise the formulas independently of Lean.

A separate signed bit simulation checked 37,448 triples at widths $b=0$ through $4$. The greedy mask search agreed with exhaustive subset and walk tests on 15,996 decisions, including all ternary arc classifications through three labels and 50 seeded graphs at each size from four through seven. It visited 38,242 nodes and made 143,337 cleanliness tests.

A separate implementation of the padded matching schedule agreed with exhaustive permutation pricing on 21,568 instances, of which 17,310 had a perfect assignment. It covered every full square matrix of dimensions zero through three with missing entries or prices $-1,+1$, and 1,800 seeded masked examples on up to nine labels with magnitudes up to $2^{128}$. It made 98,447 scans and 27,759 extensions. Repeated frozen empty boundaries count in the 14,146 empty scans. These tests check mathematical behavior independently of the compiler.

Earlier controls are retained below.

A separate implementation of the alternating-tree updates agreed with exhaustive permutation pricing on 19,893 square matrices. The test covered every matrix of dimensions zero through three with entries missing, $-1$ or $+1$, plus 25 seeded signed examples per dimension from four through eight with magnitudes up to $2^{95}$ and missing edges. It checked dual feasibility and tight alternative assignments at 83,499 steps, including 26,031 tree extensions and 4,081 empty cuts. These tests exercise a separate implementation.

In an earlier tranche a small-instance implementation enumerated ordered cover words, port assignments and admissible subsets of pinned pairs. It retained only pin sets that certified connectivity for every compatible cover. Minimum costs matched full Hamiltonian permutation enumeration on 107 problems with two through seven vertices, two ports, forbidden entries, signed costs and large magnitudes. The sample had 61 plain, 34 depth-one and 12 depth-two cases. It examined 3,920 cover words and 116,511 assignment choices. The cut test rejected 23,828 disconnected combinations. These literal enumerations do not implement the claimed fast matching solver.

A separate check compared the global-factor deletion search with exhaustive subset enumeration and iterative source removal. All 2,376 decisions agreed, with 1,529 acceptances, 847 rejections and 9,337 search nodes. Exact rational comparisons passed for all five factor and overlay thresholds and 12 typed thresholds. These are finite controls only.

### Tranche 18 verification on nibbles

A fresh archive build on 22 December 2026 UTC used commit `15189d01d70c15a9a8e82a3adb8a8a9eec34b3af`, the Lean final of this tranche, run by this tranche. The archived Lean sources are byte-identical to the commit. The two subsequent commits, `731de8951a` and the record commit, change only the manuscript, its PDF, this record, the contents entry, the proof map and the preprint README.

- The builds used the toolchain of the repository pin `leanprover/lean4:v4.35.0`, compiler `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine dependency checkouts matched their manifest revisions with clean tracked files.
- `git archive` extracted the commit into a scratch tree. The library and the six original modules were built in separate empty output trees, using only the pinned dependency libraries and each build's own output. Each module was compiled in dependency order with `lean -R . --trust=0 -DwarningAsError=true`, one process at a time. The 186 library modules took 248.5 s in total, the slowest `MathProofs.ATSPCore.CellWord` at 8.365763332 s. The build list matched the source list.
- **Build lock.** The script waited on `flock` for `/tmp/math-lean-build.lock` and held it from 2026-12-22T09:53:28Z for every Lean step, the builds, the audits and the replays, until 2026-12-22T10:07:47Z. The lock was not bypassed, deleted or recreated. Disk was 133 GiB free at the start and 127 GiB at the end. Memory available was 20.3414 GiB when the steps began, with 5570 MiB of swap free. Each step ran inside the lane's systemd scope `fh-lane-de683ced9ecc47219dd9fcea946bdbab.scope`, whose dispatcher process (`scope.py inside … 4096 …`) was started with a 4096 MiB argument; the scope's cgroup sets `memory.max` to 4,294,967,296 bytes and `memory.high` to 3,221,225,472 bytes. Its `memory.peak` read 3,223,531,520 bytes after the steps, file cache included, for the whole lane since its start and not for the steps alone; `systemctl --user show`, run from inside the scope, reports `MemoryMax=infinity` and `MemoryPeak=[not set]`. Minimum available bytes were 135885987840 and minimum available memory 19161747456 bytes during the steps. Development Lean steps of this tranche: the development tree was seeded with the oleans of tranche 17. One incremental build at the start (`b.sh`, nothing rebuilt), one at the first checkpoint, the development audit of that checkpoint (`devaudit.sh`) and eleven single-file checks through `try.sh` took the lock, the longest wait 13.4 s. After that another lane held the lock continuously with a queue of waiters behind it, so the remaining light steps, 33 single-file checks and olean writes through `tryq.sh` (the dev audits included), ran without the lock under a gate that refuses to start below 8 GiB of available memory and logs the available memory at each start (at least 15.1 GiB each time). These dev checks are not part of the verification. One locked check that was still waiting for the lock was stopped without compiling. The fresh build above took the lock before its first Lean step.
- All 194 Lean files changed against master have zero whole-word matches for `sorry`, `admit` and `native_decide`; the archive scan over the 187 library files, umbrella and audit included, reports 0 matches, and the six original files 0. The umbrella and contents retain all prior lines. Compilation covered the PR family.
- The audit requires each of the 39 programs in `generatedPrograms` to have compiled code and not to be marked noncomputable. All 39 pass, the eight new shared commands and bodies `Cells.searchBody`, `Cells.shareSearch`, `Cells.guessBody`, `Cells.shareGuess`, `Cells.frontBody`, `Cells.shareFront`, `Cells.recoverBody` and `Cells.shareRecover` included. The audit prints the axioms of the 66 theorems and lemmas added by this tranche, each depending on exactly `propext`, `Classical.choice` and `Quot.sound`. The script's own filter for nonstandard prints lists one line, that of `Cells.CandMatch.ext`, whose only axiom is `Quot.sound`; the audit's check of every declaration reports no nonstandard axiom.
- The negative control `leanchecker -v MathProofs.ATSPCore.Missing` failed as expected. The replay used `replayFromImports`, the procedure of `leanchecker`, in a driver run on one module per process. The replayed list matched both the source and build lists (186 library modules). The six original modules replayed the same way. Named axiom prints cover every explicit theorem and lemma. The audits check transitive axiom dependencies of every declaration in scope, including generated names. Imported dependencies and audit drivers are excluded from the declaration counts.

| Scope | Modules | Named axiom prints | Declarations | Theorem declarations | Nonstandard axioms |
|---|---:|---:|---:|---:|---:|
| Library with aggregate | 186 | 1681 | 9304 | 5680 | 0 |
| Original modules | 6 | 26 | 85 | 63 | 0 |
| Combined | 192 | 1707 | 9389 | 5743 | 0 |

The axiom union is exactly `propext`, `Classical.choice` and `Quot.sound`.

### Tranche 18 manuscript

Four independent directories used Tectonic 0.17.0 in untrusted, cached-only mode with `SOURCE_DATE_EPOCH=1797379200`; the third kept its intermediates and the fourth printed the full TeX log. All four renders matched each other byte for byte, and the committed PDF is the first render. The renders did not take the build lock: a Tectonic render is not a Lean build. `qpdf` is not installed on nibbles, so `pdfinfo` and a separate script checked the structure instead (DIRECT_OFFSETS_OK=34 DIRECT_STREAMS=34 EMBEDDED=15 FONTS=15 IN_OBJECT_STREAMS=164 OBJECTS=198 STREAMS_OK=34 TOP_LEVEL=34 XREF_ENTRIES=199). The full TeX log of the second pass has no missing characters, overfull or underfull boxes, unresolved references or warnings; the first pass only asks for its usual rerun. The paper stays at 11 pages. The formal coverage paragraph replaces the sentence that the gates of a net run at several levels are written once per level by one stating that, stored with calls, the searches and the front end keep each net once per body, not per level, and inline to the commands the machine runs. Three earlier renders of that sentence spilled one or two lines onto a twelfth page; to keep 11 pages, the same paragraph now says that the written code determines the program (in place of a written code store holding exactly one program with at most $k$ instructions), says that command trees are charged alike, and no longer spells out the corollary $(n+1)^{2a}(a+1)^{2a}$ of the small-target bound for $k\le2a$, which follows from $(n+1)^k(a+1)^k$. The earlier renders were replaced by the final render and not kept.

| File | SHA-256 |
|---|---|
| [paper.pdf](preprints/atsp-additive-core/paper.pdf), 11 pages, 92,692 bytes | `4e51c80a82817cfd2529dc87f64dd48655079ee9418d297e92ddcc20ed348caa` |
| [paper.tex](preprints/atsp-additive-core/paper.tex) | `fe0ba0258bcedc0d98fb770d5065ee82462aaee4d349c97b1f71314c38a9fb2f` |

### Tranche 19 verification and manuscript

Master `0129199622` was already an ancestor of the starting head `a83e874287`. The checkpoints were `0d84aa830c` (kit), `7d929b41f3` (recovery), `133c901849` (shared layout), and `0bb0623f92` (aggregate and audit). The result is partial. The kit witnesses the value contract at full fallback cost.

On 22 December 2026 from 11:31:25 to 11:31:41 UTC the verification held `/tmp/math-lean-build.lock` with 127 GiB free at the start. Single-file development checks had run separately without the lock. Lean 4.35.0 rebuilt the two new modules and the aggregate with `--trust=0 -DwarningAsError=true` in a fresh output directory using the unchanged dependency objects from the tranche 18 archive build. The same replay driver checked each rebuilt module in a separate process. The unchanged library dependencies and six originals retain their tranche 18 replay. The library audit ran anew and checked 188 modules, 9,321 declarations, 5,693 theorem declarations, 1,686 named axiom prints and 40 compiled programs including `fallFirst`. Only `propext`, `Classical.choice` and `Quot.sound` occur. All 196 Lean files changed against master had zero whole-word matches for `sorry`, `admit` or `native_decide`.

Two independent offline Tectonic 0.17.0 renders in untrusted mode with the same epoch as tranche 18 matched byte for byte. Only page 11 differed in the 60 dpi comparison with tranche 18. The revised paragraph gives the fallback cost and leaves the structured schedule open.

| File | SHA-256 |
|---|---|
| [paper.pdf](preprints/atsp-additive-core/paper.pdf), 11 pages, 92,641 bytes | `c6950472e4c94c75f309e75e1aa9ca1973d2c0bf95084f9d2a72d6c64a585f71` |
| [paper.tex](preprints/atsp-additive-core/paper.tex) | `ef8c8c84d664ebfe3f2d5b27cc9447ad53db8194ac8ab0c49b5736b33acd9b08` |

## Tranche 19 kernel replay

```text
replaying MathProofs.ATSPCore.CellFallbackKit
REPLAYED=1
replaying MathProofs.ATSPCore.CellShareFallbackKit
REPLAYED=1
replaying MathProofs.ATSPCore
REPLAYED=1
```

### Tranche 20 verification and manuscript

The starting local head was `f4343ca3cf`. The remote branch initially advertised `a83e874287` and fast-forwarded to the local head before the new checkpoints. Master `0129199622` was already an ancestor. Lean final `679cc1a626` includes compact recovery, midpoint sharing and nested fallback expansion. The PR remains partial.

On 22 December 2026 the first locked attempt stopped during replay of CellCompact at the additional Lean memory limit. The successful fresh run held `/tmp/math-lean-build.lock` from 13:00:28 through 13:00:50 UTC with 125 GiB free at entry, the lane's 4 GiB cgroup limit and a 300-second timeout. Development checks were separate and unlocked. Lean 4.35.0 rebuilt the three new modules and the aggregate sequentially in a new output directory with `--trust=0 -DwarningAsError=true`, using unchanged dependency objects from tranche 19 and its tranche 18 base. The kernel replay driver checked each in a separate process. Earlier replays stand for unchanged modules and originals.

The fresh library audit checked 191 modules, 9,434 declarations, 5,763 theorem declarations, 1,706 named axiom prints and 48 compiled programs. Only `propext`, `Classical.choice` and `Quot.sound` occur. All 199 Lean files changed against master had zero whole-word matches for `sorry`, `admit` or `native_decide`.

Two independent cached-only untrusted Tectonic 0.17.0 renders with the tranche 18 epoch matched byte for byte. The paper distinguishes stored calls from execution of the inlined commands.

| File | SHA-256 |
|---|---|
| [paper.pdf](preprints/atsp-additive-core/paper.pdf), 11 pages, 92,614 bytes | `2cdd812c2dceb1fe3c8574f31fcd365315a7bc61290b7db27248a76b63fc2bcf` |
| [paper.tex](preprints/atsp-additive-core/paper.tex) | `e7ac847da25855929f392ff5c2ea12b10d38b160a581519d2073e9f25bad3ddc` |

## Tranche 20 kernel replay

```text
replaying MathProofs.ATSPCore.CellCompact
REPLAYED=1
replaying MathProofs.ATSPCore.CellShareWord
REPLAYED=1
replaying MathProofs.ATSPCore.CellShareFall
REPLAYED=1
replaying MathProofs.ATSPCore
REPLAYED=1
```

### Tranche 21 verification and manuscript

The starting head was `03ef782be0`. Master `0129199622` was already included. The Lean and audit sources at `f5af1449b9` add direct calls and two-level recovery. The structured controller and generation from encoded dimensions remain open.

On 22 December 2026 from 13:55:54 through 13:56:10 UTC a fresh output directory held the changed-scope build under `/tmp/math-lean-build.lock`, with 125 GiB free, a 4 GiB lane limit and a 300-second timeout. Single-file development checks were separate. Lean 4.35.0 rebuilt both new modules and the aggregate with `--trust=0 -DwarningAsError=true`. The tranche 18 kernel replay driver checked each in a separate process. Unchanged dependencies used the verified tranche 20 object tree and prior replays. The six originals are unchanged. All 201 Lean files changed against master passed the whole-word scan for `sorry`, `admit` and `native_decide`.

The fresh audit checked 193 modules, 9,501 declarations, 5,790 theorem declarations and 48 compiled programs. Of 1,834 named axiom prints, 1,718 reported dependencies (the count used in previous tranches) and 116 reported none. The union was exactly `propext`, `Classical.choice` and `Quot.sound`. The direct execution rules are propositions and are outside the compiled-program count.

Two independent offline untrusted Tectonic 0.17.0 renders with the tranche 18 epoch matched byte for byte. Only pages 10 and 11 changed at 60 dpi.

| File | SHA-256 |
|---|---|
| [paper.pdf](preprints/atsp-additive-core/paper.pdf), 11 pages, 93,236 bytes | `d2e897fab8e4e125dd6bed8d40cd71412829ea89ae5a788e986ccccb06f7b646` |
| [paper.tex](preprints/atsp-additive-core/paper.tex) | `d5e1f612307d7af40d3b8dd40dda9444a3afb31a37316e3f204b778e3b9c3471` |

## Tranche 21 kernel replay

```text
replaying MathProofs.ATSPCore.CellCall
REPLAYED=1
replaying MathProofs.ATSPCore.CellCallRecovery
REPLAYED=1
replaying MathProofs.ATSPCore
REPLAYED=1
```

### Tranche 22 verification and manuscript

The starting head was `cd95bd9d0a` and already included master `0129199622`. The Lean and audit sources at `e489bc1f99` add binary fold generation, template instantiation and standalone record fetch. The structured controller and full generation from dimensions remain open.

The first locked pass replayed CellFoldGen and stopped at CellTemplate under an extra Lean memory limit of 3400 MB. A fresh pass on 22 December 2026 from 15:07:20 to 15:07:44 UTC used the 4 GiB lane limit and a 300-second timeout under `/tmp/math-lean-build.lock`. Lean 4.35.0 rebuilt the three new modules and aggregate with `--trust=0 -DwarningAsError=true` into a new directory and replayed each separately using the tranche 18 kernel driver. Unchanged dependencies used the verified tranche 21 tree. The six originals are unchanged. All 204 Lean files changed against master passed the whole-word scan for `sorry`, `admit` and `native_decide`.

The audit checked 196 modules, 9,678 declarations, 5,907 theorem declarations and 51 compiled programs. Of 1,852 named axiom prints, 1,736 reported dependencies and 116 reported none. The union was exactly `propext`, `Classical.choice` and `Quot.sound`.

Two offline untrusted Tectonic 0.17.0 renders with the tranche 18 epoch agreed byte for byte.

| File | SHA-256 |
|---|---|
| [paper.pdf](preprints/atsp-additive-core/paper.pdf), 11 pages, 93,436 bytes | `ae78835590d0601d1f44320d5a8a2ef4b038e42e86d0bec5c8e24fa035da236e` |
| [paper.tex](preprints/atsp-additive-core/paper.tex) | `cc039c31757febefb7aafeddd5e926acbe6768b207e1d83aa3524dc862e32fce` |

## Tranche 22 kernel replay

```text
replaying MathProofs.ATSPCore.CellFoldGen
REPLAYED=1
replaying MathProofs.ATSPCore.CellTemplate
REPLAYED=1
replaying MathProofs.ATSPCore.CellFetch
REPLAYED=1
replaying MathProofs.ATSPCore
REPLAYED=1
```

### Tranche 23 verification and manuscript

The starting head `c28bc8b254` includes master `0129199622`. The new module [CellFamily](lean/MathProofs/ATSPCore/CellFamily.lean) selects a variable-length image from one bounded binary parameter. For an index $j$ at most $k$ in $w$ bits and image lengths $B_j$ bounded by $M$, `family_run` spends at most $2k+2kw+B_j+1$ steps, preserving the word and all output cells from $B_j$ onward. By `family_size` and `family_uses` the static command has at most $2k+2+w(4k+2)+(k+1)(2M+2)$ nodes and uses only the word, $k$ thresholds, a carry and the shared output buffer. The bound counts every writer branch.

For addition and minimum separately, `unitWriter_run` selects the dense net by width, with the static bound at the maximum width by `unitWriter_size`. For fixed label and port counts, price width, type count and port number width, `testWriter_run` selects the typed candidate net by position count. The image includes the binary enumeration rank of each input. When the port numbers fit, equality with a bounded proposed numbering and net is equivalent to equality of both objects. `command_run` permits the shape, relocation, loop fields, room, slot count and width to depend on the selected index. Its uniqueness statement assumes the selected command fits. These are bounded families of constant writers. No cost for computing their alternatives from scratch, interpreter for the flat buffer or structured-rate controller follows.

On 22 December 2026 from 15:37:02 to 15:37:16 UTC a fresh build under `/tmp/math-lean-build.lock` used a 300-second timeout and Lean's 4096 MB setting. Lean 4.35.0 rebuilt CellFamily and the aggregate with `--trust=0 -DwarningAsError=true` into a new directory and replayed both separately with the tranche 18 kernel driver. Unchanged dependencies used the verified tranche 22 tree. All 205 changed Lean files against master passed the whole-word scan for `sorry`, `admit` and `native_decide`.

The audit checked 197 modules, 9,745 declarations, 5,952 theorem declarations and 55 compiled programs. Of 1,871 named axiom prints, 1,755 reported dependencies and 116 reported none. The union was exactly `propext`, `Classical.choice` and `Quot.sound`.

Two offline untrusted Tectonic 0.17.0 renders with the tranche 18 epoch agreed byte for byte.

| File | SHA-256 |
|---|---|
| [paper.pdf](preprints/atsp-additive-core/paper.pdf), 12 pages, 94,365 bytes | `223c67b9b754e1c23919b3bfd1bcc42e31c8a2b09ef2d5f132dfe08f35ce37a8` |
| [paper.tex](preprints/atsp-additive-core/paper.tex) | `17e7557ed54f879c6123d62507d7c6ef25b77697ac9fc81983633b36b18ec8e8` |

## Tranche 23 kernel replay

```text
replaying MathProofs.ATSPCore.CellFamily
REPLAYED=1
replaying MathProofs.ATSPCore
REPLAYED=1
```

### Tranche 24 verification and manuscript

The starting head `c8c4aae44f` includes master `0129199622`. [CellRanks](lean/MathProofs/ATSPCore/CellRanks.lean) proves `portBits_rank` for any enumerated finite input type. In enumeration order the $q$-bit ranks form a sequence determined by cardinality alone, and `ranks_take` gives every shorter table as a prefix. For a nondecreasing length, `prefixWriter_run` writes the selected prefix using one threshold per conditional write and preserves both the address word and the unused suffix.

For position count $j$ in a $w$-bit word with $j\le k$, let $P_j$ be $q$ times the number of candidate inputs, $G_j$ the dense gate image length and $D=2(k+1)+1+w(4(k+1)+2)$. By `packedTest_run` and `packedTest_size`, the exact `testBits` image takes at most $2(k+1)(w+1)+P_k+G_j$ steps and the command at most $D+2P_k+2+(k+1)(2G_k+2)+1$ nodes. The decoder survives the prefix write and selects the gate writer shifted by $P_j$. By `packedTest_uses` only the word, $k+1$ thresholds, a carry and $P_k+G_k$ destination cells are needed. Under the width and instruction bounds, `packedTest_unique` identifies the numbering and the net. The maximum table, thresholds, gate alternatives and shifts are fixed in the command. This does not charge constructing that command or executing the packed gates.

On 22 December 2026 from 16:11:08 to 16:11:20 UTC a fresh build under `/tmp/math-lean-build.lock` used a 300-second timeout and Lean's 4096 MB setting. Lean 4.35.0 rebuilt CellRanks and the aggregate with `--trust=0 -DwarningAsError=true` into a new directory and replayed both separately with the tranche 18 kernel driver. Unchanged dependencies used the verified tranche 23 tree. All 206 changed Lean files against master passed the whole-word scan for `sorry`, `admit` and `native_decide`.

The audit checked 198 modules, 9,815 declarations, 6,005 theorem declarations and 58 compiled programs. Of 1,887 named axiom prints, 1,771 reported dependencies and 116 reported none. The union was exactly `propext`, `Classical.choice` and `Quot.sound`.

Two offline untrusted Tectonic 0.17.0 renders with the tranche 18 epoch agreed byte for byte.

| File | SHA-256 |
|---|---|
| [paper.pdf](preprints/atsp-additive-core/paper.pdf), 12 pages, 95,224 bytes | `9f761528cfa570d6c9c9923fc08072472106ebba908fa77765d30c9bc982bb6f` |
| [paper.tex](preprints/atsp-additive-core/paper.tex) | `2a78bf53a99c70ccb1c7cfc73a0725f6e6d98611f3d44ff9f9d5a58be17f5f3e` |

## Tranche 24 kernel replay

```text
replaying MathProofs.ATSPCore.CellRanks
REPLAYED=1
replaying MathProofs.ATSPCore
REPLAYED=1
```

### Tranche 25 verification and manuscript

The starting head `ed54aee504` already included master `0129199622`. [CellSlide](lean/MathProofs/ATSPCore/CellSlide.lean) separates relocation from gate selection. For a $w$-bit dimension $j\le k$ and $c_j=B+Sj$, `attach_run` accepts any $g$ bits already at the start of an $M$-cell buffer with $qc_j+g\le M$. It leaves the control word intact and writes the $q$-bit rank sequence followed by those bits. The suffix beyond the resulting image is unspecified. `slide_run` copies in descending order. `barrel_run` composes the shifts for the set bits, retaining every bit whose destination is in range. `attach_net` specializes to a binary port count and identifies the numbering and net under the width and instruction bounds.

By `attach_size` and `attach_uses`, the writer takes at most $1+w(2M+4)+(2M+1)+1+2(k+1)+1+w(4(k+1)+2)+2qc_k+2+1$ nodes and uses only the word, $k+1$ thresholds, a carry and $\max(M,qc_k)$ output cells. Its time is at most $w(M+1)+M+(k+1)(1+2w)+qc_k$. For the candidate test, `test_records` gives $S=n+a$ and $B=c_0$. With $M$ the maximum packed length, `slideTest_run` first selects the unshifted gate image in at most $k+2kw+G_j+k+1$ steps and produces exactly `testBits`. This trades extra copying for removal of the per-choice offsets. The maximum ranks, threshold wiring, base, stride and unshifted gate alternatives are still fixed. The command constructor and execution of the resulting image remain uncharged.

On 22 December 2026 from 17:00:39 to 17:00:53 UTC a fresh build under `/tmp/math-lean-build.lock` used a 100-second timeout and Lean's 4096 MB setting. Lean 4.35.0 rebuilt CellSlide and the aggregate with `--trust=0 -DwarningAsError=true` into a new directory and replayed both separately with the tranche 18 kernel driver. Unchanged dependencies used the verified tranche 24 tree. All 207 changed Lean files against master passed the whole-word scan for `sorry`, `admit` and `native_decide`.

The audit checked 199 modules, 9,882 declarations, 6,055 theorem declarations and 62 compiled programs. Of 1,902 named axiom prints, 1,786 reported dependencies and 116 reported none. The union was exactly `propext`, `Classical.choice` and `Quot.sound`.

Two offline untrusted Tectonic 0.17.0 renders with the tranche 18 epoch agreed byte for byte.

| File | SHA-256 |
|---|---|
| [paper.pdf](preprints/atsp-additive-core/paper.pdf), 12 pages, 96,251 bytes | `f6bcee1570ee28237f84ccc1569f076f7720f3fae8c6e162fed5f87faf8ac262` |
| [paper.tex](preprints/atsp-additive-core/paper.tex) | `9613ced24b54e345abc12d0327a5c9755858ff3bf5b47040a5930da62d5143b3` |

## Tranche 25 kernel replay

```text
replaying MathProofs.ATSPCore.CellSlide
REPLAYED=1
replaying MathProofs.ATSPCore
REPLAYED=1
```

### Tranche 26 verification and manuscript

Head `547b33f70a` contained master `0129199622`. In [CellDimensions](lean/MathProofs/ATSPCore/CellDimensions.lean), `dimensions_run` reads $d$ words of width $w$ in descending block order. Each decoded value must be at most $k$. It writes the selected $G$ bits from address zero in at most $G+d(2k+2kw+1)$ steps, preserving every input bit and every output cell from $G$ onwards. Once a branch is selected its subtree can overwrite the parent's thresholds. For images of length at most $M$, `dimensions_bound` uses $dw$ input cells, $k$ thresholds, one carry and $M$ output cells. Static size satisfies the upper bound $S_0=2M+1$, $S_{d+1}=2k+1+w(4k+2)+(k+1)(S_d+1)+1$.

`candidateWriter_run` gives exactly `testBits` for label count, port count, price width, type count and position count. The rank width $q$ stays fixed. `candidateWriter_bound` uses the image length at five maximum dimensions. With a supplied dimension-indexed command family, `paired_run` writes the tree followed by this image and proves simultaneous uniqueness of the tree, input numbering and net within the size and width bounds. The tree length is fixed by the selected layout dimensions. The candidate-only bound is polynomial for fixed arity five and counts every branch. It does not charge building the table or executing its image. The remaining obligations above still apply.

Under the build lock, Lean rebuilt the new module and umbrella at trust zero with warnings fatal, reusing unchanged dependencies. Both replayed. The audit reported `MODULES=200 DECLARATIONS=9950 THEOREMS=6097`, 65 compiled entries and only the three standard axioms. Two cached untrusted Tectonic renders agreed. The 12-page [PDF](preprints/atsp-additive-core/paper.pdf) has SHA-256 `5b43724b3cd0e7ee27062b79c3d40fe18e059aa56900fa6d7f434dc1a4e120c3` and the [source](preprints/atsp-additive-core/paper.tex) has SHA-256 `5218f58835ac6bfcbb5e713a561184bd90224bb31db212749ef266f1892f63b9`.

## Tranche 26 kernel replay

```text
replaying MathProofs.ATSPCore.CellDimensions
REPLAYED=1
replaying MathProofs.ATSPCore
REPLAYED=1
```

## Library statements and axiom output

```text
ATSPCore.tour_iff_reaches {V : Type} [Fintype V] {σ : Equiv.Perm V} : ATSPCore.Tour σ ↔ ∀ (x y : V), ∃ n, (⇑σ)^[n] x = y
def ATSPCore.Network.represents : {V I : Type} → ATSPCore.Network V I → (V → V → ℤ) → Prop :=
fun {V I} N w =>
  ∀ (u v : V),
    u ≠ v → (∃ j, N.allowed u v j ∧ N.charge u v j = w u v) ∧ ∀ (j : Option I), N.allowed u v j → w u v ≤ N.charge u v j
def ATSPCore.Certified : {V I : Type} → [Fintype V] → ATSPCore.Network V I → ℤ → Prop :=
fun {V I} [Fintype V] N z =>
  ∃ m σ A W,
    N.valid m σ ∧
      N.total m σ ≤ z ∧
        ATSPCore.Active m A ∧
          ATSPCore.Covered m σ ∧ W.card ≤ A.card - 1 ∧ ATSPCore.Spans A W ∧ ∀ e ∈ W, ATSPCore.Link m σ e.1 e.2
ATSPCore.exact_relaxation {V I : Type} {N : ATSPCore.Network V I} [Fintype V] {w : V → V → ℤ} [Nontrivial V]
  (hw : N.represents w) (z : ℤ) :
  (∃ τ, ATSPCore.Tour τ ∧ ATSPCore.tourCost w τ ≤ z) ↔
    ∃ mark σ, N.valid mark σ ∧ ATSPCore.Connected mark σ ∧ N.total mark σ ≤ z
ATSPCore.certified_iff {V I : Type} [Fintype V] {S : Finset V} {L : ℕ} {E : V → V → Prop} {w D : V → V → ℤ}
  {N : ATSPCore.Network V I} [Nontrivial V] (hd : ATSPCore.starts E S (L + 1) = ∅)
  (hbig : (L + 1) * (Finset.univ \ S).card < S.card) (hw : (N.overlay w S E D).represents w) (z : ℤ) :
  ATSPCore.Certified (N.overlay w S E D) z ↔ ∃ π, ATSPCore.Tour π ∧ ATSPCore.tourCost w π ≤ z
ATSPCore.recognized_iff {V I : Type} [Fintype V] {S : Finset V} {L : ℕ} {w : V → V → ℤ} {N : ATSPCore.Network V I}
  [Nontrivial V] {b : ℕ} (he : N.recognize w L b Finset.univ = some S)
  (hbig : (L + 1) * (Finset.univ \ S).card < S.card) (z : ℤ) :
  ATSPCore.Certified (N.canonical w S) z ↔ ∃ π, ATSPCore.Tour π ∧ ATSPCore.tourCost w π ≤ z
ATSPCore.Network.failure {V I : Type} (N : ATSPCore.Network V I) (w : V → V → ℤ) {L : ℕ} {S : Finset V} {m : ℕ} :
  N.recognize w L m S = none ↔ ¬∃ U, ATSPCore.Fits (N.Admits w L) S m U
ATSPCore.Network.success {V I : Type} (N : ATSPCore.Network V I) (w : V → V → ℤ) {L : ℕ} {S : Finset V} {m : ℕ}
  {U : Finset V} (he : N.recognize w L m S = some U) :
  U ⊆ S ∧ S.card ≤ U.card + m ∧ ATSPCore.starts (N.low w) U (L + 1) = ∅ ∧ (N.canonical w U).represents w
ATSPCore.search_size {V : Type} (H E : V → V → Prop) (L m : ℕ) (S : Finset V) :
  ATSPCore.nodes (ATSPCore.obstruction H E L) m S ≤ (m + 1) * (L + 2) ^ m
ATSPCore.Word.correct {V Q : Type} [Fintype Q] (w : ATSPCore.Word.Step V Q) (k : ℕ) (S : Finset V) (x y : Q) (b : ℤ)
  (hs : S.card ≤ 2 ^ k) : ATSPCore.Word.Le (ATSPCore.Word.solve w k S x y) b ↔ ATSPCore.Word.Feasible w S x y b
ATSPCore.Word.calls_bound (B k q : ℕ) : ATSPCore.Word.calls B k q ≤ 4 ^ q * (1 + 4 * B) ^ k
def ATSPCore.branch : ℕ → ℕ → ℕ → ℕ → ℚ :=
fun p m d s => ↑(p.choose (d + s)) * ↑((d + s).choose d) * ↑(m.choose d) * 4 ^ (m + s)
ATSPCore.branch_tilt {p m h d s : ℕ} (hp : 2 * h ≤ p) (hh : d + s ≤ h) (hm : d ≤ m) {t : ℚ} (ht : 0 < t) :
  ATSPCore.branch p m d s ≤ ↑(p.choose h) * 4 ^ (m + h) * (1 + t) ^ h * (1 + 1 / (4 * t)) ^ m
ATSPCore.plain747 {p m d s : ℕ} (hp : 253 * p ≥ 747 * m) (hh : d + s ≤ m) :
  ATSPCore.branch p m d s ≤ (799 / 200) ^ (m + p)
ATSPCore.overlay94 {p m d s : ℕ} (hp : 3 * p ≥ 47 * m) (hh : d + s ≤ 2 * m) (hm : d ≤ m) :
  ATSPCore.branch p m d s ≤ (1967 / 1000) ^ (m + p)
ATSPCore.physical_cut {V I : Type} {N : ATSPCore.Network V I} {S : Finset V} {σ : Equiv.Perm V} {m : V → Option I}
  {E : V → V → Prop} {D w : V → V → ℤ} {L : ℕ} [Fintype V] (hd : ATSPCore.starts E S (L + 1) = ∅)
  (hv : (N.overlay w S E D).valid m σ) : ∃ P, P.Shape S L ∧ ATSPCore.Matching (N.overlay w S E D) P m ⇑σ
ATSPCore.split_exact {V I : Type} [Fintype V] {N : ATSPCore.Network V I} {S : Finset V} {E : V → V → Prop}
  {D w : V → V → ℤ} {L : ℕ} [Nontrivial V] (hd : ATSPCore.starts E S (L + 1) = ∅)
  (big : (L + 1) * (Finset.univ \ S).card < S.card) (hw : (N.overlay w S E D).represents w) (z : ℤ) :
  ATSPCore.SplitCost (N.overlay w S E D) S L z ↔ ∃ τ, ATSPCore.Tour τ ∧ ATSPCore.tourCost w τ ≤ z
ATSPCore.signal_support {V I : Type} [Fintype V] {P : ATSPCore.Parts V} {N : ATSPCore.Network V I} {m : V → Option I}
  {i : I} {v : V} {S : Finset V} {E : V → V → Prop} {D w : V → V → ℤ} {L : ℕ} {f : V → V} {B : Finset (V × V)}
  (shape : P.Shape S L) (hd : ATSPCore.starts E S (L + 1) = ∅) (h : ATSPCore.Matching (N.overlay w S E D) P m f)
  (s : ATSPCore.Signal P m f B i v) :
  ∃ H ⊆ P.R, v ∈ H ∧ H.card ≤ L + 3 ∧ ∀ (P' : ATSPCore.Parts V), H ⊆ P'.R → ATSPCore.Signal P' m f B i v
ATSPCore.Packing.solve_iff {V I : Type} {es : List V} [Fintype V] (N : ATSPCore.Network V I) (P : ATSPCore.Parts V)
  (B : Finset (V × V)) (e : ATSPCore.Word.Order P.exits es) (proper : ATSPCore.Proper P B) (k : ℕ)
  (size : P.letters.card ≤ 2 ^ k) (d : ℤ) :
  ATSPCore.Word.Le (ATSPCore.Packing.solve N P B es k) d ↔ ATSPCore.Routed N P B d
ATSPCore.Hungarian.correct {V : Type} {R U : Finset V} (sq : R.card = U.card) (w : ATSPCore.Hungarian.Table V) (c : ℤ) :
  ATSPCore.Word.Le (ATSPCore.Hungarian.solve R U w) c ↔ ATSPCore.Perfect R U w c
def ATSPCore.solve : {V I : Type} → [Fintype V] → [Fintype I] → ATSPCore.Network V I → Finset V → ℕ → ℕ → Option ℤ :=
fun {V I} [Fintype V] [Fintype I] N S L k =>
  have m := (Finset.univ \ S).card;
  have h := (L + 1) * m;
  ATSPCore.Word.best (Finset.range (m + 1)) fun d =>
    ATSPCore.Word.best (Finset.range (h + 1 - d)) fun s =>
      ATSPCore.Word.best (ATSPCore.cutsOf S d s) fun P => ATSPCore.priceCut N S P L k
ATSPCore.solver_correct {V I : Type} [Fintype V] [Fintype I] {N : ATSPCore.Network V I} {S : Finset V}
  {E : V → V → Prop} {D w : V → V → ℤ} {L k : ℕ} [Nontrivial V] (hd : ATSPCore.starts E S (L + 1) = ∅)
  (big : (L + 1) * (Finset.univ \ S).card < S.card) (hw : (N.overlay w S E D).represents w)
  (levels : (L + 2) * (Finset.univ \ S).card ≤ 2 ^ k) (z : ℤ) :
  ATSPCore.Word.Le (ATSPCore.solve (N.overlay w S E D) S L k) z ↔ ∃ τ, ATSPCore.Tour τ ∧ ATSPCore.tourCost w τ ≤ z
ATSPCore.solver_recognized {V I : Type} [Fintype V] [Fintype I] {N : ATSPCore.Network V I} {S : Finset V}
  {w : V → V → ℤ} {L k : ℕ} [Nontrivial V] {b : ℕ} (he : N.recognize w L b Finset.univ = some S)
  (big : (L + 1) * (Finset.univ \ S).card < S.card) (levels : (L + 2) * (Finset.univ \ S).card ≤ 2 ^ k) (z : ℤ) :
  ATSPCore.Word.Le (ATSPCore.solve (N.canonical w S) S L k) z ↔ ∃ τ, ATSPCore.Tour τ ∧ ATSPCore.tourCost w τ ≤ z
ATSPCore.candidate_bound (V I : Type) [Fintype V] [Fintype I] (L : ℕ) :
  ATSPCore.candidates V I L ≤ ATSPCore.extras (Fintype.card V) (Fintype.card I) L
ATSPCore.layer_bound {V : Type} [Fintype V] (S : Finset V) (d s L k : ℕ) :
  ↑(∑ P ∈ ATSPCore.cutsOf S d s with P.Shape S L, ATSPCore.visits P k) ≤
    ATSPCore.branch S.card (Finset.univ \ S).card d s * ↑(ATSPCore.visitFactor (Finset.univ \ S).card s k)
ATSPCore.Hungarian.build_bound {V : Type} {R U : Finset V} {w : ATSPCore.Hungarian.Table V} {b : ℤ}
  {a : ATSPCore.Hungarian.Plan V} {l : List V} (price : ATSPCore.Hungarian.Priced R U w b) (hb : 0 ≤ b) (nd : l.Nodup)
  (sub : l.toFinset ⊆ R) (he : ATSPCore.Hungarian.build w U l = some a) :
  ATSPCore.Hungarian.Within R U a.d (4 ^ (l.length * (U.card + 1)) * ((↑U.card + 1) * b))
def ATSPCore.Factors : {V I : Type} → ATSPCore.Network V I → Finset V → (V → V → ℤ) → Prop :=
fun {V I} N S w =>
  ∀ u ∈ S,
    ∀ v ∈ S,
      u ≠ v →
        (∃ i, N.emit u i ∧ N.accept i v ∧ N.F u i + N.K i v = w u v) ∧
          ∀ (i : I), N.emit u i → N.accept i v → w u v ≤ N.F u i + N.K i v
def ATSPCore.Minimum : {V : Type} → [Fintype V] → (V → V → ℤ) → Option ℤ → Prop :=
fun {V} [Fintype V] w answer =>
  ∃ z,
    answer = some z ∧
      (∃ σ, ATSPCore.Tour σ ∧ ATSPCore.tourCost w σ = z) ∧
        ∀ (σ : Equiv.Perm V), ATSPCore.Tour σ → z ≤ ATSPCore.tourCost w σ
ATSPCore.plain_minimum {V I : Type} {N : ATSPCore.Network V I} {S : Finset V} {w : V → V → ℤ} [Fintype V] [Nontrivial V]
  [Fintype I] (h : ATSPCore.Factors N S w) (hp : 2 * (Finset.univ \ S).card ≤ S.card) :
  ATSPCore.Minimum w (ATSPCore.solve (N.overlay w S (fun x x_1 => False) w) S 0 (ATSPCore.levels S 0))
ATSPCore.solver_minimum {V I : Type} {N : ATSPCore.Network V I} {S : Finset V} {w D : V → V → ℤ} {E : V → V → Prop}
  {L : ℕ} [Fintype V] [Nontrivial V] [Fintype I] (hd : ATSPCore.starts E S (L + 1) = ∅)
  (big : (L + 1) * (Finset.univ \ S).card < S.card) (hw : (N.overlay w S E D).represents w) :
  ATSPCore.Minimum w (ATSPCore.solve (N.overlay w S E D) S L (ATSPCore.levels S L))
ATSPCore.Stream.plain_optimum {V I : Type} [Fintype V] [Fintype I] [Nontrivial V] {N : ATSPCore.Network V I}
  {S : Finset V} {w : V → V → ℤ} (h : ATSPCore.Factors N S w) (hp : 2 * (Finset.univ \ S).card ≤ S.card) :
  ATSPCore.Minimum w (ATSPCore.Stream.optimize (N.overlay w S (fun x x_1 => False) w) S 0)
ATSPCore.Stream.overlay_optimum {V I : Type} [Fintype V] [Fintype I] [Nontrivial V] {N : ATSPCore.Network V I}
  {S : Finset V} {w D : V → V → ℤ} {E : V → V → Prop} {L : ℕ} (hd : ATSPCore.starts E S (L + 1) = ∅)
  (big : (L + 1) * (Finset.univ \ S).card < S.card) (hw : (N.overlay w S E D).represents w) :
  ATSPCore.Minimum w (ATSPCore.Stream.optimize (N.overlay w S E D) S L)
ATSPCore.Stream.optimize_eq {V I : Type} [Fintype V] [Fintype I] (N : ATSPCore.Network V I) (S : Finset V) (L : ℕ) :
  ATSPCore.Stream.optimize N S L = ATSPCore.solve N S L (ATSPCore.levels S L)
ATSPCore.Stream.plain_calls {V : Type} [Fintype V] (I : Type) [Fintype I] [Nonempty V] (S : Finset V)
  (hp : 2 * (Finset.univ \ S).card ≤ S.card) :
  have m := (Finset.univ \ S).card;
  ↑(ATSPCore.Stream.total I S 0) ≤
    ↑(S.card.choose m) * 36 ^ m * ↑(ATSPCore.Stream.overhead (Fintype.card V) m (Fintype.card I) 0)
ATSPCore.Stream.overlay_calls {V : Type} [Fintype V] (I : Type) [Fintype I] [Nonempty V] (S : Finset V) (L : ℕ)
  (hp : 2 * ((L + 1) * (Finset.univ \ S).card) ≤ S.card) {t : ℚ} (ht : 0 < t) :
  have m := (Finset.univ \ S).card;
  have h := (L + 1) * m;
  ↑(ATSPCore.Stream.total I S L) ≤
    ↑(S.card.choose h) * 4 ^ (m + h) * (1 + t) ^ h * (1 + 1 / (4 * t)) ^ m *
      ↑(ATSPCore.Stream.overhead (Fintype.card V) m (Fintype.card I) L)
ATSPCore.Stream.traversal_bound {B : ℕ} (hb : 1 ≤ B) (k q : ℕ) :
  ATSPCore.Stream.events B k q ≤ (2 + 2 * q) * (4 ^ q * (1 + 4 * B) ^ k)
ATSPCore.Stream.word_depth (k q : ℕ) : ATSPCore.Stream.wordDepth k q ≤ 1 + k * (q + 2)
ATSPCore.tilt {p m h d s : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (hp : 2 * h ≤ p)
  (hh : d + s ≤ h) (hm : d ≤ m) {t : K} (ht : 0 < t) :
  ↑(ATSPCore.branch p m d s) ≤ ↑(p.choose h) * 4 ^ (m + h) * (1 + t) ^ h * (1 + 1 / (4 * t)) ^ m
def ATSPCore.Stream.Room : ℕ → ℕ → Prop :=
fun n a => 1048576 ≤ Nat.clog 2 (n + 1) ∧ 1048576 * a * Nat.clog 2 (n + 1) ≤ n
ATSPCore.Stream.eventual_room (f : ℕ → ℕ) (hf : ∀ (C : ℕ), ∃ N, ∀ n ≥ N, C * f n * Nat.clog 2 (n + 1) ≤ n) :
  ∃ N, ∀ n ≥ N, ATSPCore.Stream.Room n (f n)
ATSPCore.Stream.fixed_room (a : ℕ) : ∃ N, ∀ n ≥ N, ATSPCore.Stream.Room n a
ATSPCore.Stream.reported_calls {V : Type} [Fintype V] [Nonempty V] (I : Type) [Fintype I] (S : Finset V)
  (h : ATSPCore.Stream.Room (Fintype.card V) (Fintype.card I)) :
  have p := S.card;
  have m := (Finset.univ \ S).card;
  have n := Fintype.card V;
  (9 * m ≤ p → ↑(ATSPCore.Stream.total I S 0) ≤ (1960 / 1000) ^ n) ∧
    (3 * m ≤ p → ↑(ATSPCore.Stream.total I S 0) ≤ (3951 / 1000) ^ n) ∧
      (747 * m ≤ 253 * p → ↑(ATSPCore.Stream.total I S 0) ≤ (3998 / 1000) ^ n) ∧
        (17 * m ≤ 3 * p → ↑(ATSPCore.Stream.total I S 1) ≤ (3841 / 1000) ^ n) ∧
          (47 * m ≤ 3 * p → ↑(ATSPCore.Stream.total I S 1) ≤ (1968 / 1000) ^ n)
ATSPCore.clamp_walks {V : Type} (E : V → V → Prop) (S : Finset V) {n : ℕ} (hs : S.card ≤ n) (L : ℕ) :
  ATSPCore.starts E S (min L (n - 1) + 1) = ATSPCore.starts E S (L + 1)
ATSPCore.clamped_failure {V I : Type} (S : Finset V) [Fintype V] (N : ATSPCore.Network V I) (w : V → V → ℤ) (L m : ℕ) :
  N.recognize w (ATSPCore.cap V L) m S = none ↔ ¬∃ U, ATSPCore.Fits (N.Admits w L) S m U
ATSPCore.clamped_nodes {V I : Type} (S : Finset V) [Fintype V] (N : ATSPCore.Network V I) (w : V → V → ℤ) (L m : ℕ) :
  ATSPCore.nodes (ATSPCore.obstruction (N.high w) (N.low w) (ATSPCore.cap V L)) m S ≤ (m + 1) * (L + 2) ^ m
ATSPCore.Fallback.optimum {V : Type} [Fintype V] (w : V → V → ℤ) (a : V) [Nontrivial V] :
  ATSPCore.Minimum w (ATSPCore.Fallback.solve w a)
ATSPCore.Fallback.calls {V : Type} [Fintype V] (a : V) :
  have n := Fintype.card V;
  have k := Nat.clog 2 n;
  ∑ b ∈ Finset.univ.erase a, ATSPCore.visits (ATSPCore.Fallback.cut a b) k ≤
    (n - 1) * (4 ^ (n - 1) * (1 + 4 * (2 * n)) ^ k)
def ATSPCore.Answer : {V : Type} → [Fintype V] → (V → V → ℤ) → Option ℤ → Prop :=
fun {V} [Fintype V] w x => if 1 < Fintype.card V then ATSPCore.Minimum w x else x = some 0
def ATSPCore.dispatch : {V I : Type} →
  [Fintype V] →
    [Fintype I] → ATSPCore.Network V I → (V → V → ℤ) → Finset V → ℕ → (V → V → Prop) → (V → V → ℤ) → Option ℤ :=
fun {V I} [Fintype V] [Fintype I] N w S L E D =>
  if h : 1 < Fintype.card V then
    if (ATSPCore.cap V L + 1) * (Finset.univ \ S).card < S.card then
      ATSPCore.Stream.optimize (N.overlay w S E D) S (ATSPCore.cap V L)
    else ATSPCore.Fallback.solve w (Classical.choice ⋯)
  else some 0
ATSPCore.dispatch_correct {V I : Type} [Fintype V] [Fintype I] (N : ATSPCore.Network V I) (w : V → V → ℤ) {S : Finset V}
  {L : ℕ} {E : V → V → Prop} {D : V → V → ℤ} (hd : ATSPCore.starts E S (L + 1) = ∅)
  (hw : (N.overlay w S E D).represents w) : ATSPCore.Answer w (ATSPCore.dispatch N w S L E D)
ATSPCore.factor_dispatch {V I : Type} [Fintype V] [Fintype I] (N : ATSPCore.Network V I) (w : V → V → ℤ) {S : Finset V}
  (h : ATSPCore.Factors N S w) : ATSPCore.Answer w (ATSPCore.dispatch N w S 0 (fun x x_1 => False) w)
def ATSPCore.recover : {V I : Type} →
  [Fintype V] → [Fintype I] → ATSPCore.Network V I → (V → V → ℤ) → ℕ → ℕ → Option ℤ :=
fun {V I} [Fintype V] [Fintype I] N w L m =>
  (N.recognize w (ATSPCore.cap V L) m Finset.univ).bind fun S => ATSPCore.dispatch N w S L (N.low w) w
ATSPCore.recover_spec {V I : Type} [Fintype V] [Fintype I] (N : ATSPCore.Network V I) (w : V → V → ℤ) (L m : ℕ) :
  if ∃ S, ATSPCore.Fits (N.Admits w L) Finset.univ m S then ATSPCore.Answer w (ATSPCore.recover N w L m)
  else ATSPCore.recover N w L m = none
ATSPCore.Hungarian.history_length {V : Type} {l : List V} (w : ATSPCore.Hungarian.Table V) (U : Finset V)
  (nd : l.Nodup) : (ATSPCore.Hungarian.history w U l).length ≤ l.length * (U.card + 1)
ATSPCore.Hungarian.history_bound {V : Type} {R U : Finset V} {w : ATSPCore.Hungarian.Table V} {l : List V} {b : ℤ}
  (price : ATSPCore.Hungarian.Priced R U w b) (hb : 0 ≤ b) (nd : l.Nodup) (sub : l.toFinset ⊆ R)
  (z : ATSPCore.Hungarian.Tree V) :
  z ∈ ATSPCore.Hungarian.history w U l →
    ATSPCore.Hungarian.Within R U z.d (4 ^ (l.length * (U.card + 1)) * ((↑U.card + 1) * b))
def ATSPCore.Hungarian.scanBits : ℕ → ℕ → ℕ → ℕ :=
fun r u b => 2 * (r * (u + 1)) + u + b + 3
ATSPCore.Hungarian.scan_bounds {V : Type} {R U : Finset V} {w : ATSPCore.Hungarian.Table V} (b : ℕ)
  (price : ATSPCore.Hungarian.Priced R U w (2 ^ b)) {z : ATSPCore.Hungarian.Tree V}
  (hz : z ∈ ATSPCore.Hungarian.history w U R.toList) :
  have K := 2 ^ ATSPCore.Hungarian.scanBits R.card U.card b;
  ∀ x ∈ R, ∀ y ∈ U, |z.d.p x| < K ∧ |z.d.q y| < K ∧ |z.d.p x + z.d.q y| < K ∧ |ATSPCore.Hungarian.slack w z (x, y)| < K
ATSPCore.Hungarian.edge_scans {V I : Type} [Fintype I] {N : ATSPCore.Network V I} (b : ℕ)
  (h : ATSPCore.Bounded N (2 ^ b)) (P : ATSPCore.Parts V) (A : Finset I) (H : Finset V) (r : V → Option I) (t : V → V) :
  have w := ATSPCore.edgeCost N P A H r t;
  have log := ATSPCore.Hungarian.history w P.U P.R.toList;
  log.length ≤ P.R.card * (P.U.card + 1) ∧
    ∀ z ∈ log,
      ∀ x ∈ P.R,
        ∀ y ∈ P.U, |ATSPCore.Hungarian.slack w z (x, y)| < 2 ^ ATSPCore.Hungarian.scanBits P.R.card P.U.card (b + 1)
structure ATSPCore.Circuit.Net (I O : Type) : Type
number of parameters: 2
fields:
  ATSPCore.Circuit.Net.ops : List (ATSPCore.Circuit.Instruction I)
  ATSPCore.Circuit.Net.read : O → ATSPCore.Circuit.Pin I
  ATSPCore.Circuit.Net.ok : ATSPCore.Circuit.ordered self.ops
  ATSPCore.Circuit.Net.valid : ∀ (o : O), ATSPCore.Circuit.Pin.valid self.ops.length (self.read o)
constructor:
  ATSPCore.Circuit.Net.mk {I O : Type} (ops : List (ATSPCore.Circuit.Instruction I)) (read : O → ATSPCore.Circuit.Pin I)
    (ok : ATSPCore.Circuit.ordered ops) (valid : ∀ (o : O), ATSPCore.Circuit.Pin.valid ops.length (read o)) :
    ATSPCore.Circuit.Net I O
ATSPCore.Circuit.Makes.compiled {X I : Type} {x : X → I → Bool} {k : ℕ} {D : ATSPCore.Circuit.Bank X}
  (h : ATSPCore.Circuit.Makes (ATSPCore.Circuit.given x) k D) (z : X) (o : D.Name) :
  h.net.run (x z) o = true ↔ D.wire o z
ATSPCore.Circuit.make {X I : Type} {G : ATSPCore.Circuit.Bank X} {k : ℕ} [Fintype I] [ATSPCore.Emit.Enum I]
  [DecidableEq I] (f : I → ATSPCore.Circuit.Wire X) (h : (i : I) → ATSPCore.Circuit.Has G k (f i)) :
  ATSPCore.Circuit.Makes G (Fintype.card I * k) (ATSPCore.Circuit.Bank.of f)
ATSPCore.Circuit.iterate {D : ℕ → Type} (base : D 0) (step : (i : ℕ) → D i → D (i + 1)) (i : ℕ) : D i
ATSPCore.Circuit.foldList {α : Type} {D : List α → Type} (nil : D []) (cons : (a : α) → (l : List α) → D l → D (a :: l))
  (l : List α) : D l
structure ATSPCore.Circuit.Instance (V I : Type) (b : ℕ) : Type
number of parameters: 3
fields:
  ATSPCore.Circuit.Instance.N : ATSPCore.Network V I
  ATSPCore.Circuit.Instance.w : V → V → ℤ
  ATSPCore.Circuit.Instance.price : ∀ (u v : V), ATSPCore.Circuit.fits (self.w u v) b
  ATSPCore.Circuit.Instance.row : ∀ (u : V) (i : I), ATSPCore.Circuit.fits (self.N.F u i) b
  ATSPCore.Circuit.Instance.col : ∀ (i : I) (v : V), ATSPCore.Circuit.fits (self.N.K i v) b
constructor:
  ATSPCore.Circuit.Instance.mk {V I : Type} {b : ℕ} (N : ATSPCore.Network V I) (w : V → V → ℤ)
    (price : ∀ (u v : V), ATSPCore.Circuit.fits (w u v) b) (row : ∀ (u : V) (i : I), ATSPCore.Circuit.fits (N.F u i) b)
    (col : ∀ (i : I) (v : V), ATSPCore.Circuit.fits (N.K i v) b) : ATSPCore.Circuit.Instance V I b
def ATSPCore.Circuit.oracleNet : (V I : Type) →
  [inst : Fintype V] →
    [inst_1 : Fintype I] →
      [ATSPCore.Emit.Enum V] → [ATSPCore.Emit.Enum I] → [DecidableEq V] → (b : ℕ) → ℕ → ATSPCore.Circuit.Engine V I b :=
fun V I [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I] [DecidableEq V] b L =>
  (ATSPCore.Circuit.oracleProgram V I b L).net
ATSPCore.Circuit.oracle_run {V I : Type} {b : ℕ} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] (a : ATSPCore.Circuit.Instance V I b) (L : ℕ) (S : Finset V) :
  ATSPCore.Circuit.Net.run (ATSPCore.Circuit.oracleNet V I b L) (ATSPCore.Circuit.load (a, S)) =
    ATSPCore.Circuit.vector (ATSPCore.Circuit.emittedIn (ATSPCore.Emit.Enum.items V) a L S)
def ATSPCore.Circuit.searchBits : {V I : Type} →
  [inst : Fintype V] →
    {b : ℕ} →
      ATSPCore.Emit.Order V →
        ATSPCore.Circuit.Engine V I b →
          (ATSPCore.Circuit.Address V I b → Bool) → ℕ → ATSPCore.Circuit.Run (Option (ATSPCore.Circuit.Mask V)) :=
fun {V I} [Fintype V] {b} o c x m => ATSPCore.Circuit.traverse o c x (min m (Fintype.card V)) fun x => true
def ATSPCore.Circuit.SearchAnswer : {V I : Type} →
  [Fintype V] → {b : ℕ} → ATSPCore.Circuit.Instance V I b → ℕ → ℕ → Option (ATSPCore.Circuit.Mask V) → Prop :=
fun {V I} [Fintype V] {b} a L m x =>
  match x with
  | none => ¬∃ S, ATSPCore.Fits (a.N.Admits a.w L) Finset.univ m S
  | some u => ∃ S, u = ATSPCore.Circuit.vector S ∧ ATSPCore.Fits (a.N.Admits a.w L) Finset.univ m S
def ATSPCore.Circuit.time : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun n g L m => (m + 1) * (L + 2) ^ m * ATSPCore.Circuit.localTicks n g
def ATSPCore.Circuit.live : ℕ → ℕ → ℕ → ℕ :=
fun n g m => g + (m + 1) * (4 * n + 10)
ATSPCore.Circuit.recognition_resources (V I : Type) [Fintype V] [Fintype I] (b L : ℕ) :
  have n := Fintype.card V;
  have t := ATSPCore.cap V L;
  have g := ATSPCore.Circuit.obstructionGates n (Fintype.card I) b t;
  ∃ c,
    c.ops.length ≤ g ∧
      ∀ (o : ATSPCore.Emit.Order V) (a : ATSPCore.Circuit.Instance V I b) (m : ℕ),
        have r := ATSPCore.Circuit.searchBits o c (ATSPCore.Circuit.fields a) m;
        ATSPCore.Circuit.SearchAnswer a L m r.value ∧
          r.ticks ≤ ATSPCore.Circuit.time n g t (min m n) ∧ r.peak ≤ ATSPCore.Circuit.live n g (min m n)
ATSPCore.Circuit.oracle_implements {V I : Type} [Fintype V] {b : ℕ} [Fintype I] [ATSPCore.Emit.Enum V]
  [ATSPCore.Emit.Enum I] [DecidableEq V] (a : ATSPCore.Circuit.Instance V I b) (L : ℕ) :
  ATSPCore.Circuit.Implements (ATSPCore.Circuit.oracleNet V I b L) a L
ATSPCore.Circuit.oracle_size {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] (b L : ℕ) :
  (ATSPCore.Circuit.oracleNet V I b L).ops.length ≤
    ATSPCore.Circuit.obstructionGates (Fintype.card V) (Fintype.card I) b L
ATSPCore.Circuit.generated_recognition {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V]
  [ATSPCore.Emit.Enum I] [DecidableEq V] (b L : ℕ) :
  have n := Fintype.card V;
  have t := ATSPCore.cap V L;
  have g := ATSPCore.Circuit.obstructionGates n (Fintype.card I) b t;
  have c := ATSPCore.Circuit.oracleNet V I b t;
  c.ops.length ≤ g ∧
    ∀ (o : ATSPCore.Emit.Order V) (a : ATSPCore.Circuit.Instance V I b) (m : ℕ),
      have r := ATSPCore.Circuit.searchBits o c (ATSPCore.Circuit.fields a) m;
      ATSPCore.Circuit.SearchAnswer a L m r.value ∧
        r.ticks ≤ ATSPCore.Circuit.time n g t (min m n) ∧ r.peak ≤ ATSPCore.Circuit.live n g (min m n)
ATSPCore.Circuit.after_search {V I : Type} [Fintype V] {b L m : ℕ} {a : ATSPCore.Circuit.Instance V I b} [Fintype I]
  {r : Option (ATSPCore.Circuit.Mask V)} (h : ATSPCore.Circuit.SearchAnswer a L m r) :
  if ∃ S, ATSPCore.Fits (a.N.Admits a.w L) Finset.univ m S then
    ATSPCore.Answer a.w (ATSPCore.Circuit.optimizeAfter a L r)
  else ATSPCore.Circuit.optimizeAfter a L r = none
inductive ATSPCore.Cells.Cmd : Type → Type
number of parameters: 1
constructors:
ATSPCore.Cells.Cmd.nop : {A : Type} → ATSPCore.Cells.Cmd A
ATSPCore.Cells.Cmd.gate : {A : Type} → (Bool → Bool → Bool) → A → A → A → ATSPCore.Cells.Cmd A
ATSPCore.Cells.Cmd.seq : {A : Type} → ATSPCore.Cells.Cmd A → ATSPCore.Cells.Cmd A → ATSPCore.Cells.Cmd A
ATSPCore.Cells.Cmd.test : {A : Type} → A → ATSPCore.Cells.Cmd A → ATSPCore.Cells.Cmd A → ATSPCore.Cells.Cmd A
ATSPCore.Cells.Cmd.loop : {A : Type} → ℕ → A → ATSPCore.Cells.Cmd A → ATSPCore.Cells.Cmd A
inductive ATSPCore.Cells.Runs : {A : Type} →
  [DecidableEq A] → ATSPCore.Cells.Cmd A → ATSPCore.Cells.Store A → ATSPCore.Cells.Store A → ℕ → Prop
number of parameters: 2
constructors:
ATSPCore.Cells.Runs.nop : ∀ {A : Type} [inst : DecidableEq A] (s : ATSPCore.Cells.Store A),
  ATSPCore.Cells.Runs ATSPCore.Cells.Cmd.nop s s 0
ATSPCore.Cells.Runs.gate : ∀ {A : Type} [inst : DecidableEq A] (f : Bool → Bool → Bool) (a b c : A)
  (s : ATSPCore.Cells.Store A),
  ATSPCore.Cells.Runs (ATSPCore.Cells.Cmd.gate f a b c) s (Function.update s c (f (s a) (s b))) 1
ATSPCore.Cells.Runs.seq : ∀ {A : Type} [inst : DecidableEq A] {p q : ATSPCore.Cells.Cmd A}
  {s s₁ s₂ : ATSPCore.Cells.Store A} {t u : ℕ},
  ATSPCore.Cells.Runs p s s₁ t → ATSPCore.Cells.Runs q s₁ s₂ u → ATSPCore.Cells.Runs (p.seq q) s s₂ (t + u)
ATSPCore.Cells.Runs.yes : ∀ {A : Type} [inst : DecidableEq A] {a : A} {p q : ATSPCore.Cells.Cmd A}
  {s s' : ATSPCore.Cells.Store A} {t : ℕ},
  s a = true → ATSPCore.Cells.Runs p s s' t → ATSPCore.Cells.Runs (ATSPCore.Cells.Cmd.test a p q) s s' (t + 1)
ATSPCore.Cells.Runs.no : ∀ {A : Type} [inst : DecidableEq A] {a : A} {p q : ATSPCore.Cells.Cmd A}
  {s s' : ATSPCore.Cells.Store A} {t : ℕ},
  s a = false → ATSPCore.Cells.Runs q s s' t → ATSPCore.Cells.Runs (ATSPCore.Cells.Cmd.test a p q) s s' (t + 1)
ATSPCore.Cells.Runs.exit : ∀ {A : Type} [inst : DecidableEq A] {k : ℕ} {a : A} {p : ATSPCore.Cells.Cmd A}
  {s : ATSPCore.Cells.Store A}, s a = false → ATSPCore.Cells.Runs (ATSPCore.Cells.Cmd.loop k a p) s s 1
ATSPCore.Cells.Runs.step : ∀ {A : Type} [inst : DecidableEq A] {k : ℕ} {a : A} {p : ATSPCore.Cells.Cmd A}
  {s s₁ s₂ : ATSPCore.Cells.Store A} {t u : ℕ},
  s a = true →
    ATSPCore.Cells.Runs p s s₁ t →
      ATSPCore.Cells.Runs (ATSPCore.Cells.Cmd.loop k a p) s₁ s₂ u →
        ATSPCore.Cells.Runs (ATSPCore.Cells.Cmd.loop (k + 1) a p) s s₂ (t + u + 1)
def ATSPCore.Cells.searchCmd : {X V : Type} →
  [inst : Fintype V] →
    ATSPCore.Emit.Order V → ATSPCore.Circuit.Net (X ⊕ V) V → ℕ → ATSPCore.Cells.Cmd (ATSPCore.Cells.Slot X V) :=
fun {X V} [Fintype V] o c d =>
  (ATSPCore.Cells.put false ATSPCore.Cells.Slot.found).seq
    ((ATSPCore.Cells.each o.items fun v => ATSPCore.Cells.put true (ATSPCore.Cells.Slot.mask d v)).seq
      (ATSPCore.Cells.levelAt o c d))
ATSPCore.Cells.search_sim {X V : Type} [Fintype V] (o : ATSPCore.Emit.Order V) {c : ATSPCore.Circuit.Net (X ⊕ V) V}
  {x : X → Bool} (d : ℕ) (s : ATSPCore.Cells.Store (ATSPCore.Cells.Slot X V)) (h0 : s ATSPCore.Cells.Slot.zero = false)
  (hi : ∀ (i : X), s (ATSPCore.Cells.Slot.input i) = x i) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Cells.searchCmd o c d) s s' t ∧
      ATSPCore.Cells.answer s' = (ATSPCore.Circuit.traverse o c x d fun x => true).value ∧
        t ≤ (7 * Fintype.card V + 7) * (ATSPCore.Circuit.traverse o c x d fun x => true).ticks + Fintype.card V + 1
ATSPCore.Cells.cell_recognition {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] (b L : ℕ) :
  have n := Fintype.card V;
  have t := ATSPCore.cap V L;
  have g := ATSPCore.Circuit.obstructionGates n (Fintype.card I) b t;
  have c := ATSPCore.Circuit.oracleNet V I b t;
  c.ops.length ≤ g ∧
    ∀ (o : ATSPCore.Emit.Order V) (m : ℕ),
      have d := min m n;
      (ATSPCore.Cells.searchCmd o c d).size ≤ (d + 1) * (2 * g + 24 * n + 43) + 2 * n + 4 ∧
        (ATSPCore.Cells.work (ATSPCore.Cells.searchCmd o c d)).card ≤ g + n + 2 + (d + 1) * (5 * n + 4) ∧
          ∀ (a : ATSPCore.Circuit.Instance V I b)
            (s : ATSPCore.Cells.Store (ATSPCore.Cells.Slot (ATSPCore.Circuit.Address V I b) V)),
            s ATSPCore.Cells.Slot.zero = false →
              (∀ (i : ATSPCore.Circuit.Address V I b), s (ATSPCore.Cells.Slot.input i) = ATSPCore.Circuit.fields a i) →
                ∃ s' u,
                  ATSPCore.Cells.Runs (ATSPCore.Cells.searchCmd o c d) s s' u ∧
                    ATSPCore.Cells.answer s' = (ATSPCore.Circuit.searchBits o c (ATSPCore.Circuit.fields a) m).value ∧
                      ATSPCore.Circuit.SearchAnswer a L m (ATSPCore.Cells.answer s') ∧
                        u ≤ (7 * n + 7) * ATSPCore.Circuit.time n g t d + n + 1
ATSPCore.Cells.Runs.rename {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B} (hf : Function.Injective f)
  {p : ATSPCore.Cells.Cmd A} {s s' : ATSPCore.Cells.Store A} {t : ℕ} (h : ATSPCore.Cells.Runs p s s' t)
  (S : ATSPCore.Cells.Store B) :
  (∀ (x : A), S (f x) = s x) →
    ∃ S',
      ATSPCore.Cells.Runs (ATSPCore.Cells.Cmd.rename f p) S S' t ∧
        (∀ (x : A), S' (f x) = s' x) ∧ ∀ (z : B), (∀ (x : A), f x ≠ z) → S' z = S z
ATSPCore.Cells.binary_run {A : Type} [DecidableEq A] {row : ℕ → A} {carry : A} (n : ℕ)
  (inj : ∀ (i j : ℕ), row i = row j → i = j) (ws : List A) :
  (∀ w ∈ ws, ATSPCore.Cells.Lane row carry w) →
    ∀ (s : ATSPCore.Cells.Store A),
      ∃ s' t,
        ATSPCore.Cells.Runs (ATSPCore.Cells.binaryCmd row carry n ws) s s' t ∧
          t ≤ n + ws.length * (2 * n) ∧
            (∀ j < n, s' (row j) = decide (j < ATSPCore.Meter.number (List.map s ws))) ∧
              ∀ (z : A), (∀ j < n, z ≠ row j) → z ≠ carry → s' z = s z
ATSPCore.Cells.pick_run {A : Type} [DecidableEq A] (row : ℕ → A) (body : ℕ → ATSPCore.Cells.Cmd A) (v k i : ℕ)
  (s s' : ATSPCore.Cells.Store A) (u : ℕ) :
  i ≤ v →
    (∀ (j : ℕ), i ≤ j → j < i + k → s (row j) = decide (j < v)) →
      ATSPCore.Cells.Runs (body (min v (i + k))) s s' u →
        ∃ t ≤ k + 1, ATSPCore.Cells.Runs (ATSPCore.Cells.pickCmd row body i k) s s' (u + t)
def ATSPCore.Cells.frontCmd : (V I : Type) →
  [inst : Fintype V] →
    [inst_1 : Fintype I] →
      (b : ℕ) →
        [ATSPCore.Emit.Enum V] →
          [ATSPCore.Emit.Enum I] →
            [DecidableEq V] →
              [DecidableEq I] → ATSPCore.Emit.Order V → ℕ → ℕ → ATSPCore.Cells.Cmd (ATSPCore.Cells.Cell V I b) :=
fun V I [Fintype V] [Fintype I] b [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I] [DecidableEq V] [DecidableEq I] o J K =>
  (ATSPCore.Cells.binaryCmd (fun i => Sum.inr (ATSPCore.Cells.Aux.depthRow i)) (Sum.inr ATSPCore.Cells.Aux.carry)
        (Fintype.card V - 1) (ATSPCore.Cells.depthWord V I b J)).seq
    ((ATSPCore.Cells.binaryCmd (fun i => Sum.inr (ATSPCore.Cells.Aux.budgetRow i)) (Sum.inr ATSPCore.Cells.Aux.carry)
          (Fintype.card V) (ATSPCore.Cells.budgetWord V I b K)).seq
      ((ATSPCore.Cells.selectCmd V I b o).seq
        (ATSPCore.Cells.Cmd.test (Sum.inl ATSPCore.Cells.Slot.found)
          ((ATSPCore.Cells.detectCmd V I b).seq (ATSPCore.Cells.wireCmd V I b)) ATSPCore.Cells.Cmd.nop)))
ATSPCore.Cells.front_run {V I : Type} [Fintype V] [Fintype I] {b : ℕ} [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (o : ATSPCore.Emit.Order V) (J K : ℕ) (a : ATSPCore.Circuit.Instance V I b)
  (s : ATSPCore.Cells.Store (ATSPCore.Cells.Cell V I b)) (h : ATSPCore.Cells.Loaded V I b a s) :
  have depth := List.map s (ATSPCore.Cells.depthWord V I b J);
  have budget := List.map s (ATSPCore.Cells.budgetWord V I b K);
  have t := ATSPCore.cap V (ATSPCore.Meter.number depth);
  have d := min (ATSPCore.Meter.number budget) (Fintype.card V);
  have g := ATSPCore.Circuit.obstructionGates (Fintype.card V) (Fintype.card I) b t;
  ∃ s' u,
    ATSPCore.Cells.Runs (ATSPCore.Cells.frontCmd V I b o J K) s s' u ∧
      ATSPCore.Cells.frontAnswer V I b s' =
          (ATSPCore.Circuit.searchBits o (ATSPCore.Circuit.oracleNet V I b t) (ATSPCore.Circuit.fields a)
              (ATSPCore.Meter.number budget)).value ∧
        ATSPCore.Circuit.SearchAnswer a (ATSPCore.Meter.number depth) (ATSPCore.Meter.number budget)
            (ATSPCore.Cells.frontAnswer V I b s') ∧
          ATSPCore.Cells.Loaded V I b a s' ∧
            (∀ j < Fintype.card V - 1,
                s' (Sum.inr (ATSPCore.Cells.Aux.depthRow j)) = decide (j < ATSPCore.Meter.number depth)) ∧
              (∀ (m : ATSPCore.Circuit.Mask V),
                  ATSPCore.Cells.frontAnswer V I b s' = some m →
                    ATSPCore.Emit.unpackData (ATSPCore.Cells.ports V I b s') =
                        (ATSPCore.Meter.fitted a (ATSPCore.Circuit.subsetOf m) (a.N.low a.w) a.w ⋯).packet ∧
                      ATSPCore.Emit.unpackPrices (ATSPCore.Cells.ports V I b s') = ATSPCore.Meter.prices b a.w) ∧
                u ≤
                  ATSPCore.Cells.frontFee (Fintype.card V) (Fintype.card I) b J K +
                    (7 * Fintype.card V + 7) * ATSPCore.Circuit.time (Fintype.card V) g t d
ATSPCore.Cells.cell_front (V I : Type) [Fintype V] [Fintype I] (b : ℕ) [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (o : ATSPCore.Emit.Order V) (J K : ℕ) :
  (ATSPCore.Cells.frontCmd V I b o J K).size ≤ ATSPCore.Cells.frontCode (Fintype.card V) (Fintype.card I) b J K ∧
    (ATSPCore.Cells.frontWork V I b (ATSPCore.Cells.frontCmd V I b o J K)).card ≤
        ATSPCore.Cells.frontCells (Fintype.card V) (Fintype.card I) b ∧
      ∀ (a : ATSPCore.Circuit.Instance V I b) (s : ATSPCore.Cells.Store (ATSPCore.Cells.Cell V I b)),
        ATSPCore.Cells.Loaded V I b a s →
          have depth := List.map s (ATSPCore.Cells.depthWord V I b J);
          have budget := List.map s (ATSPCore.Cells.budgetWord V I b K);
          have t := ATSPCore.cap V (ATSPCore.Meter.number depth);
          have d := min (ATSPCore.Meter.number budget) (Fintype.card V);
          have g := ATSPCore.Circuit.obstructionGates (Fintype.card V) (Fintype.card I) b t;
          ∃ s' u,
            ATSPCore.Cells.Runs (ATSPCore.Cells.frontCmd V I b o J K) s s' u ∧
              ATSPCore.Cells.frontAnswer V I b s' =
                  (ATSPCore.Circuit.searchBits o (ATSPCore.Circuit.oracleNet V I b t) (ATSPCore.Circuit.fields a)
                      (ATSPCore.Meter.number budget)).value ∧
                ATSPCore.Circuit.SearchAnswer a (ATSPCore.Meter.number depth) (ATSPCore.Meter.number budget)
                    (ATSPCore.Cells.frontAnswer V I b s') ∧
                  ATSPCore.Cells.Loaded V I b a s' ∧
                    (∀ j < Fintype.card V - 1,
                        s' (Sum.inr (ATSPCore.Cells.Aux.depthRow j)) = decide (j < ATSPCore.Meter.number depth)) ∧
                      (∀ (m : ATSPCore.Circuit.Mask V),
                          ATSPCore.Cells.frontAnswer V I b s' = some m →
                            ATSPCore.Emit.unpackData (ATSPCore.Cells.ports V I b s') =
                                (ATSPCore.Meter.fitted a (ATSPCore.Circuit.subsetOf m) (a.N.low a.w) a.w ⋯).packet ∧
                              ATSPCore.Emit.unpackPrices (ATSPCore.Cells.ports V I b s') =
                                ATSPCore.Meter.prices b a.w) ∧
                        u ≤
                          ATSPCore.Cells.frontFee (Fintype.card V) (Fintype.card I) b J K +
                            (7 * Fintype.card V + 7) * ATSPCore.Circuit.time (Fintype.card V) g t d
def ATSPCore.Cells.evalCmd : {V Q : Type} →
  {b : ℕ} →
    [inst : Fintype V] →
      [inst_1 : Fintype Q] →
        ATSPCore.Emit.Order V →
          ATSPCore.Emit.Order Q →
            ATSPCore.Circuit.Arithmetic b → ℕ → ℕ → ATSPCore.Cells.Cmd (ATSPCore.Cells.WordCell V Q b) :=
fun {V Q} {b} [Fintype V] [Fintype Q] ov oq c n x => Nat.brecOn x (ATSPCore.Cells.evalCmd._f ov oq c n)
ATSPCore.Cells.eval_sim {V Q : Type} {b : ℕ} [DecidableEq V] [DecidableEq Q] [Fintype V] [Fintype Q]
  (ov : ATSPCore.Emit.Order V) (oq : ATSPCore.Emit.Order Q) (c : ATSPCore.Circuit.Arithmetic b) (n : ℕ)
  {w : ATSPCore.Word.Step V Q} {M : ℤ} (h : ATSPCore.StepBound w M) (pos : 0 ≤ M) (width : ↑n * M < 2 ^ b) (j : ℕ) :
  ATSPCore.Cells.Evaluates n w j (ATSPCore.Cells.cellTime ov.items.length oq.items.length b n j)
    (ATSPCore.Cells.evalCmd ov oq c n j)
ATSPCore.Cells.cell_time_pow {Nv Nq b n : ℕ} (hq : 1 ≤ Nq) (j q : ℕ) (h : q ≤ n) :
  ATSPCore.Cells.cellTime Nv Nq b n j q ≤ ATSPCore.Cells.callFee Nv Nq b n * (4 ^ q * (1 + 4 * Nq) ^ j)
ATSPCore.Cells.size_eval {V Q : Type} {b : ℕ} [Fintype V] [Fintype Q] (ov : ATSPCore.Emit.Order V)
  (oq : ATSPCore.Emit.Order Q) (c : ATSPCore.Circuit.Arithmetic b) (n j : ℕ) :
  (ATSPCore.Cells.evalCmd ov oq c n j).size + ATSPCore.Cells.nodeSize ov.items.length oq.items.length b n ≤
    2 ^ j *
      (ATSPCore.Cells.leafSize ov.items.length oq.items.length b +
        ATSPCore.Cells.nodeSize ov.items.length oq.items.length b n)
ATSPCore.Cells.eval_room {V Q : Type} {b : ℕ} [Fintype V] [Fintype Q] (ov : ATSPCore.Emit.Order V)
  (oq : ATSPCore.Emit.Order Q) (c : ATSPCore.Circuit.Arithmetic b) (n : ℕ) [DecidableEq V] [DecidableEq Q] (j : ℕ) :
  {z ∈ (ATSPCore.Cells.evalCmd ov oq c n j).cells |
        ∀ (x : Q) (v : V) (y : Q) (l : ATSPCore.Circuit.Lane b), z ≠ ATSPCore.Cells.WordCell.table x v y l}.card ≤
    ATSPCore.Cells.wordCells ov.items.length oq.items.length b n j
def ATSPCore.Cells.fallCmd : {V : Type} →
  {b e : ℕ} →
    [DecidableEq V] →
      [inst : Fintype V] →
        ATSPCore.Emit.Order V →
          ATSPCore.Circuit.Arithmetic e → ℕ → ℕ → V → ATSPCore.Cells.Cmd (ATSPCore.Cells.FallCell V b e) :=
fun {V} {b e} [DecidableEq V] [Fintype V] ov c n j a =>
  (ATSPCore.Cells.tableCmd ov).seq
    ((ATSPCore.Cells.clearScalar ATSPCore.Cells.FallCell.best).seq
      (ATSPCore.Cells.each ov.items fun v =>
        if v = a then ATSPCore.Cells.Cmd.nop else ATSPCore.Cells.guessCmd ov c n j a v))
ATSPCore.Cells.fall_run {V : Type} {b e : ℕ} [DecidableEq V] [Fintype V] (ov : ATSPCore.Emit.Order V)
  (c : ATSPCore.Circuit.Arithmetic e) {w : V → V → ℤ} (hw : ∀ (u v : V), ATSPCore.Circuit.fits (w u v) b)
  (width : ↑(Fintype.card V) * 2 ^ b < 2 ^ e) {j : ℕ} (hj : Fintype.card V - 1 ≤ 2 ^ j) (a : V)
  (s : ATSPCore.Cells.Store (ATSPCore.Cells.FallCell V b e)) (hs : ATSPCore.Cells.Priced w s) :
  ∃ s' u,
    ATSPCore.Cells.Runs (ATSPCore.Cells.fallCmd ov c (Fintype.card V) j a) s s' u ∧
      u ≤ ATSPCore.Cells.fallTime (Fintype.card V) e j ∧
        ATSPCore.Cells.Priced w s' ∧
          ∀ (l : ATSPCore.Circuit.Lane e),
            s' (ATSPCore.Cells.FallCell.best l) = ATSPCore.Circuit.packed e (ATSPCore.Fallback.hopSolve w a j) l
ATSPCore.Cells.fall_optimum {V : Type} {b e : ℕ} [DecidableEq V] [Fintype V] (ov : ATSPCore.Emit.Order V)
  (c : ATSPCore.Circuit.Arithmetic e) [Nontrivial V] {w : V → V → ℤ} (hw : ∀ (u v : V), ATSPCore.Circuit.fits (w u v) b)
  (width : ↑(Fintype.card V) * 2 ^ b < 2 ^ e) {j : ℕ} (hj : Fintype.card V - 1 ≤ 2 ^ j) (a : V)
  (s : ATSPCore.Cells.Store (ATSPCore.Cells.FallCell V b e)) (hs : ATSPCore.Cells.Priced w s) :
  ∃ s' u,
    ATSPCore.Cells.Runs (ATSPCore.Cells.fallCmd ov c (Fintype.card V) j a) s s' u ∧
      u ≤ ATSPCore.Cells.fallTime (Fintype.card V) e j ∧
        ATSPCore.Cells.Priced w s' ∧
          ∃ z,
            (∀ (l : ATSPCore.Circuit.Lane e),
                s' (ATSPCore.Cells.FallCell.best l) = ATSPCore.Circuit.packed e (some z) l) ∧
              ATSPCore.Minimum w (some z)
ATSPCore.Cells.fall_code {V : Type} {b e : ℕ} [DecidableEq V] [Fintype V] (ov : ATSPCore.Emit.Order V)
  (c : ATSPCore.Circuit.Arithmetic e) (n j : ℕ) (a : V) :
  (ATSPCore.Cells.fallCmd ov c n j a).size ≤ ATSPCore.Cells.fallCode (Fintype.card V) e n j
ATSPCore.Cells.fall_room {V : Type} {b e : ℕ} [DecidableEq V] [Fintype V] (ov : ATSPCore.Emit.Order V)
  (c : ATSPCore.Circuit.Arithmetic e) (n j : ℕ) (a : V) :
  {z ∈ (ATSPCore.Cells.fallCmd ov c n j a).cells |
        ∀ (u v : V) (i : Fin (b + 1)), z ≠ ATSPCore.Cells.FallCell.price u v i}.card ≤
    ATSPCore.Cells.fallCells (Fintype.card V) e n j
def ATSPCore.Cells.Optimizes : {V I : Type} →
  [Fintype V] →
    [Fintype I] →
      {b e : ℕ} → [DecidableEq V] → (ℕ → ATSPCore.Cells.Cmd (ATSPCore.Cells.RunCell V I b e)) → (ℕ → ℕ) → Prop :=
fun {V I} [Fintype V] [Fintype I] {b e} [DecidableEq V] opt T =>
  ∀ (a : ATSPCore.Circuit.Instance V I b) (L m : ℕ) (S : Finset V)
    (s : ATSPCore.Cells.Store (ATSPCore.Cells.RunCell V I b e)),
    1 < Fintype.card V →
      (ATSPCore.Cells.Loaded V I b a fun z => s (Sum.inl z)) →
        ATSPCore.Fits (a.N.Admits a.w L) Finset.univ m S →
          (ATSPCore.cap V L + 1) * (Finset.univ \ S).card < S.card →
            (ATSPCore.Emit.unpackData fun o => s (ATSPCore.Cells.portAt o)) =
                (ATSPCore.Meter.fitted a S (a.N.low a.w) a.w ⋯).packet →
              (ATSPCore.Emit.unpackPrices fun o => s (ATSPCore.Cells.portAt o)) = ATSPCore.Meter.prices b a.w →
                ∃ s' u,
                  ATSPCore.Cells.Runs (opt (ATSPCore.cap V L)) s s' u ∧
                    u ≤ T (ATSPCore.cap V L) ∧
                      ∀ (l : ATSPCore.Circuit.Lane e),
                        s' (ATSPCore.Cells.answerAt l) =
                          ATSPCore.Circuit.packed e
                            (ATSPCore.Stream.optimize (a.N.overlay a.w S (a.N.low a.w) a.w) S (ATSPCore.cap V L)) l
def ATSPCore.Cells.recoverCmd : {V I : Type} →
  [inst : Fintype V] →
    [inst_1 : Fintype I] →
      {b e : ℕ} →
        [DecidableEq V] →
          [ATSPCore.Emit.Enum V] →
            [ATSPCore.Emit.Enum I] →
              [DecidableEq I] →
                ATSPCore.Emit.Order V →
                  ℕ →
                    ℕ →
                      ATSPCore.Circuit.Arithmetic e →
                        ℕ →
                          (ℕ → ATSPCore.Cells.Cmd (ATSPCore.Cells.RunCell V I b e)) →
                            ATSPCore.Cells.Cmd (ATSPCore.Cells.RunCell V I b e) :=
fun {V I} [Fintype V] [Fintype I] {b e} [DecidableEq V] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I] [DecidableEq I] o
    J K c j opt =>
  (ATSPCore.Cells.Cmd.rename Sum.inl (ATSPCore.Cells.frontCmd V I b o J K)).seq
    (ATSPCore.Cells.Cmd.test ATSPCore.Cells.foundAt (ATSPCore.Cells.continueCmd o c j opt)
      (ATSPCore.Cells.clearScalar ATSPCore.Cells.answerAt))
ATSPCore.Cells.recover_run {V I : Type} [Fintype V] [Fintype I] {b e : ℕ} [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (o : ATSPCore.Emit.Order V) (J K : ℕ) (c : ATSPCore.Circuit.Arithmetic e) {j : ℕ}
  (hj : Fintype.card V - 1 ≤ 2 ^ j) (width : ↑(Fintype.card V) * 2 ^ b < 2 ^ e)
  {opt : ℕ → ATSPCore.Cells.Cmd (ATSPCore.Cells.RunCell V I b e)} {T : ℕ → ℕ} (hopt : ATSPCore.Cells.Optimizes opt T)
  (a : ATSPCore.Circuit.Instance V I b) (s : ATSPCore.Cells.Store (ATSPCore.Cells.RunCell V I b e))
  (h : ATSPCore.Cells.Loaded V I b a fun z => s (Sum.inl z)) :
  have depth := List.map (fun z => s (Sum.inl z)) (ATSPCore.Cells.depthWord V I b J);
  have budget := List.map (fun z => s (Sum.inl z)) (ATSPCore.Cells.budgetWord V I b K);
  have t := ATSPCore.cap V (ATSPCore.Meter.number depth);
  have d := min (ATSPCore.Meter.number budget) (Fintype.card V);
  have g := ATSPCore.Circuit.obstructionGates (Fintype.card V) (Fintype.card I) b t;
  have r :=
    (ATSPCore.Circuit.searchBits o (ATSPCore.Circuit.oracleNet V I b t) (ATSPCore.Circuit.fields a)
        (ATSPCore.Meter.number budget)).value;
  ∃ s' u,
    ATSPCore.Cells.Runs (ATSPCore.Cells.recoverCmd o J K c j opt) s s' u ∧
      (∀ (l : ATSPCore.Circuit.Lane e),
          s' (ATSPCore.Cells.answerAt l) =
            ATSPCore.Circuit.packed e (ATSPCore.Circuit.optimizeAfter a (ATSPCore.Meter.number depth) r) l) ∧
        (if
              ∃ S,
                ATSPCore.Fits (a.N.Admits a.w (ATSPCore.Meter.number depth)) Finset.univ (ATSPCore.Meter.number budget)
                  S then
            ATSPCore.Answer a.w (ATSPCore.Circuit.optimizeAfter a (ATSPCore.Meter.number depth) r)
          else ATSPCore.Circuit.optimizeAfter a (ATSPCore.Meter.number depth) r = none) ∧
          u ≤
            ATSPCore.Cells.frontFee (Fintype.card V) (Fintype.card I) b J K +
                  (7 * Fintype.card V + 7) * ATSPCore.Circuit.time (Fintype.card V) g t d +
                ATSPCore.Cells.contFee (Fintype.card V) e j +
              T t
ATSPCore.Cells.cell_recover {V I : Type} [Fintype V] [Fintype I] {b : ℕ} [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (o : ATSPCore.Emit.Order V) (J K : ℕ)
  (opt : ℕ → ATSPCore.Cells.Cmd (ATSPCore.Cells.RunCell V I b (ATSPCore.Cells.recoverWidth (Fintype.card V) b)))
  (T : ℕ → ℕ) {C : ℕ} (hC : ∀ (t : ℕ), (opt t).size ≤ C) (hopt : ATSPCore.Cells.Optimizes opt T) :
  let e := ATSPCore.Cells.recoverWidth (Fintype.card V) b;
  have j := ATSPCore.Cells.recoverDepth (Fintype.card V);
  (ATSPCore.Cells.recoverCmd o J K (ATSPCore.Circuit.arithmetic e) j opt).size ≤
      ATSPCore.Cells.recoverCode (Fintype.card V) (Fintype.card I) b J K e j C ∧
    (ATSPCore.Cells.recoverWork (ATSPCore.Cells.recoverCmd o J K (ATSPCore.Circuit.arithmetic e) j opt)).card ≤
        ATSPCore.Cells.frontCells (Fintype.card V) (Fintype.card I) b +
              ATSPCore.Cells.fallCells (Fintype.card V) e (Fintype.card V) j +
            ATSPCore.Cells.selCells (Fintype.card V) e +
          ∑ t ∈ Finset.range (Fintype.card V), (opt t).cells.card ∧
      ∀ (a : ATSPCore.Circuit.Instance V I b) (s : ATSPCore.Cells.Store (ATSPCore.Cells.RunCell V I b e)),
        (ATSPCore.Cells.Loaded V I b a fun z => s (Sum.inl z)) →
          have depth := List.map (fun z => s (Sum.inl z)) (ATSPCore.Cells.depthWord V I b J);
          have budget := List.map (fun z => s (Sum.inl z)) (ATSPCore.Cells.budgetWord V I b K);
          have t := ATSPCore.cap V (ATSPCore.Meter.number depth);
          have d := min (ATSPCore.Meter.number budget) (Fintype.card V);
          have g := ATSPCore.Circuit.obstructionGates (Fintype.card V) (Fintype.card I) b t;
          have r :=
            (ATSPCore.Circuit.searchBits o (ATSPCore.Circuit.oracleNet V I b t) (ATSPCore.Circuit.fields a)
                (ATSPCore.Meter.number budget)).value;
          ∃ s' u,
            ATSPCore.Cells.Runs (ATSPCore.Cells.recoverCmd o J K (ATSPCore.Circuit.arithmetic e) j opt) s s' u ∧
              (∀ (l : ATSPCore.Circuit.Lane e),
                  s' (ATSPCore.Cells.answerAt l) =
                    ATSPCore.Circuit.packed e (ATSPCore.Circuit.optimizeAfter a (ATSPCore.Meter.number depth) r) l) ∧
                (if
                      ∃ S,
                        ATSPCore.Fits (a.N.Admits a.w (ATSPCore.Meter.number depth)) Finset.univ
                          (ATSPCore.Meter.number budget) S then
                    ATSPCore.Answer a.w (ATSPCore.Circuit.optimizeAfter a (ATSPCore.Meter.number depth) r)
                  else ATSPCore.Circuit.optimizeAfter a (ATSPCore.Meter.number depth) r = none) ∧
                  u ≤
                    ATSPCore.Cells.frontFee (Fintype.card V) (Fintype.card I) b J K +
                          (7 * Fintype.card V + 7) * ATSPCore.Circuit.time (Fintype.card V) g t d +
                        ATSPCore.Cells.contFee (Fintype.card V) e j +
                      T t
def ATSPCore.Circuit.arithmetic : (b : ℕ) → ATSPCore.Circuit.Arithmetic b :=
fun b =>
  { plus := ATSPCore.Circuit.plusNet b, least := ATSPCore.Circuit.leastNet b, addSize := ⋯, minSize := ⋯, sums := ⋯,
    minima := ⋯ }
ATSPCore.Circuit.packed_inj {b : ℕ} {x y : Option ℤ} (a : ATSPCore.Circuit.Safe b x) (d : ATSPCore.Circuit.Safe b y)
  (h : ATSPCore.Circuit.packed b x = ATSPCore.Circuit.packed b y) : x = y
ATSPCore.Circuit.select_bound {V : Type} {b t s : ℕ} (c : ATSPCore.Circuit.Arithmetic b) (n : ℕ) (S : Finset V) (k : ℕ)
  (f : Finset V → ATSPCore.Circuit.Run (ATSPCore.Circuit.Scalar b)) (g : Finset V → Option ℤ)
  (h : ∀ A ⊆ S, A.card = k → ATSPCore.Circuit.Models (f A) (g A) t s) :
  ATSPCore.Circuit.Models (ATSPCore.Circuit.select c n S.toList k f) (ATSPCore.Word.best (Finset.powersetCard k S) g)
    (ATSPCore.Stream.nodes S.card k * ATSPCore.Circuit.splitFee n b + S.card.choose k * t)
    ((S.card + 1) * ATSPCore.Circuit.splitFee n b + s)
ATSPCore.Circuit.evaluation {V Q : Type} {b n : ℕ} {w : ATSPCore.Word.Step V Q} {M : ℤ} [Fintype Q] [Nonempty Q]
  (c : ATSPCore.Circuit.Arithmetic b) (h : ATSPCore.StepBound w M) (pos : 0 ≤ M) (width : ↑n * M < 2 ^ b) (S : Finset V)
  (size : S.card ≤ n) (k : ℕ) (levels : S.card ≤ 2 ^ k) (x y : Q) :
  have R := Fintype.card Q;
  ATSPCore.Circuit.Models (ATSPCore.Circuit.evaluate c n (ATSPCore.Circuit.encodeStep b w) k S x y)
    (ATSPCore.Word.solve w k S x y) (ATSPCore.Circuit.wordTime n R b k S.card) (ATSPCore.Circuit.wordSpace n R b k)
ATSPCore.Circuit.path_bill {V I : Type} [Fintype V] {b k : ℕ} {N : ATSPCore.Network V I}
  (h : ATSPCore.Bounded N (2 ^ b)) (P : ATSPCore.Parts V) (B : Finset (V × V))
  (c : ATSPCore.Circuit.Arithmetic (ATSPCore.Circuit.pathWidth (Fintype.card V) b)) (size : P.letters.card ≤ 2 ^ k) :
  have n := Fintype.card V;
  ATSPCore.Circuit.Models (ATSPCore.Circuit.pricePaths P B N c k) (ATSPCore.Stream.pathCost N P B k)
    (ATSPCore.visits P k * ATSPCore.Circuit.pathFactor n b) ((k + 1) * ATSPCore.Circuit.pathFrame n b)
ATSPCore.Circuit.path_decision {V I : Type} [Fintype V] {b k : ℕ} {N : ATSPCore.Network V I}
  (h : ATSPCore.Bounded N (2 ^ b)) (P : ATSPCore.Parts V) {B : Finset (V × V)} (proper : ATSPCore.Proper P B)
  (c : ATSPCore.Circuit.Arithmetic (ATSPCore.Circuit.pathWidth (Fintype.card V) b)) (size : P.letters.card ≤ 2 ^ k)
  (d : ℤ) :
  (∃ z,
      ATSPCore.Circuit.Safe (ATSPCore.Circuit.pathWidth (Fintype.card V) b) z ∧
        (ATSPCore.Circuit.pricePaths P B N c k).value =
            ATSPCore.Circuit.packed (ATSPCore.Circuit.pathWidth (Fintype.card V) b) z ∧
          ATSPCore.Word.Le z d) ↔
    ATSPCore.Routed N P B d
ATSPCore.Circuit.compose_search {V I : Type} [Fintype V] {b L m : ℕ} [Fintype I] {a : ATSPCore.Circuit.Instance V I b}
  {r : ATSPCore.Circuit.Run (Option (ATSPCore.Circuit.Mask V))} {t p u q : ℕ}
  (h : ATSPCore.Circuit.SearchAnswer a L m r.value) (rt : r.ticks ≤ t) (rp : r.peak ≤ p)
  (f : ATSPCore.Circuit.Mask V → ATSPCore.Circuit.Run (Option ℤ))
  (ok :
    ∀ (S : Finset V),
      ATSPCore.Fits (a.N.Admits a.w L) Finset.univ m S →
        (f (ATSPCore.Circuit.vector S)).value = ATSPCore.dispatch a.N a.w S L (a.N.low a.w) a.w ∧
          (f (ATSPCore.Circuit.vector S)).ticks ≤ u ∧ (f (ATSPCore.Circuit.vector S)).peak ≤ q) :
  have z := ATSPCore.Circuit.resume r f;
  (if ∃ S, ATSPCore.Fits (a.N.Admits a.w L) Finset.univ m S then ATSPCore.Answer a.w z.value else z.value = none) ∧
    z.ticks ≤ t + 1 + u ∧ z.peak ≤ max p (Fintype.card V + 1 + max 1 q) ∧ (r.value = none → z.ticks = r.ticks + 1)
ATSPCore.Circuit.tableProgram {V : Type} [Fintype V] (I : Type) (P : ATSPCore.Parts V) (b B : ℕ) [ATSPCore.Emit.Enum V]
  [ATSPCore.Emit.Enum (ATSPCore.Circuit.Cell P B)] :
  ATSPCore.Circuit.Makes (ATSPCore.Circuit.roadBank V I b)
    (Fintype.card (ATSPCore.Circuit.Cell P B) * ATSPCore.Circuit.writeStep (Fintype.card V))
    (ATSPCore.Circuit.Bank.of fun i d => ATSPCore.Circuit.fill P B d i = true)
ATSPCore.Circuit.build_table {V : Type} [Fintype V] (I : Type) (P : ATSPCore.Parts V) (b B : ℕ) :
  ∃ c, ATSPCore.Circuit.Builds I c
ATSPCore.Circuit.path_resources {V : Type} [Fintype V] {b k : ℕ} (I : Type) {P : ATSPCore.Parts V}
  {c : ATSPCore.Circuit.Builder P b (ATSPCore.Circuit.pathWidth (Fintype.card V) b)} (h : ATSPCore.Circuit.Builds I c)
  (u : ATSPCore.Circuit.Arithmetic (ATSPCore.Circuit.pathWidth (Fintype.card V) b)) (d : ATSPCore.Circuit.Roads V I b)
  (size : P.letters.card ≤ 2 ^ k) :
  ATSPCore.Circuit.Models (ATSPCore.Circuit.pathRun P c u k (ATSPCore.Circuit.roadInput d))
    (ATSPCore.Stream.pathCost d.N P d.pins k)
    (ATSPCore.Circuit.setupTicks (Fintype.card V) (ATSPCore.Circuit.pathWidth (Fintype.card V) b) +
      ATSPCore.visits P k * ATSPCore.Circuit.pathFactor (Fintype.card V) b)
    (ATSPCore.Circuit.setupTicks (Fintype.card V) (ATSPCore.Circuit.pathWidth (Fintype.card V) b) +
      (k + 1) * ATSPCore.Circuit.pathFrame (Fintype.card V) b)
ATSPCore.Circuit.combined {b B t p u q : ℕ} {r : ATSPCore.Circuit.Run (ATSPCore.Circuit.Scalar b)}
  {s : ATSPCore.Circuit.Run (ATSPCore.Circuit.Scalar B)} {x y : Option ℤ}
  (c : ATSPCore.Circuit.Arithmetic (ATSPCore.Circuit.joinedWidth b B)) (a : ATSPCore.Circuit.Models r x t p)
  (d : ATSPCore.Circuit.Models s y u q) :
  have w := ATSPCore.Circuit.joinedWidth b B;
  ATSPCore.Circuit.Models (ATSPCore.Circuit.together c r s) (ATSPCore.Word.combine x y)
    (t + u + ATSPCore.Circuit.unitCost w) (max p q + 2 * (w + 2) + ATSPCore.Circuit.unitCost w)
def ATSPCore.Circuit.pairTime : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun n a b calls =>
  ATSPCore.Chip.matchFee n a b +
      (ATSPCore.Circuit.setupTicks n (ATSPCore.Circuit.pathWidth n b) + calls * ATSPCore.Circuit.pathFactor n b) +
    ATSPCore.Circuit.unitCost (ATSPCore.Circuit.combinedWidth n b)
def ATSPCore.Circuit.pairSpace : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun n a b k =>
  max (ATSPCore.Chip.matchFee n a b)
        (ATSPCore.Circuit.setupTicks n (ATSPCore.Circuit.pathWidth n b) + (k + 1) * ATSPCore.Circuit.pathFrame n b) +
      2 * (ATSPCore.Circuit.combinedWidth n b + 2) +
    ATSPCore.Circuit.unitCost (ATSPCore.Circuit.combinedWidth n b)
ATSPCore.Circuit.price_pair {V : Type} [Fintype V] (I : Type) [Fintype I] (P : ATSPCore.Parts V) (b : ℕ) :
  ∃ c,
    ∀ (k : ℕ),
      P.letters.card ≤ 2 ^ k →
        ∀ (N : ATSPCore.Network V I) (h : ATSPCore.Bounded N (2 ^ b)) (sq : P.R.card = P.U.card) (A : Finset I)
          (H : Finset V) (r : V → Option I) (t : V → V) (D : Finset (V × V)),
          ATSPCore.Circuit.Models
            (ATSPCore.Circuit.pairRun c k
              (ATSPCore.Chip.pins { N := N, P := P, A := A, locked := H, opt := r, tgt := t, square := sq, rate := h })
              (ATSPCore.Circuit.roadInput { N := N, pins := D, rate := h }))
            (ATSPCore.Word.combine (ATSPCore.Hungarian.solve P.R P.U (ATSPCore.edgeCost N P A H r t))
              (ATSPCore.Stream.pathCost N P D k))
            (ATSPCore.Circuit.pairTime (Fintype.card V) (Fintype.card I) b (ATSPCore.visits P k))
            (ATSPCore.Circuit.pairSpace (Fintype.card V) (Fintype.card I) b k)
structure ATSPCore.Chip.Branch (V I : Type) (b : ℕ) : Type
number of parameters: 3
fields:
  ATSPCore.Chip.Branch.N : ATSPCore.Network V I
  ATSPCore.Chip.Branch.P : ATSPCore.Parts V
  ATSPCore.Chip.Branch.A : Finset I
  ATSPCore.Chip.Branch.locked : Finset V
  ATSPCore.Chip.Branch.opt : V → Option I
  ATSPCore.Chip.Branch.tgt : V → V
  ATSPCore.Chip.Branch.square : self.P.R.card = self.P.U.card
  ATSPCore.Chip.Branch.rate : ATSPCore.Bounded self.N (2 ^ b)
constructor:
  ATSPCore.Chip.Branch.mk {V I : Type} {b : ℕ} (N : ATSPCore.Network V I) (P : ATSPCore.Parts V) (A : Finset I)
    (locked : Finset V) (opt : V → Option I) (tgt : V → V) (square : P.R.card = P.U.card)
    (rate : ATSPCore.Bounded N (2 ^ b)) : ATSPCore.Chip.Branch V I b
ATSPCore.Chip.reduce_correct {V : Type} [Fintype V] [DecidableEq V] [ATSPCore.Emit.Enum V]
  {w : ATSPCore.Hungarian.Table V} {R U : Finset V} {b : ℕ} (price : ATSPCore.Hungarian.Priced R U w (2 ^ b))
  (sq : R.card = U.card) : ATSPCore.Chip.reduce w R (ATSPCore.Chip.finalState w R U b) = ATSPCore.Hungarian.solve R U w
ATSPCore.Chip.port_count {V : Type} {b : ℕ} {I : Type} [Fintype V] [Fintype I] :
  Fintype.card (ATSPCore.Chip.Port V I b) = ATSPCore.Chip.portCount (Fintype.card V) (Fintype.card I) b
def ATSPCore.Chip.width : ℕ → ℕ → ℕ :=
fun n b => b + n * (2 * (n + 1)) + 4
def ATSPCore.Chip.matchFee : ℕ → ℕ → ℕ → ℕ :=
fun n a b => ATSPCore.Chip.matchGates n a b + (ATSPCore.Chip.width n (b + 1) + 2)
def ATSPCore.Chip.matchNet : (V I : Type) →
  [inst : Fintype V] →
    [inst_1 : Fintype I] →
      [ATSPCore.Emit.Enum V] →
        [ATSPCore.Emit.Enum I] → [DecidableEq V] → [DecidableEq I] → (b : ℕ) → ATSPCore.Chip.Matcher V I b :=
fun V I [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I] [DecidableEq V] [DecidableEq I] b =>
  (ATSPCore.Chip.matchProgram V I b).net
ATSPCore.Chip.match_size {V : Type} {b : ℕ} {I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V]
  [ATSPCore.Emit.Enum I] [DecidableEq V] [DecidableEq I] :
  (ATSPCore.Chip.matchNet V I b).ops.length ≤ ATSPCore.Chip.matchGates (Fintype.card V) (Fintype.card I) b
ATSPCore.Chip.match_program {V : Type} {b : ℕ} {I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V]
  [ATSPCore.Emit.Enum I] [DecidableEq V] [DecidableEq I] (j : ATSPCore.Chip.Branch V I b) :
  have t := ATSPCore.Chip.matchFee (Fintype.card V) (Fintype.card I) b;
  ATSPCore.Circuit.Models (ATSPCore.Circuit.fire (ATSPCore.Chip.matchNet V I b) (ATSPCore.Chip.pins j))
    (ATSPCore.Chip.optimum j) t t
ATSPCore.Circuit.reachBits {X V : Type} {G : ATSPCore.Circuit.Bank X} {t : ℕ} {U : X → Finset V} {p : X → V → Prop}
  {e : X → V → V → Prop} [Fintype V] [ATSPCore.Emit.Enum V] [DecidableEq V]
  (u : (i : V) → ATSPCore.Circuit.Has G 1 fun x => i ∈ U x) (s : (i : V) → ATSPCore.Circuit.Has G t fun x => p x i)
  (a : (i j : V) → ATSPCore.Circuit.Has G 1 fun x => e x i j) :
  ATSPCore.Circuit.Makes G (ATSPCore.Circuit.floodFee (Fintype.card V) t)
    (ATSPCore.Circuit.mask fun x => ATSPCore.reach (U x) (p x) (e x))
structure ATSPCore.Guard.Guess (V I : Type) [Fintype V] [Fintype I] (L : ℕ) : Type
number of parameters: 5
fields:
  ATSPCore.Guard.Guess.P : ATSPCore.Parts V
  ATSPCore.Guard.Guess.A : Finset I
  ATSPCore.Guard.Guess.W : Finset (I × I)
  ATSPCore.Guard.Guess.B : Finset (V × V)
  ATSPCore.Guard.Guess.f : ATSPCore.Fixed V I
  ATSPCore.Guard.Guess.links : self.W ∈ ATSPCore.smallSets (I × I) (self.A.card - 1)
  ATSPCore.Guard.Guess.pins : self.B ∈ ATSPCore.smallSets (V × V) self.W.card
  ATSPCore.Guard.Guess.rows : self.f ∈ ATSPCore.settings V I (ATSPCore.fixBudget self.A self.W L)
constructor:
  ATSPCore.Guard.Guess.mk {V I : Type} [Fintype V] [Fintype I] {L : ℕ} (P : ATSPCore.Parts V) (A : Finset I)
    (W : Finset (I × I)) (B : Finset (V × V)) (f : ATSPCore.Fixed V I)
    (links : W ∈ ATSPCore.smallSets (I × I) (A.card - 1)) (pins : B ∈ ATSPCore.smallSets (V × V) W.card)
    (rows : f ∈ ATSPCore.settings V I (ATSPCore.fixBudget A W L)) : ATSPCore.Guard.Guess V I L
def ATSPCore.Guard.guardNet : (V I : Type) →
  [inst : Fintype V] →
    [inst_1 : Fintype I] →
      [ATSPCore.Emit.Enum V] →
        [ATSPCore.Emit.Enum I] →
          [DecidableEq V] → [DecidableEq I] → ℕ → ATSPCore.Circuit.Net (ATSPCore.Guard.Port V I) Bool :=
fun V I [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I] [DecidableEq V] [DecidableEq I] L =>
  (ATSPCore.Guard.guardProgram V I L).net
ATSPCore.Guard.guard_program {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {L : ℕ} (d : ATSPCore.Guard.Guess V I L) :
  have r := ATSPCore.Circuit.fire (ATSPCore.Guard.guardNet V I L) (ATSPCore.Guard.input d);
  (r.value false = true ↔ ATSPCore.Stream.treeTest d.P d.A d.W d.B) ∧
    (r.value true = true ↔ ATSPCore.Stream.linkTest d.P d.A d.W d.B L d.f) ∧
      r.ticks ≤ ATSPCore.Guard.guardFee (Fintype.card V) (Fintype.card I) ∧
        r.peak ≤ ATSPCore.Guard.guardFee (Fintype.card V) (Fintype.card I)
def ATSPCore.Meter.FitsRun : {b : ℕ} → ATSPCore.Circuit.Run (ATSPCore.Circuit.Scalar b) → Option ℤ → ℕ → ℕ → Prop :=
fun {b} r z w p => ATSPCore.Circuit.Models r z (w * p) p
structure ATSPCore.Meter.Kit (V I : Type) [Fintype V] [Fintype I] (b L : ℕ) : Type
number of parameters: 6
fields:
  ATSPCore.Meter.Kit.test : ATSPCore.Circuit.Net (ATSPCore.Guard.Port V I) Bool
  ATSPCore.Meter.Kit.matchNet : ATSPCore.Chip.Matcher V I b
  ATSPCore.Meter.Kit.small : ATSPCore.Circuit.Arithmetic (ATSPCore.Meter.money (Fintype.card V) b)
  ATSPCore.Meter.Kit.path : ATSPCore.Circuit.Arithmetic (ATSPCore.Circuit.pathWidth (Fintype.card V) b)
  ATSPCore.Meter.Kit.big : ATSPCore.Circuit.Arithmetic (ATSPCore.Meter.outWidth (Fintype.card V) b)
  ATSPCore.Meter.Kit.generated : self.small = ATSPCore.Circuit.arithmetic (ATSPCore.Meter.money (Fintype.card V) b) ∧
      self.path = ATSPCore.Circuit.arithmetic (ATSPCore.Circuit.pathWidth (Fintype.card V) b) ∧
        self.big = ATSPCore.Circuit.arithmetic (ATSPCore.Meter.outWidth (Fintype.card V) b) ∧
          ∃ x x_1 x_2 x_3, self.test = ATSPCore.Guard.guardNet V I L ∧ self.matchNet = ATSPCore.Chip.matchNet V I b
  ATSPCore.Meter.Kit.guards : ∀ (d : ATSPCore.Guard.Guess V I L),
      let r := ATSPCore.Circuit.fire self.test (ATSPCore.Guard.input d);
      (r.value false = true ↔ ATSPCore.Stream.treeTest d.P d.A d.W d.B) ∧
        (r.value true = true ↔ ATSPCore.Stream.linkTest d.P d.A d.W d.B L d.f) ∧
          r.ticks ≤ ATSPCore.Guard.guardFee (Fintype.card V) (Fintype.card I) ∧
            r.peak ≤ ATSPCore.Guard.guardFee (Fintype.card V) (Fintype.card I)
  ATSPCore.Meter.Kit.matching : ∀ (d : ATSPCore.Chip.Branch V I b),
      let t := ATSPCore.Chip.matchFee (Fintype.card V) (Fintype.card I) b;
      ATSPCore.Circuit.Models (ATSPCore.Circuit.fire self.matchNet (ATSPCore.Chip.pins d)) (ATSPCore.Chip.optimum d) t t
  ATSPCore.Meter.Kit.bounded : self.matchNet.ops.length ≤ ATSPCore.Chip.matchGates (Fintype.card V) (Fintype.card I) b
constructor:
  ATSPCore.Meter.Kit.mk {V I : Type} [Fintype V] [Fintype I] {b L : ℕ}
    (test : ATSPCore.Circuit.Net (ATSPCore.Guard.Port V I) Bool) (matchNet : ATSPCore.Chip.Matcher V I b)
    (small : ATSPCore.Circuit.Arithmetic (ATSPCore.Meter.money (Fintype.card V) b))
    (path : ATSPCore.Circuit.Arithmetic (ATSPCore.Circuit.pathWidth (Fintype.card V) b))
    (big : ATSPCore.Circuit.Arithmetic (ATSPCore.Meter.outWidth (Fintype.card V) b))
    (generated :
      small = ATSPCore.Circuit.arithmetic (ATSPCore.Meter.money (Fintype.card V) b) ∧
        path = ATSPCore.Circuit.arithmetic (ATSPCore.Circuit.pathWidth (Fintype.card V) b) ∧
          big = ATSPCore.Circuit.arithmetic (ATSPCore.Meter.outWidth (Fintype.card V) b) ∧
            ∃ x x_1 x_2 x_3, test = ATSPCore.Guard.guardNet V I L ∧ matchNet = ATSPCore.Chip.matchNet V I b)
    (guards :
      ∀ (d : ATSPCore.Guard.Guess V I L),
        let r := ATSPCore.Circuit.fire test (ATSPCore.Guard.input d);
        (r.value false = true ↔ ATSPCore.Stream.treeTest d.P d.A d.W d.B) ∧
          (r.value true = true ↔ ATSPCore.Stream.linkTest d.P d.A d.W d.B L d.f) ∧
            r.ticks ≤ ATSPCore.Guard.guardFee (Fintype.card V) (Fintype.card I) ∧
              r.peak ≤ ATSPCore.Guard.guardFee (Fintype.card V) (Fintype.card I))
    (matching :
      ∀ (d : ATSPCore.Chip.Branch V I b),
        let t := ATSPCore.Chip.matchFee (Fintype.card V) (Fintype.card I) b;
        ATSPCore.Circuit.Models (ATSPCore.Circuit.fire matchNet (ATSPCore.Chip.pins d)) (ATSPCore.Chip.optimum d) t t)
    (bounded : matchNet.ops.length ≤ ATSPCore.Chip.matchGates (Fintype.card V) (Fintype.card I) b) :
    ATSPCore.Meter.Kit V I b L
ATSPCore.Meter.toolkit (V I : Type) [Fintype V] [Fintype I] (b L : ℕ) : Nonempty (ATSPCore.Meter.Kit V I b L)
def ATSPCore.Meter.kit : (V I : Type) →
  [inst : Fintype V] →
    [inst_1 : Fintype I] →
      [ATSPCore.Emit.Enum V] →
        [ATSPCore.Emit.Enum I] → [DecidableEq V] → [DecidableEq I] → (b L : ℕ) → ATSPCore.Meter.Kit V I b L :=
fun V I [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I] [DecidableEq V] [DecidableEq I] b L =>
  { test := ATSPCore.Guard.guardNet V I L, matchNet := ATSPCore.Chip.matchNet V I b,
    small := ATSPCore.Circuit.arithmetic (ATSPCore.Meter.money (Fintype.card V) b),
    path := ATSPCore.Circuit.arithmetic (ATSPCore.Circuit.pathWidth (Fintype.card V) b),
    big := ATSPCore.Circuit.arithmetic (ATSPCore.Meter.outWidth (Fintype.card V) b), generated := ⋯, guards := ⋯,
    matching := ⋯, bounded := ⋯ }
ATSPCore.Meter.sequence_bound {X Y : Type} {b p w : ℕ} [DecidableEq Y] (c : ATSPCore.Circuit.Arithmetic b) (d : ℕ)
  (S : Finset X) (z : Y) (put : X → Y → Y) (k : ℕ) (f : Y → ATSPCore.Circuit.Run (ATSPCore.Circuit.Scalar b))
  (g : Y → Option ℤ) (pos : 1 ≤ w) (h : ∀ y ∈ ATSPCore.sequenceSet S z put k, ATSPCore.Meter.FitsRun (f y) (g y) w p) :
  ATSPCore.Meter.FitsRun (ATSPCore.Meter.sequence c d S z put k f) (ATSPCore.Stream.choices S z put k g)
    ((S.card + 1) ^ k * w) (ATSPCore.Meter.seqCap S.card b d k p)
ATSPCore.Meter.shape_iff {V : Type} {L : ℕ} [Fintype V] {S : Finset V} {P : ATSPCore.Parts V} {d s : ℕ}
  (mem : P ∈ ATSPCore.cutsOf S d s) (hd : d ≤ (Finset.univ \ S).card) (hs : d + s ≤ (L + 1) * (Finset.univ \ S).card) :
  P.Shape S L ↔ 2 * d + s ≤ S.card
ATSPCore.Meter.assign_ok {V I : Type} {b L : ℕ} [Fintype V] [Fintype I] (c : ATSPCore.Meter.Kit V I b L)
  (j : ATSPCore.Meter.Job V I b) {P : ATSPCore.Parts V} {A : Finset I} {W : Finset (I × I)} {B : Finset (V × V)}
  (sq : P.R.card = P.U.card) (hw : W ∈ ATSPCore.smallSets (I × I) (A.card - 1))
  (hb : B ∈ ATSPCore.smallSets (V × V) W.card) :
  ATSPCore.Meter.FitsRun (ATSPCore.Meter.assign c j.packet P A W B) (ATSPCore.Stream.assign j.N P A W B L)
    (ATSPCore.Meter.rowsWeight (Fintype.card V) (Fintype.card I) L)
    (ATSPCore.Meter.assignCap (Fintype.card V) (Fintype.card I) b L)
ATSPCore.Meter.slots {V : Type} {es : List V} {Q : Finset V} (h : ∀ x ∈ es, x ∉ Q) :
  Function.Bijective (ATSPCore.Meter.stateOf es Q)
ATSPCore.Meter.state_count {V : Type} [Fintype V] (P : ATSPCore.Parts V) :
  Fintype.card (ATSPCore.Circuit.Place P) = P.exits.card * (P.letters.card + 1) + 1
ATSPCore.Meter.route_ok {V I : Type} {b k w : ℕ} [Fintype V] (P : ATSPCore.Parts V)
  (u : ATSPCore.Circuit.Arithmetic (ATSPCore.Circuit.pathWidth (Fintype.card V) b)) (d : ATSPCore.Circuit.Roads V I b)
  (size : P.letters.card ≤ 2 ^ k) (pos : 1 ≤ w) (count : ATSPCore.visits P k ≤ w) :
  ATSPCore.Meter.FitsRun (ATSPCore.Meter.route P u k (ATSPCore.Circuit.roadInput d))
    (ATSPCore.Stream.pathCost d.N P d.pins k) w (ATSPCore.Meter.routeCap (Fintype.card V) b k)
ATSPCore.Meter.price_ok {V I : Type} {b L k w : ℕ} [Fintype V] [Fintype I] (c : ATSPCore.Meter.Kit V I b L)
  (j : ATSPCore.Meter.Job V I b) {P : ATSPCore.Parts V} {S : Finset V} (sh : P.Shape S L)
  (size : P.letters.card ≤ 2 ^ k) (pos : 1 ≤ w) (count : ATSPCore.visits P k ≤ w) :
  ATSPCore.Meter.FitsRun (ATSPCore.Meter.price c j.packet P k) (ATSPCore.Stream.price j.N S P L k)
    (ATSPCore.extras (Fintype.card V) (Fintype.card I) L * w)
    (ATSPCore.Meter.priceCap (Fintype.card V) (Fintype.card I) b L k)
ATSPCore.Meter.optimize_ok {V I : Type} {b L w : ℕ} [Fintype V] [Fintype I] (c : ATSPCore.Meter.Kit V I b L)
  (j : ATSPCore.Meter.Job V I b) (S : Finset V) (h : ATSPCore.Meter.Leads S.card (Finset.univ \ S).card L w) :
  have k := ATSPCore.levels S L;
  ATSPCore.Meter.FitsRun (ATSPCore.Meter.optimize c j.packet S) (ATSPCore.Stream.optimize j.N S L)
    (w * ATSPCore.Meter.loadFactor (Fintype.card V) (Fintype.card I) L k)
    (ATSPCore.Meter.workCap (Fintype.card V) (Fintype.card I) b L k)
def ATSPCore.Meter.workCap : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
fun n a b L k =>
  ATSPCore.Meter.ledger n a L +
    ATSPCore.Meter.rangeCap (n + 1) (ATSPCore.Meter.outWidth n b)
      (ATSPCore.Meter.rangeCap ((L + 1) * n + 1) (ATSPCore.Meter.outWidth n b) (ATSPCore.Meter.layerCap n a b L k))
ATSPCore.Meter.resources {V I : Type} {b L : ℕ} [Fintype V] [Fintype I] (c : ATSPCore.Meter.Kit V I b L)
  (j : ATSPCore.Meter.Job V I b) (S : Finset V) (B : ℚ)
  (bound :
    ∀ (d s : ℕ),
      d ≤ (Finset.univ \ S).card →
        d + s ≤ (L + 1) * (Finset.univ \ S).card → ATSPCore.branch S.card (Finset.univ \ S).card d s ≤ B) :
  have r := ATSPCore.Meter.optimize c j.packet S;
  have z := ATSPCore.Stream.optimize j.N S L;
  have g := ATSPCore.Meter.limit V I S b L;
  r.value = ATSPCore.Circuit.packed (ATSPCore.Meter.outWidth (Fintype.card V) b) z ∧
    ATSPCore.Circuit.Safe (ATSPCore.Meter.outWidth (Fintype.card V) b) z ∧
      ↑r.ticks ≤ B * ↑(ATSPCore.Meter.loadFactor (Fintype.card V) (Fintype.card I) L (ATSPCore.levels S L)) * ↑g ∧
        r.peak ≤ g
ATSPCore.Meter.image_unique {I X : Type} {k : ℕ} {c d : ATSPCore.Circuit.Net I X} (h : c.ops.length ≤ k)
  (g : d.ops.length ≤ k) (e : ATSPCore.Meter.image k c = ATSPCore.Meter.image k d) : c = d
ATSPCore.Meter.program_size {V I : Type} {b L : ℕ} [Fintype V] [Fintype I] :
  ATSPCore.Meter.EncodableIn (ATSPCore.Meter.Kit V I b L)
    (ATSPCore.Meter.programSize (Fintype.card V) (Fintype.card I) b)
ATSPCore.Meter.polynomial :
  ∃ e, ∀ (n a b L m N : ℕ), n ≤ N → a ≤ N → b ≤ N → L ≤ n → m ≤ n → ATSPCore.Meter.budget n a b L m ≤ (N + 2) ^ e
def ATSPCore.Meter.PricedRun : {V I : Type} →
  {b L : ℕ} →
    [inst : Fintype V] →
      [inst_1 : Fintype I] →
        ATSPCore.Meter.Job V I b → Finset V → ATSPCore.Meter.Kit V I b L → (V → V → ℤ) → ℚ → ℕ → Prop :=
fun {V I} {b L} [Fintype V] [Fintype I] j S c wgt rate p =>
  have r := ATSPCore.Meter.optimize c j.packet S;
  (∃ z,
      ATSPCore.Minimum wgt z ∧
        ATSPCore.Circuit.Safe (ATSPCore.Meter.outWidth (Fintype.card V) b) z ∧
          r.value = ATSPCore.Circuit.packed (ATSPCore.Meter.outWidth (Fintype.card V) b) z) ∧
    ↑r.ticks ≤ rate * ↑p ∧ r.peak + ATSPCore.Meter.programSize (Fintype.card V) (Fintype.card I) b ≤ p
def ATSPCore.Meter.allowance : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun n a L k => (n + a + 1) ^ (17 * a * (L + 1)) * ATSPCore.Meter.logTerm k
ATSPCore.Meter.structured_time :
  ∃ e,
    ∀ (V I : Type) [inst : Fintype V] [inst_1 : Fintype I] [Nontrivial V] (b : ℕ),
      ∃ c,
        ∀ (N : ATSPCore.Network V I) (wgt : V → V → ℤ) (S : Finset V),
          ATSPCore.Factors N S wgt →
            2 * (Finset.univ \ S).card ≤ S.card →
              ∀ (rate : ATSPCore.Bounded (N.overlay wgt S (fun x x_1 => False) wgt) (2 ^ b)),
                have n := Fintype.card V;
                have a := Fintype.card I;
                have m := (Finset.univ \ S).card;
                ATSPCore.Meter.PricedRun { N := N.overlay wgt S (fun x x_1 => False) wgt, bound := rate } S c wgt
                  (↑(S.card.choose m) * 36 ^ m * ↑(ATSPCore.Meter.allowance n a 0 (Nat.clog 2 (2 * m))))
                  ((ATSPCore.Circuit.inputBits n a b + 2) ^ e)
ATSPCore.Meter.overlay_run {V I : Type} {b L : ℕ} [Fintype V] [Fintype I] [Nontrivial V] {S : Finset V}
  {N : ATSPCore.Network V I} {wgt D : V → V → ℤ} {E : V → V → Prop} {e : ℕ} (poly : ATSPCore.Meter.FitsBudget e)
  (c : ATSPCore.Meter.Kit V I b L) (rep : (N.overlay wgt S E D).represents wgt) (hd : ATSPCore.starts E S (L + 1) = ∅)
  (hp : 2 * ((L + 1) * (Finset.univ \ S).card) ≤ S.card) (hL : L ≤ Fintype.card V)
  (rate : ATSPCore.Bounded (N.overlay wgt S E D) (2 ^ b)) {t : ℚ} (ht : 0 < t) :
  have m := (Finset.univ \ S).card;
  have h := (L + 1) * m;
  have j := { N := N.overlay wgt S E D, bound := rate };
  ATSPCore.Meter.PricedRun j S c wgt
    (↑(S.card.choose h) * 4 ^ (m + h) * (1 + t) ^ h * (1 + 1 / (4 * t)) ^ m *
      ↑(ATSPCore.Meter.allowance (Fintype.card V) (Fintype.card I) L (ATSPCore.levels S L)))
    ((ATSPCore.Circuit.inputBits (Fintype.card V) (Fintype.card I) b + 2) ^ e)
ATSPCore.Meter.five_rates {V I : Type} {b : ℕ} [Fintype V] [Fintype I] [Nonempty V] (j : ATSPCore.Meter.Job V I b)
  (S : Finset V) (plainKit : ATSPCore.Meter.Kit V I b 0) (dagKit : ATSPCore.Meter.Kit V I b 1)
  (h : ATSPCore.Stream.Room (Fintype.card V) (Fintype.card I)) :
  have p := S.card;
  have m := (Finset.univ \ S).card;
  have f := ATSPCore.Meter.limit V I S b 0;
  have g := ATSPCore.Meter.limit V I S b 1;
  have x := (ATSPCore.Meter.optimize plainKit j.packet S).ticks;
  have y := (ATSPCore.Meter.optimize dagKit j.packet S).ticks;
  (9 * m ≤ p → ↑x ≤ (1960 / 1000) ^ Fintype.card V * ↑f) ∧
    (3 * m ≤ p → ↑x ≤ (3951 / 1000) ^ Fintype.card V * ↑f) ∧
      (747 * m ≤ 253 * p → ↑x ≤ (3998 / 1000) ^ Fintype.card V * ↑f) ∧
        (17 * m ≤ 3 * p → ↑y ≤ (3841 / 1000) ^ Fintype.card V * ↑g) ∧
          (47 * m ≤ 3 * p → ↑y ≤ (1968 / 1000) ^ Fintype.card V * ↑g)
ATSPCore.Meter.fallback_ok {V I : Type} {b L : ℕ} {wgt : V → V → ℤ} [Fintype V] [Fintype I]
  (c : ATSPCore.Meter.Kit V I b L) (h : ∀ (u v : V), |wgt u v| ≤ 2 ^ b) (x : V) :
  ATSPCore.Meter.FitsRun (ATSPCore.Meter.fallback c (ATSPCore.Meter.prices b wgt) x) (ATSPCore.Fallback.solve wgt x)
    (ATSPCore.Meter.fallWeight (Fintype.card V)) (ATSPCore.Meter.fallCap (Fintype.card V) b)
def ATSPCore.Meter.Pick.stepProgram : (V : Type) →
  [inst : Fintype V] →
    [ATSPCore.Emit.Enum V] →
      [DecidableEq V] →
        ATSPCore.Circuit.Makes (ATSPCore.Circuit.given ATSPCore.Meter.Pick.send) (4 * Fintype.card V + 3)
          (ATSPCore.Circuit.Bank.of fun o x => ATSPCore.Meter.Pick.result x o) :=
fun V [Fintype V] [ATSPCore.Emit.Enum V] [DecidableEq V] =>
  (((ATSPCore.Circuit.Makes.pair ((ATSPCore.Meter.Pick.want 0).neg.convert ⋯) ATSPCore.Meter.Pick.possible).pair
            ((ATSPCore.Circuit.make (fun i x => i ∈ x.used ∪ x.pivot) ATSPCore.Meter.Pick.grow).pair
              (ATSPCore.Circuit.make (fun i x => ↑i < x.demand - 1) ATSPCore.Meter.Pick.decrease))).out
        fun x x_1 =>
        match x_1 with
        | ⟨o, e⟩ =>
          match o, e with
          | Sum.inl false, e => ⟨Sum.inl (Sum.inl ()), e⟩
          | Sum.inl true, e => ⟨Sum.inl (Sum.inr ()), e⟩
          | Sum.inr (Sum.inl v), e => ⟨Sum.inr (Sum.inl v), e⟩
          | Sum.inr (Sum.inr j), e => ⟨Sum.inr (Sum.inr j), e⟩).mono
    ⋯
ATSPCore.Meter.Pick.one_step (V : Type) [Fintype V] :
  ∃ c,
    ∀ (x : ATSPCore.Meter.Pick.Node V),
      have r := ATSPCore.Circuit.fire c (ATSPCore.Meter.Pick.send x);
      (∀ (o : ATSPCore.Meter.Pick.Out V), r.value o = true ↔ ATSPCore.Meter.Pick.result x o) ∧
        r.ticks ≤ ATSPCore.Circuit.maskFee (Fintype.card V) ∧ r.peak ≤ ATSPCore.Circuit.maskFee (Fintype.card V)
ATSPCore.Meter.decode_ok (n : ℕ) (l : List Bool) :
  (ATSPCore.Meter.decode n l).value = min (ATSPCore.Meter.number l) n ∧
    (ATSPCore.Meter.decode n l).ticks ≤ ATSPCore.Meter.decodeFee n l.length ∧
      (ATSPCore.Meter.decode n l).peak ≤ 4 * n + 2
ATSPCore.Meter.encoded_search (V I : Type) [Fintype V] [Fintype I] (b : ℕ) :
  have n := Fintype.card V;
  have a := Fintype.card I;
  ∃ c,
    (∀ (i : Fin (Fintype.card V + 1)), (c i).ops.length ≤ ATSPCore.Circuit.obstructionGates n a b ↑i) ∧
      ∀ (o : ATSPCore.Emit.Order V) (d : ATSPCore.Circuit.Instance V I b) (depth budget : List Bool),
        have z := ATSPCore.Meter.encoded o c (ATSPCore.Circuit.fields d) depth budget;
        have t := ATSPCore.cap V (ATSPCore.Meter.number depth);
        have m := min (ATSPCore.Meter.number budget) n;
        have g := ATSPCore.Circuit.obstructionGates n a b t;
        ATSPCore.Circuit.SearchAnswer d (ATSPCore.Meter.number depth) (ATSPCore.Meter.number budget) z.value ∧
          z.ticks ≤ ATSPCore.Meter.decodeTime n depth.length budget.length + ATSPCore.Circuit.time n g t m ∧
            z.peak ≤ 6 * n + 6 + ATSPCore.Circuit.live n g m
ATSPCore.Meter.encoded_generated {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] (b : ℕ) :
  have n := Fintype.card V;
  have a := Fintype.card I;
  have c := ATSPCore.Meter.generatedBank V I b;
  (∀ (i : Fin (Fintype.card V + 1)), (c i).ops.length ≤ ATSPCore.Circuit.obstructionGates n a b ↑i) ∧
    ∀ (o : ATSPCore.Emit.Order V) (d : ATSPCore.Circuit.Instance V I b) (depth budget : List Bool),
      have z := ATSPCore.Meter.encoded o c (ATSPCore.Circuit.fields d) depth budget;
      have t := ATSPCore.cap V (ATSPCore.Meter.number depth);
      have m := min (ATSPCore.Meter.number budget) n;
      have g := ATSPCore.Circuit.obstructionGates n a b t;
      ATSPCore.Circuit.SearchAnswer d (ATSPCore.Meter.number depth) (ATSPCore.Meter.number budget) z.value ∧
        z.ticks ≤ ATSPCore.Meter.decodeTime n depth.length budget.length + ATSPCore.Circuit.time n g t m ∧
          z.peak ≤ 6 * n + 6 + ATSPCore.Circuit.live n g m
ATSPCore.Meter.dispatch_ok {V I : Type} {b L : ℕ} [Fintype V] [Fintype I]
  (c : ATSPCore.Meter.Kit V I b (ATSPCore.cap V L)) (S : Finset V) (wgt : V → V → ℤ)
  (h : ∀ (x y : V), |wgt x y| ≤ 2 ^ b) (N : ATSPCore.Network V I) (E : V → V → Prop) (D : V → V → ℤ)
  (rate : ATSPCore.Bounded (N.overlay wgt S E D) (2 ^ b)) :
  have m := (Finset.univ \ S).card;
  ATSPCore.Meter.FitsRun
    (ATSPCore.Meter.chooseRun c S (ATSPCore.Meter.prices b wgt) { N := N.overlay wgt S E D, bound := rate }.packet)
    (ATSPCore.dispatch N wgt S L E D)
    (ATSPCore.Meter.scale (Fintype.card V) S.card m (Fintype.card I) (ATSPCore.cap V L))
    (ATSPCore.Meter.dispatchCap (Fintype.card V) (Fintype.card I) b (ATSPCore.cap V L) m)
ATSPCore.Meter.overlay_ok {V I : Type} {b L : ℕ} [Fintype V] [Fintype I]
  (c : ATSPCore.Meter.Kit V I b (ATSPCore.cap V L)) {d : ATSPCore.Meter.Detector V I b} (hd : ATSPCore.Meter.Detects d)
  (a : ATSPCore.Circuit.Instance V I b) (s : ATSPCore.Circuit.Mask V) :
  have S := ATSPCore.Circuit.subsetOf s;
  have m := (Finset.univ \ S).card;
  have g := ATSPCore.Meter.dispatchCap (Fintype.card V) (Fintype.card I) b (ATSPCore.cap V L) m;
  have p :=
    ATSPCore.Meter.lowFee (Fintype.card V) (Fintype.card I) b + ATSPCore.Emit.prep (Fintype.card V) (Fintype.card I) b;
  ATSPCore.Circuit.Models (ATSPCore.Meter.withOverlay c d (ATSPCore.Circuit.fields a) s)
    (ATSPCore.dispatch a.N a.w S L (a.N.low a.w) a.w)
    (p + ATSPCore.Meter.scale (Fintype.card V) S.card m (Fintype.card I) (ATSPCore.cap V L) * g) (p + g)
ATSPCore.Meter.recover_ok {V I : Type} {b L m t p : ℕ} [Fintype V] [Fintype I]
  (c : ATSPCore.Meter.Kit V I b (ATSPCore.cap V L)) {d : ATSPCore.Meter.Detector V I b} (hd : ATSPCore.Meter.Detects d)
  (a : ATSPCore.Circuit.Instance V I b) {r : ATSPCore.Circuit.Run (Option (ATSPCore.Circuit.Mask V))}
  (h : ATSPCore.Circuit.SearchAnswer a L m r.value) (ht : r.ticks ≤ t) (hp : r.peak ≤ p) :
  have z := ATSPCore.Circuit.optimizeAfter a L r.value;
  have u := ATSPCore.Meter.resumeBill a L r.value;
  (if ∃ S, ATSPCore.Fits (a.N.Admits a.w L) Finset.univ m S then ATSPCore.Answer a.w z else z = none) ∧
    ATSPCore.Circuit.Models (ATSPCore.Meter.recoverRun c d (ATSPCore.Circuit.fields a) r) z (t + (1 + u.1))
      (max p (Fintype.card V + 1 + (1 + u.2)))
ATSPCore.Meter.family_size {V I : Type} {b : ℕ} [Fintype V] [Fintype I] :
  ATSPCore.Meter.EncodableIn (ATSPCore.Meter.Shelf V I b)
    (ATSPCore.Meter.familySize (Fintype.card V) (Fintype.card I) b)
ATSPCore.Meter.peak_poly :
  ∃ e,
    ∀ (V I : Type) [inst : Fintype V] [inst_1 : Fintype I] (b : ℕ) (a : ATSPCore.Circuit.Instance V I b) (L m : ℕ)
      (x : Option (ATSPCore.Circuit.Mask V)) (N : ℕ),
      Fintype.card V ≤ N →
        Fintype.card I ≤ N →
          b ≤ N →
            ATSPCore.Meter.recoveryPeak a L m x + ATSPCore.Meter.resident (Fintype.card V) (Fintype.card I) b ≤
              (N + 2) ^ e
def ATSPCore.Meter.Shelf.Generated : {V I : Type} →
  {b : ℕ} →
    [inst : Fintype V] →
      [inst_1 : Fintype I] → ATSPCore.Meter.Shelf V I b → ATSPCore.Emit.Order V → ATSPCore.Emit.Order I → Prop :=
fun {V I} {b} [Fintype V] [Fintype I] s ov oi =>
  have x := { order := ov };
  have x_1 := { order := oi };
  ↑s.1 = ATSPCore.Meter.detectNet V I b ∧
    ∀ (i : Fin (Fintype.card V + 1)),
      ↑(s.2 i).1 = ATSPCore.Circuit.oracleNet V I b ↑i ∧
        (s.2 i).2.test = ATSPCore.Guard.guardNet V I ↑i ∧ (s.2 i).2.matchNet = ATSPCore.Chip.matchNet V I b
ATSPCore.Meter.full_recovery :
  ∃ e,
    ∀ (V I : Type) [inst : Fintype V] [inst_1 : Fintype I] (b : ℕ),
      have n := Fintype.card V;
      have w := Fintype.card I;
      ∃ s,
        s.Generated (ATSPCore.Emit.Order.all V) (ATSPCore.Emit.Order.all I) ∧
          ∀ (o : ATSPCore.Emit.Order V) (a : ATSPCore.Circuit.Instance V I b) (depth budget : List Bool),
            have L := ATSPCore.Meter.number depth;
            have m := ATSPCore.Meter.number budget;
            have t := ATSPCore.cap V L;
            have d := min m n;
            have g := ATSPCore.Circuit.obstructionGates n w b t;
            have x := (ATSPCore.Meter.findCore o s (ATSPCore.Circuit.fields a) depth budget).value;
            have z := ATSPCore.Circuit.optimizeAfter a L x;
            have u := ATSPCore.Meter.resumeBill a L x;
            have r := ATSPCore.Meter.compute o s (ATSPCore.Circuit.fields a) depth budget;
            have p := n + 1 + max (6 * n + 6 + ATSPCore.Circuit.live n g d) (n + 1 + (1 + u.2));
            ATSPCore.Circuit.SearchAnswer a L m x ∧
              (if ∃ S, ATSPCore.Fits (a.N.Admits a.w L) Finset.univ m S then ATSPCore.Answer a.w z else z = none) ∧
                ATSPCore.Circuit.Models r z
                    (ATSPCore.Meter.decodeTime n depth.length budget.length + ATSPCore.Circuit.time n g t d + (1 + u.1))
                    p ∧
                  ∀ (N : ℕ), n ≤ N → w ≤ N → b ≤ N → r.peak + ATSPCore.Meter.resident n w b ≤ (N + 2) ^ e
def ATSPCore.Meter.detectNet : (V I : Type) →
  [inst : Fintype V] →
    [inst_1 : Fintype I] →
      [ATSPCore.Emit.Enum V] → [ATSPCore.Emit.Enum I] → [DecidableEq V] → (b : ℕ) → ATSPCore.Meter.Detector V I b :=
fun V I [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I] [DecidableEq V] b =>
  (ATSPCore.Meter.detectProgram V I b).net
ATSPCore.Meter.generated_detector {V I : Type} {b : ℕ} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V]
  [ATSPCore.Emit.Enum I] [DecidableEq V] :
  (ATSPCore.Meter.detectNet V I b).ops.length ≤ ATSPCore.Meter.lowFee (Fintype.card V) (Fintype.card I) b ∧
    ATSPCore.Meter.Detects (ATSPCore.Meter.detectNet V I b)
ATSPCore.Meter.optimize {V I : Type} {b L : ℕ} [Fintype V] [Fintype I] (c : ATSPCore.Meter.Kit V I b L)
  (dta : ATSPCore.Meter.Packet V I b) (S : Finset V) :
  ATSPCore.Circuit.Run (ATSPCore.Circuit.Scalar (ATSPCore.Meter.outWidth (Fintype.card V) b))
ATSPCore.Meter.chooseRun {V I : Type} {b L : ℕ} [Fintype V] [Fintype I] (c : ATSPCore.Meter.Kit V I b L) (S : Finset V)
  (data : ATSPCore.Meter.MatrixBits V b) (j : ATSPCore.Meter.Packet V I b) :
  ATSPCore.Circuit.Run (ATSPCore.Circuit.Scalar (ATSPCore.Meter.outWidth (Fintype.card V) b))
ATSPCore.Meter.compute {V I : Type} {b : ℕ} [Fintype V] [Fintype I] (o : ATSPCore.Emit.Order V)
  (s : ATSPCore.Meter.Shelf V I b) (x : ATSPCore.Circuit.Address V I b → Bool) (depth budget : List Bool) :
  ATSPCore.Circuit.Run (ATSPCore.Circuit.Scalar (ATSPCore.Meter.outWidth (Fintype.card V) b))
def ATSPCore.Emit.wiring : (V I : Type) →
  [inst : Fintype V] →
    [inst_1 : Fintype I] →
      [ATSPCore.Emit.Enum V] →
        [ATSPCore.Emit.Enum I] →
          [DecidableEq V] →
            [DecidableEq I] → (b : ℕ) → ATSPCore.Circuit.Net (ATSPCore.Emit.Inlet V I b) (ATSPCore.Emit.Outlet V I b) :=
fun V I [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I] [DecidableEq V] [DecidableEq I] b =>
  (ATSPCore.Emit.wiringProgram V I b).net
ATSPCore.Emit.wired {V I : Type} {b : ℕ} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (x : ATSPCore.Emit.Inlet V I b → Bool) (o : ATSPCore.Emit.Outlet V I b) :
  (ATSPCore.Emit.wiring V I b).run x o = true ↔ ATSPCore.Emit.Rewired x o
ATSPCore.Emit.wiring_length (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b : ℕ) :
  (ATSPCore.Emit.wiring V I b).ops.length + Fintype.card (ATSPCore.Emit.Outlet V I b) ≤
    ATSPCore.Emit.prep (Fintype.card V) (Fintype.card I) b
ATSPCore.Meter.prepared_data {V I : Type} {b : ℕ} (a : ATSPCore.Circuit.Instance V I b) (S : Finset V)
  (E : V → V → Prop) (D : V → V → ℤ) {y : ATSPCore.Emit.Outlet V I b → Bool}
  (hy : ∀ (o : ATSPCore.Emit.Outlet V I b), y o = true ↔ ATSPCore.Emit.Rewired (ATSPCore.Meter.source a S E D) o)
  (ok : ∀ (u v : V), ATSPCore.Circuit.fits (D u v) b) :
  ATSPCore.Emit.unpackData y = (ATSPCore.Meter.fitted a S E D ok).packet
ATSPCore.Meter.prepared_prices {V I : Type} {b : ℕ} (a : ATSPCore.Circuit.Instance V I b) (S : Finset V)
  (E : V → V → Prop) (D : V → V → ℤ) {y : ATSPCore.Emit.Outlet V I b → Bool}
  (hy : ∀ (o : ATSPCore.Emit.Outlet V I b), y o = true ↔ ATSPCore.Emit.Rewired (ATSPCore.Meter.source a S E D) o) :
  ATSPCore.Emit.unpackPrices y = ATSPCore.Meter.prices b a.w
ATSPCore.Meter.prepare_ok {V I : Type} {b : ℕ} [Fintype V] [Fintype I] (a : ATSPCore.Circuit.Instance V I b)
  (S : Finset V) (E : V → V → Prop) (D : V → V → ℤ) (ok : ∀ (x y : V), ATSPCore.Circuit.fits (D x y) b) :
  have r := ATSPCore.Meter.prepare (ATSPCore.Meter.source a S E D);
  ATSPCore.Emit.unpackData r.value = (ATSPCore.Meter.fitted a S E D ok).packet ∧
    ATSPCore.Emit.unpackPrices r.value = ATSPCore.Meter.prices b a.w ∧
      r.ticks ≤ ATSPCore.Emit.prep (Fintype.card V) (Fintype.card I) b ∧
        r.peak ≤ ATSPCore.Emit.prep (Fintype.card V) (Fintype.card I) b
ATSPCore.Meter.dispatch_bits {V I : Type} {b L : ℕ} [Fintype V] [Fintype I]
  (c : ATSPCore.Meter.Kit V I b (ATSPCore.cap V L)) (a : ATSPCore.Circuit.Instance V I b) (S : Finset V)
  (E : V → V → Prop) (D : V → V → ℤ) (ok : ∀ (x y : V), ATSPCore.Circuit.fits (D x y) b) :
  have m := (Finset.univ \ S).card;
  have g := ATSPCore.Meter.dispatchCap (Fintype.card V) (Fintype.card I) b (ATSPCore.cap V L) m;
  have p := ATSPCore.Emit.prep (Fintype.card V) (Fintype.card I) b;
  ATSPCore.Circuit.Models (ATSPCore.Meter.dispatchBits c S (ATSPCore.Meter.source a S E D))
    (ATSPCore.dispatch a.N a.w S L E D)
    (p + ATSPCore.Meter.scale (Fintype.card V) S.card m (Fintype.card I) (ATSPCore.cap V L) * g) (p + g)
ATSPCore.Meter.all_code {V I : Type} {b : ℕ} [Fintype V] [Fintype I] :
  ATSPCore.Meter.EncodableIn (ATSPCore.Meter.Shelf V I b × ATSPCore.Meter.Adapter V I b)
    (ATSPCore.Meter.resident (Fintype.card V) (Fintype.card I) b)
ATSPCore.Meter.continuation {V I : Type} {b : ℕ} [Fintype V] [Fintype I] (o : ATSPCore.Emit.Order V)
  (s : ATSPCore.Meter.Shelf V I b) (x : ATSPCore.Circuit.Address V I b → Bool) (depth budget : List Bool) :
  have r :=
    ATSPCore.Meter.recoverRun (ATSPCore.Meter.kitFor s (ATSPCore.Meter.number depth)) (↑s.1) x
      (ATSPCore.Meter.findCore o s x depth budget);
  have p := ATSPCore.Meter.compute o s x depth budget;
  p.value = r.value ∧ p.ticks = r.ticks ∧ p.peak ≤ Fintype.card V + 1 + r.peak
ATSPCore.Tape.Signed.represent {b : ℕ} (z : ℤ) (h : ATSPCore.Circuit.fits z b) : ∃ d, d.value = z ∧ d.low.length = b
ATSPCore.Tape.Signed.correct (z : ATSPCore.Tape.Signed) (i : ℕ) : z.read i = true ↔ ATSPCore.Circuit.digit z.value i
ATSPCore.Tape.read_ok (d : ATSPCore.Tape.Field) (tail : List Bool) :
  ATSPCore.Tape.read (ATSPCore.Tape.write d ++ tail) =
    { value := (d, tail), ticks := (ATSPCore.Tape.write d).length, peak := (ATSPCore.Tape.write d).length }
ATSPCore.Tape.parse_all {J : Type} [DecidableEq J] [Fintype J] (d : J → ATSPCore.Tape.Field)
  (o : ATSPCore.Emit.Order J) :
  have l := ATSPCore.Tape.serialize d o.items;
  ATSPCore.Tape.parse o.items l = { value := (d, []), ticks := l.length, peak := l.length }
ATSPCore.Tape.scan_ok {J : Type} {b : ℕ} [Fintype J] (d : J → ATSPCore.Tape.Field) (l : List J) (q : J) (mem : q ∈ l)
  (sz : (ATSPCore.Tape.serialize d l).length ≤ b) (i : Option ℕ) (hi : i.getD 0 ≤ b) :
  have r := ATSPCore.Tape.scan b q i l (ATSPCore.Tape.serialize d l);
  r.value = ATSPCore.Tape.required (d q) i ∧
    r.ticks ≤ ATSPCore.Tape.scanCap (Fintype.card J) b l.length ∧
      r.peak ≤ ATSPCore.Tape.scanCap (Fintype.card J) b l.length
ATSPCore.Tape.input_size {V I : Type} {b : ℕ} [Fintype V] [Fintype I] [Nonempty V] (v : ATSPCore.Emit.Order V)
  (a : ATSPCore.Emit.Order I) (d : ATSPCore.Tape.Table V I) (h : (ATSPCore.Tape.writeTable v a d).length ≤ b) :
  Fintype.card V ≤ b ∧ Fintype.card I ≤ b ∧ ATSPCore.Tape.Small d b
ATSPCore.Tape.input_length {V I : Type} [Fintype V] [Fintype I] (v : ATSPCore.Emit.Order V) (a : ATSPCore.Emit.Order I)
  (d : ATSPCore.Tape.Table V I) :
  have r := ATSPCore.Tape.rawSize d (ATSPCore.Tape.keys v a).items;
  have n := (ATSPCore.Tape.writeTable v a d).length;
  r ≤ n ∧ n ≤ 2 * r
ATSPCore.Tape.collect_ok {V I : Type} {b : ℕ} [Fintype V] [Fintype I] (v : ATSPCore.Emit.Order V)
  (a : ATSPCore.Emit.Order I) (d : ATSPCore.Tape.Table V I) (h : ATSPCore.Tape.Small d b)
  (sz : (ATSPCore.Tape.writeTable v a d).length ≤ b) :
  have r := ATSPCore.Tape.collect v a b (ATSPCore.Tape.writeTable v a d);
  r.value = ATSPCore.Meter.source (d.job h) d.S d.E d.D ∧
    r.ticks ≤ ATSPCore.Tape.readCap (Fintype.card V) (Fintype.card I) b ∧
      r.peak ≤ ATSPCore.Tape.readCap (Fintype.card V) (Fintype.card I) b
ATSPCore.Tape.tape_code {V I : Type} [Fintype V] [Fintype I] (L b : ℕ) :
  have n := Fintype.card V;
  have a := Fintype.card I;
  ATSPCore.Meter.EncodableIn (ATSPCore.Meter.Kit V I b L × ATSPCore.Meter.Adapter V I b)
    (ATSPCore.Meter.programSize n a b + ATSPCore.Meter.prepCode n a b)
ATSPCore.Tape.polynomial : ∃ e, ATSPCore.Tape.Within e
ATSPCore.Tape.run {V I : Type} {b L : ℕ} [Fintype V] [Fintype I] (v : ATSPCore.Emit.Order V) (a : ATSPCore.Emit.Order I)
  (c : ATSPCore.Meter.Kit V I b L) (l : List Bool) :
  ATSPCore.Circuit.Run (ATSPCore.Circuit.Scalar (ATSPCore.Meter.outWidth (Fintype.card V) b))
def ATSPCore.Tape.Solved : {V I : Type} →
  {b : ℕ} →
    [inst : Fintype V] →
      [Fintype I] →
        ATSPCore.Tape.Table V I →
          ATSPCore.Circuit.Run (ATSPCore.Circuit.Scalar (ATSPCore.Meter.outWidth (Fintype.card V) b)) → ℚ → ℕ → Prop :=
fun {V I} {b} [Fintype V] [Fintype I] d r rate p =>
  (∃ z,
      ATSPCore.Minimum d.w z ∧
        ATSPCore.Circuit.Safe (ATSPCore.Meter.outWidth (Fintype.card V) b) z ∧
          r.value = ATSPCore.Circuit.packed (ATSPCore.Meter.outWidth (Fintype.card V) b) z) ∧
    ↑r.ticks ≤ rate * ↑p ∧
      r.peak +
          (ATSPCore.Meter.programSize (Fintype.card V) (Fintype.card I) b +
            ATSPCore.Meter.prepCode (Fintype.card V) (Fintype.card I) b) ≤
        p
ATSPCore.Tape.plain_time :
  ∃ e,
    ∀ (V I : Type) [inst : Fintype V] [inst_1 : Fintype I] [Nontrivial V] (b : ℕ),
      ∃ c,
        ∀ (v : ATSPCore.Emit.Order V) (a : ATSPCore.Emit.Order I) (d : ATSPCore.Tape.Table V I),
          have l := ATSPCore.Tape.writeTable v a d;
          have p := d.S.card;
          have m := (Finset.univ \ d.S).card;
          l.length = b →
            d.Plain →
              2 * m ≤ p →
                ATSPCore.Tape.Solved d (ATSPCore.Tape.run v a c l)
                  (↑(p.choose m) * 36 ^ m *
                    ↑(ATSPCore.Meter.allowance (Fintype.card V) (Fintype.card I) 0 (Nat.clog 2 (2 * m))))
                  ((l.length + 2) ^ e)
ATSPCore.Tape.overlay_time {V I : Type} {b L : ℕ} [Fintype V] [Fintype I] [Nontrivial V] {e : ℕ}
  (poly : ATSPCore.Tape.Within e) (c : ATSPCore.Meter.Kit V I b L) (v : ATSPCore.Emit.Order V)
  (a : ATSPCore.Emit.Order I) (d : ATSPCore.Tape.Table V I) (sz : (ATSPCore.Tape.writeTable v a d).length = b)
  (depth : L ≤ Fintype.card V) (rep : (d.N.overlay d.w d.S d.E d.D).represents d.w)
  (hd : ATSPCore.starts d.E d.S (L + 1) = ∅) (hp : 2 * ((L + 1) * (Finset.univ \ d.S).card) ≤ d.S.card) {t : ℚ}
  (ht : 0 < t) :
  have l := ATSPCore.Tape.writeTable v a d;
  have m := (Finset.univ \ d.S).card;
  have h := (L + 1) * m;
  ATSPCore.Tape.Solved d (ATSPCore.Tape.run v a c l)
    (↑(d.S.card.choose h) * 4 ^ (m + h) * (1 + t) ^ h * (1 + 1 / (4 * t)) ^ m *
      ↑(ATSPCore.Meter.allowance (Fintype.card V) (Fintype.card I) L (ATSPCore.levels d.S L)))
    ((l.length + 2) ^ e)
ATSPCore.Tape.recovery :
  ∃ e,
    ∀ (V I : Type) [inst : Fintype V] [inst_1 : Fintype I] [inst_2 : Nonempty V] (b : ℕ),
      have n := Fintype.card V;
      have w := Fintype.card I;
      ∃ s,
        s.Generated (ATSPCore.Emit.Order.all V) (ATSPCore.Emit.Order.all I) ∧
          ∀ (v : ATSPCore.Emit.Order V) (a : ATSPCore.Emit.Order I) (d : ATSPCore.Tape.Table V I)
            (depth budget : List Bool) (sz : (ATSPCore.Tape.writeTable v a d).length = b),
            have j := d.job ⋯;
            have L := ATSPCore.Meter.number depth;
            have m := ATSPCore.Meter.number budget;
            have t := ATSPCore.cap V L;
            have g := ATSPCore.Circuit.obstructionGates n w b t;
            have x := (ATSPCore.Meter.findCore v s (ATSPCore.Circuit.fields j) depth budget).value;
            have z := ATSPCore.Circuit.optimizeAfter j L x;
            have u := ATSPCore.Meter.resumeBill j L x;
            have r := ATSPCore.Tape.recoverInput v a s (ATSPCore.Tape.writeTable v a d) depth budget;
            have c := ATSPCore.Tape.readCap n w b;
            ATSPCore.Circuit.SearchAnswer j L m x ∧
              (if ∃ S, ATSPCore.Fits (j.N.Admits j.w L) Finset.univ m S then ATSPCore.Answer j.w z else z = none) ∧
                ATSPCore.Circuit.Models r z
                    (c +
                      (ATSPCore.Meter.decodeTime n depth.length budget.length + ATSPCore.Circuit.time n g t (min m n) +
                        (1 + u.1)))
                    (c + ATSPCore.Meter.recoveryPeak j L m x) ∧
                  r.peak + ATSPCore.Meter.resident n w b ≤ ((ATSPCore.Tape.writeTable v a d).length + 2) ^ e
def ATSPCore.Typed.OneSided : {V T : Type} → (V → T) → (V → V → ℤ) → Finset V → Prop :=
fun {V T} r w U => ∃ f K, ∀ u ∈ U, ∀ v ∈ U, u ≠ v → w u v = f u + K (r u) v
def ATSPCore.Typed.Rect : {V T : Type} → (V → T) → (V → V → ℤ) → V → V → V → V → Prop :=
fun {V T} r w u u' v v' =>
  r u = r u' ∧ u ≠ u' ∧ u ≠ v ∧ u ≠ v' ∧ u' ≠ v ∧ u' ≠ v' ∧ v ≠ v' ∧ w u v + w u' v' ≠ w u v' + w u' v
def ATSPCore.Typed.Tri : {V T : Type} → (V → T) → (V → V → ℤ) → V → V → V → Prop :=
fun {V T} r w x y z => r x = r y ∧ r x = r z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ w x y + w y z + w z x ≠ w x z + w z y + w y x
ATSPCore.Typed.oneSided_iff {V T : Type} {r : V → T} {w : V → V → ℤ} {U : Finset V} :
  ATSPCore.Typed.OneSided r w U ↔ ATSPCore.Typed.Clear r w U
ATSPCore.Typed.violation_spec {V T : Type} {r : V → T} {w : V → V → ℤ} :
  ATSPCore.Obstructions (ATSPCore.Typed.OneSided r w) (ATSPCore.Typed.violation r w)
ATSPCore.Typed.failure {V T : Type} (r : V → T) (w : V → V → ℤ) [Fintype V] {m : ℕ} :
  ATSPCore.Typed.recognize r w m = none ↔ ¬∃ U, ATSPCore.Fits (ATSPCore.Typed.OneSided r w) Finset.univ m U
ATSPCore.Typed.success {V T : Type} (r : V → T) (w : V → V → ℤ) [Fintype V] {m : ℕ} {U : Finset V}
  (he : ATSPCore.Typed.recognize r w m = some U) : Fintype.card V ≤ U.card + m ∧ ATSPCore.Typed.OneSided r w U
ATSPCore.Typed.fixed_nodes {V T : Type} (r : V → T) (w : V → V → ℤ) [Fintype V] (m : ℕ) :
  ATSPCore.nodes (ATSPCore.Typed.violation r w) m Finset.univ ≤ (m + 1) * 4 ^ m
def ATSPCore.Typed.Core : {V : Type} → (V → V → ℤ) → ℕ → Finset V → Prop :=
fun {V} w a U => ∃ r, (∀ u ∈ U, r u < a) ∧ ATSPCore.Typed.OneSided r w U
def ATSPCore.Typed.proto : {V : Type} → (V → V → ℤ) → {a : ℕ} → ATSPCore.Typed.Guess V a → Fin a → V → ℤ :=
fun {V} w {a} g i v => ATSPCore.Typed.protoOf w g.1 (g.2.2 i) v
def ATSPCore.Typed.shift : {V : Type} → (V → V → ℤ) → {a : ℕ} → ATSPCore.Typed.Guess V a → V → Fin a → ℤ :=
fun {V} w {a} g u i => if u = g.1 then w u g.2.1 - ATSPCore.Typed.proto w g i g.2.1 else w u g.1
def ATSPCore.Typed.Consistent : {V : Type} → (V → V → ℤ) → {a : ℕ} → ATSPCore.Typed.Guess V a → Finset V → Prop :=
fun {V} w {a} g U => ∀ u ∈ U, ∃ i, g.2.2 i ≠ none ∧ ∀ v ∈ U, v ≠ u → ATSPCore.Typed.Agrees w g u i v
def ATSPCore.Typed.conflict : {V : Type} → (V → V → ℤ) → {a : ℕ} → ATSPCore.Typed.Guess V a → Finset V → Finset V :=
fun {V} w {a} g S =>
  if h : ∃ u ∈ S, ATSPCore.Typed.Stuck w g S u then
    insert h.choose (Finset.image (ATSPCore.Typed.miss w g S h.choose) {i | g.2.2 i ≠ none})
  else ∅
ATSPCore.Typed.conflict_spec {V : Type} {w : V → V → ℤ} {a : ℕ} (g : ATSPCore.Typed.Guess V a) :
  ATSPCore.Obstructions (ATSPCore.Typed.Consistent w g) (ATSPCore.Typed.conflict w g)
ATSPCore.Typed.core_of_consistent {V : Type} {w : V → V → ℤ} {a : ℕ} {g : ATSPCore.Typed.Guess V a} {U : Finset V}
  (h : ATSPCore.Typed.Consistent w g U) : ATSPCore.Typed.Core w a U
ATSPCore.Typed.consistent_of_core {V : Type} {w : V → V → ℤ} {a : ℕ} {U : Finset V} (h : ATSPCore.Typed.Core w a U)
  (big : 2 * a < U.card) : ∃ g, ATSPCore.Typed.Consistent w g U
def ATSPCore.Typed.smallSearch : {V : Type} → (V → V → ℤ) → [Fintype V] → ℕ → ℕ → Option (Finset V) :=
fun {V} w [Fintype V] a k =>
  List.findSome? (fun U => if ∃ ρ, ATSPCore.Typed.Clear (ATSPCore.Typed.extend a U ρ) w U then some U else none)
    (Finset.powersetCard k Finset.univ).toList
def ATSPCore.Typed.recognizeCore : {V : Type} → (V → V → ℤ) → [Fintype V] → ℕ → ℕ → Option (Finset V) :=
fun {V} w [Fintype V] a m =>
  if Fintype.card V ≤ 2 * a + m then ATSPCore.Typed.smallSearch w a (Fintype.card V - m)
  else ATSPCore.Typed.guessSearch w a m
ATSPCore.Typed.core_success {V : Type} {w : V → V → ℤ} {a : ℕ} [Fintype V] {m : ℕ} {U : Finset V}
  (he : ATSPCore.Typed.recognizeCore w a m = some U) : Fintype.card V ≤ U.card + m ∧ ATSPCore.Typed.Core w a U
ATSPCore.Typed.core_failure {V : Type} {w : V → V → ℤ} {a : ℕ} [Fintype V] {m : ℕ} :
  ATSPCore.Typed.recognizeCore w a m = none ↔ ¬∃ U, Fintype.card V ≤ U.card + m ∧ ATSPCore.Typed.Core w a U
def ATSPCore.Typed.recognitionCalls : {V : Type} → (V → V → ℤ) → [Fintype V] → ℕ → ℕ → ℕ :=
fun {V} w [Fintype V] a m =>
  if Fintype.card V ≤ 2 * a + m then (Fintype.card V).choose (Fintype.card V - m) * a ^ (Fintype.card V - m)
  else ∑ g, ATSPCore.nodes (ATSPCore.Typed.conflict w g) m Finset.univ
ATSPCore.Typed.recognition_calls {V : Type} (w : V → V → ℤ) [Fintype V] (a m : ℕ) :
  have n := Fintype.card V;
  ATSPCore.Typed.recognitionCalls w a m ≤
    (n + 1) ^ (2 * a + 2) * ((m + 1) * (a + 1) ^ m) + (n + 1) ^ (2 * a) * (a + 1) ^ (2 * a)
ATSPCore.Typed.eight_types {a m n : ℕ} (ha : a ≤ 8) (hm : 10 * m ≤ n) : ↑(a + 1) ^ m ≤ (5 / 4) ^ n
def ATSPCore.Typed.portNet : {V I : Type} → (V → I → Prop) → (V → ℤ) → (I → V → ℤ) → ATSPCore.Network V I :=
fun {V I} t f K =>
  { direct := fun x x_1 => False, price := fun x x_1 => 0, emit := t, accept := fun x x_1 => True, F := fun u x => f u,
    K := K }
ATSPCore.Typed.coreNet_factors {V : Type} {w : V → V → ℤ} {a : ℕ} {U : Finset V} (h : ATSPCore.Typed.Core w a U) :
  ATSPCore.Factors (ATSPCore.Typed.coreNet w a U) U w
def ATSPCore.Typed.recoverFixed : {V I : Type} → (V → V → ℤ) → [Fintype V] → [Fintype I] → (V → I) → ℕ → Option ℤ :=
fun {V I} w [Fintype V] [Fintype I] r m =>
  (ATSPCore.Typed.recognize r w m).bind fun U =>
    ATSPCore.dispatch (ATSPCore.Typed.fixedNet w r U) w U 0 (fun x x_1 => False) w
ATSPCore.Typed.recoverFixed_spec {V I : Type} (w : V → V → ℤ) [Fintype V] [Fintype I] (r : V → I) (m : ℕ) :
  if ∃ U, Fintype.card V ≤ U.card + m ∧ ATSPCore.Typed.OneSided r w U then
    ATSPCore.Answer w (ATSPCore.Typed.recoverFixed w r m)
  else ATSPCore.Typed.recoverFixed w r m = none
def ATSPCore.Typed.recoverCore : {V : Type} → (V → V → ℤ) → [Fintype V] → ℕ → ℕ → Option ℤ :=
fun {V} w [Fintype V] a m =>
  (ATSPCore.Typed.recognizeCore w a m).bind fun U =>
    ATSPCore.dispatch (ATSPCore.Typed.coreNet w a U) w U 0 (fun x x_1 => False) w
ATSPCore.Typed.recoverCore_spec {V : Type} (w : V → V → ℤ) [Fintype V] (a m : ℕ) :
  if ∃ U, Fintype.card V ≤ U.card + m ∧ ATSPCore.Typed.Core w a U then
    ATSPCore.Answer w (ATSPCore.Typed.recoverCore w a m)
  else ATSPCore.Typed.recoverCore w a m = none
ATSPCore.Typed.core_composition {V : Type} (w : V → V → ℤ) [Fintype V] [Nonempty V] {a m : ℕ} {U : Finset V}
  (he : ATSPCore.Typed.recognizeCore w a m = some U) (hp : 2 * (Finset.univ \ U).card ≤ U.card) :
  have n := Fintype.card V;
  have q := (Finset.univ \ U).card;
  ATSPCore.Factors (ATSPCore.Typed.coreNet w a U) U w ∧
    q ≤ m ∧
      ↑(ATSPCore.Typed.recognitionCalls w a m) + ↑(ATSPCore.Stream.total (Fin a) U 0) ≤
        ↑((n + 1) ^ (2 * a + 2) * ((m + 1) * (a + 1) ^ m) + (n + 1) ^ (2 * a) * (a + 1) ^ (2 * a)) +
          ↑(U.card.choose q) * 36 ^ q * ↑(ATSPCore.Stream.overhead n q a 0)
ATSPCore.Typed.eight_type_rates {V : Type} (w : V → V → ℤ) [Fintype V] [Nonempty V] {a m : ℕ} {U : Finset V}
  (ha : a ≤ 8) (hm : 10 * m ≤ Fintype.card V) (room : ATSPCore.Stream.Room (Fintype.card V) a)
  (he : ATSPCore.Typed.recognizeCore w a m = some U) :
  have n := Fintype.card V;
  ↑(a + 1) ^ m ≤ (5 / 4) ^ n ∧ ↑(ATSPCore.Stream.total (Fin a) U 0) ≤ (1960 / 1000) ^ n
def ATSPCore.special : {K : Type} → [Field K] → K → ℕ → ℕ → ℕ → ℕ → K :=
fun {K} [Field K] z p m d s => ↑(m.choose d) ^ 2 * ↑(p.choose s) * z ^ (2 * d) * 4 ^ (m + s - d)
def ATSPCore.specialSum : {K : Type} → [Field K] → K → ℕ → ℕ → K :=
fun {K} [Field K] z p m => ∑ d ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1 - d), ATSPCore.special z p m d s
ATSPCore.special_bound {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (p m : ℕ) {z t : K} (hz : 0 ≤ z)
  (ht : 1 ≤ t) : ATSPCore.specialSum z p m ≤ (2 * t + z) ^ (2 * m) * (1 + 4 / t ^ 2) ^ p
ATSPCore.special_zero90 {p m : ℕ} (hp : 9 * m ≤ p) : ATSPCore.specialSum 1 p m ≤ (46 / 25) ^ (m + p)
ATSPCore.special_two90 {p m : ℕ} (hp : 9 * m ≤ p) : ATSPCore.specialSum 2 p m ≤ (187 / 100) ^ (m + p)
ATSPCore.special_eight90 {p m : ℕ} (hp : 9 * m ≤ p) : ATSPCore.specialSum 8 p m ≤ (249 / 125) ^ (m + p)
ATSPCore.special_rectangular (a b p m : ℕ) {z' : ℚ} (hz' : 0 ≤ z') (hz : ↑a * ↑b ≤ z' ^ 2) {t : ℚ} (ht : 1 ≤ t) :
  ATSPCore.specialSum (√(↑a * ↑b)) p m ≤ ↑((2 * t + z') ^ (2 * m) * (1 + 4 / t ^ 2) ^ p)
ATSPCore.special_rectangular_half (a b p m : ℕ) {t : ℚ} (ht : 1 ≤ t) :
  ATSPCore.specialSum (√(↑a * ↑b)) p m ≤ ↑((2 * t + (↑a + ↑b) / 2) ^ (2 * m) * (1 + 4 / t ^ 2) ^ p)
def ATSPCore.Profiles : ℕ → ℕ → ℕ → Type :=
fun a b n => { M // ∑ i, ∑ j, M i j ≤ n }
ATSPCore.profiles_card (a b n : ℕ) : Fintype.card (ATSPCore.Profiles a b n) ≤ (n + 1) ^ (a * b)
def ATSPCore.restrictedOverhead : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
fun n m a b L => Fintype.card (ATSPCore.Profiles a b n) * ATSPCore.Stream.overhead n m a L
ATSPCore.restrictedOverhead_le (n m a b L : ℕ) :
  ATSPCore.restrictedOverhead n m a b L ≤ (n + 1) ^ (a * b) * ATSPCore.Stream.overhead n m a L
ATSPCore.restricted_absorb {n m a b L : ℕ} (hm : m ≤ n) (hl : L ≤ 1) (h : ATSPCore.Stream.Room n (a * (b + 1))) :
  ↑(ATSPCore.restrictedOverhead n m a b L) ≤ (1 + 1 / 4096) ^ n
ATSPCore.restricted_rate {n m a b p L : ℕ} (h : ATSPCore.Stream.Room n (a * (b + 1))) (hl : L ≤ 1) (hm : m ≤ n)
  (hn : n = m + p) {z b0 r : ℚ} (hb0 : 0 ≤ b0) (hr : b0 * (1 + 1 / 4096) ≤ r)
  (hsum : ATSPCore.specialSum z p m ≤ b0 ^ (m + p)) :
  ATSPCore.specialSum z p m * ↑(ATSPCore.restrictedOverhead n m a b L) ≤ r ^ n
ATSPCore.restricted_zero90_slack {n m a b p L : ℕ} (h : ATSPCore.Stream.Room n (a * (b + 1))) (hl : L ≤ 1) (hm : m ≤ n)
  (hn : n = m + p) (hp : 9 * m ≤ p) :
  ATSPCore.specialSum 1 p m * ↑(ATSPCore.restrictedOverhead n m a b L) ≤ (185 / 100) ^ n
ATSPCore.restricted_two90_slack {n m a b p L : ℕ} (h : ATSPCore.Stream.Room n (a * (b + 1))) (hl : L ≤ 1) (hm : m ≤ n)
  (hn : n = m + p) (hp : 9 * m ≤ p) :
  ATSPCore.specialSum 2 p m * ↑(ATSPCore.restrictedOverhead n m a b L) ≤ (1875 / 1000) ^ n
ATSPCore.restricted_eight90_slack {n m a b p L : ℕ} (h : ATSPCore.Stream.Room n (a * (b + 1))) (hl : L ≤ 1) (hm : m ≤ n)
  (hn : n = m + p) (hp : 9 * m ≤ p) :
  ATSPCore.specialSum 8 p m * ↑(ATSPCore.restrictedOverhead n m a b L) ≤ (1995 / 1000) ^ n
ATSPCore.Typed.clear_empty {V T : Type} {r : V → T} {w : V → V → ℤ} : ATSPCore.Typed.Clear r w ∅
ATSPCore.Typed.clear_mono {V T : Type} {r : V → T} {w : V → V → ℤ} {S U : Finset V} (h : ATSPCore.Typed.Clear r w S)
  (sub : U ⊆ S) : ATSPCore.Typed.Clear r w U
ATSPCore.witnessOf_spec {V : Type} [DecidableEq V] {P : Finset V → Prop} {c : ℕ} {l : List V} (full : ∀ (v : V), v ∈ l)
  (empty : P ∅) (down : ∀ (S U : Finset V), P S → U ⊆ S → P U)
  (small : ∀ (B : Finset V), ¬P B → (∀ v ∈ B, P (B.erase v)) → B.card ≤ c) :
  ATSPCore.Obstructions P (ATSPCore.witnessOf P l) ∧ ∀ (S : Finset V), (ATSPCore.witnessOf P l S).card ≤ c
ATSPCore.witnessOf_card {V : Type} [DecidableEq V] {l : List V} {P : Finset V → Prop} {bad : Finset V → Finset V}
  {c : ℕ} (spec : ATSPCore.Obstructions P bad) (card : ∀ (S : Finset V), (bad S).card ≤ c) (full : ∀ (v : V), v ∈ l)
  (empty : P ∅) (down : ∀ (S U : Finset V), P S → U ⊆ S → P U) :
  ATSPCore.Obstructions P (ATSPCore.witnessOf P l) ∧ ∀ (S : Finset V), (ATSPCore.witnessOf P l S).card ≤ c
ATSPCore.clean_empty {V : Type} (H E : V → V → Prop) (L : ℕ) : ATSPCore.Clean H E L ∅
ATSPCore.obstruction_obstructions {V : Type} (H E : V → V → Prop) (L : ℕ) :
  ATSPCore.Obstructions (ATSPCore.Clean H E L) (ATSPCore.obstruction H E L)
ATSPCore.obstruction_card {V : Type} (H E : V → V → Prop) (L : ℕ) (S : Finset V) :
  (ATSPCore.obstruction H E L S).card ≤ L + 2
def ATSPCore.Circuit.Serves : {V X : Type} →
  ATSPCore.Circuit.Net (X ⊕ V) V → (X → Bool) → (Finset V → Finset V) → Prop :=
fun {V X} c x bad => ∀ (S : Finset V), c.run (Sum.elim x (ATSPCore.Circuit.vector S)) = ATSPCore.Circuit.vector (bad S)
ATSPCore.Circuit.traversal_bill_of {V : Type} [Fintype V] {X : Type} {c : ATSPCore.Circuit.Net (X ⊕ V) V} {x : X → Bool}
  {bad : Finset V → Finset V} (o : ATSPCore.Emit.Order V) (h : ATSPCore.Circuit.Serves c x bad) {g L : ℕ}
  (hg : c.ops.length ≤ g) (hk : ∀ (S : Finset V), (bad S).card ≤ L + 2) (m : ℕ) (S : Finset V) :
  (ATSPCore.Circuit.traverse o c x m (ATSPCore.Circuit.vector S)).ticks ≤ ATSPCore.Circuit.time (Fintype.card V) g L m ∧
    (ATSPCore.Circuit.traverse o c x m (ATSPCore.Circuit.vector S)).peak ≤ ATSPCore.Circuit.live (Fintype.card V) g m
ATSPCore.Circuit.emitted_card {V I : Type} {b : ℕ} (a : ATSPCore.Circuit.Instance V I b) (L : ℕ) {l : List V}
  (full : ∀ (v : V), v ∈ l) (S : Finset V) : (ATSPCore.Circuit.emittedIn l a L S).card ≤ L + 2
ATSPCore.Circuit.fits_univ_min {V : Type} [Fintype V] (good : Finset V → Prop) (m : ℕ) (U : Finset V) :
  ATSPCore.Fits good Finset.univ (min m (Fintype.card V)) U ↔ ATSPCore.Fits good Finset.univ m U
def ATSPCore.Circuit.AnswerOf : {V : Type} →
  [Fintype V] → (Finset V → Prop) → ℕ → Option (ATSPCore.Circuit.Mask V) → Prop :=
fun {V} [Fintype V] good m x =>
  match x with
  | none => ¬∃ S, ATSPCore.Fits good Finset.univ m S
  | some u => ∃ S, u = ATSPCore.Circuit.vector S ∧ ATSPCore.Fits good Finset.univ m S
ATSPCore.Circuit.search_answer_of {V X : Type} [Fintype V] {c : ATSPCore.Circuit.Net (X ⊕ V) V} {x : X → Bool}
  {bad : Finset V → Finset V} {good : Finset V → Prop} (o : ATSPCore.Emit.Order V) (h : ATSPCore.Circuit.Serves c x bad)
  (spec : ATSPCore.Obstructions good bad) {target : Finset V → Prop} (m : ℕ)
  (cap :
    ∀ (U : Finset V),
      ATSPCore.Fits good Finset.univ (min m (Fintype.card V)) U ↔ ATSPCore.Fits target Finset.univ m U) :
  ATSPCore.Circuit.AnswerOf target m (ATSPCore.Circuit.traverse o c x (min m (Fintype.card V)) fun x => true).value
ATSPCore.Cells.cell_search_run {X V : Type} [Fintype V] (o : ATSPCore.Emit.Order V) (c : ATSPCore.Circuit.Net (X ⊕ V) V)
  (x : X → Bool) (bad : Finset V → Finset V) (good : Finset V → Prop) {g L : ℕ} (hg : c.ops.length ≤ g)
  (h : ATSPCore.Circuit.Serves c x bad) (spec : ATSPCore.Obstructions good bad)
  (size : ∀ (S : Finset V), (bad S).card ≤ L + 2) {target : Finset V → Prop} (m : ℕ)
  (cap :
    ∀ (U : Finset V), ATSPCore.Fits good Finset.univ (min m (Fintype.card V)) U ↔ ATSPCore.Fits target Finset.univ m U)
  (s : ATSPCore.Cells.Store (ATSPCore.Cells.Slot X V)) :
  s ATSPCore.Cells.Slot.zero = false →
    (∀ (i : X), s (ATSPCore.Cells.Slot.input i) = x i) →
      ∃ s' u,
        ATSPCore.Cells.Runs (ATSPCore.Cells.searchCmd o c (min m (Fintype.card V))) s s' u ∧
          ATSPCore.Cells.answer s' = (ATSPCore.Circuit.traverse o c x (min m (Fintype.card V)) fun x => true).value ∧
            ATSPCore.Circuit.AnswerOf target m (ATSPCore.Cells.answer s') ∧
              u ≤
                (7 * Fintype.card V + 7) * ATSPCore.Circuit.time (Fintype.card V) g L (min m (Fintype.card V)) +
                    Fintype.card V +
                  1
ATSPCore.Circuit.typed_size (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] {T : Type} [DecidableEq T] (r : V → T) (b : ℕ) :
  (ATSPCore.Circuit.typedNet V I r b).ops.length ≤
    ATSPCore.Circuit.gOracleCost (Fintype.card V) (ATSPCore.Circuit.typedCost (Fintype.card V) b)
ATSPCore.Circuit.typed_run {I : Type} {b : ℕ} {V : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V]
  [ATSPCore.Emit.Enum I] [DecidableEq V] {T : Type} [DecidableEq T] (r : V → T) (a : ATSPCore.Circuit.Instance V I b)
  (S : Finset V) :
  ATSPCore.Circuit.Net.run (ATSPCore.Circuit.typedNet V I r b) (ATSPCore.Circuit.load (a, S)) =
    ATSPCore.Circuit.vector (ATSPCore.Circuit.typedIn r (ATSPCore.Emit.Enum.items V) a S)
ATSPCore.Circuit.typed_serves {I : Type} {b : ℕ} {V : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V]
  [ATSPCore.Emit.Enum I] [DecidableEq V] {T : Type} [DecidableEq T] (r : V → T) (a : ATSPCore.Circuit.Instance V I b) :
  ATSPCore.Circuit.Serves (ATSPCore.Circuit.typedNet V I r b) (ATSPCore.Circuit.fields a)
    (ATSPCore.Circuit.typedIn r (ATSPCore.Emit.Enum.items V) a)
ATSPCore.Meter.Poly.typed_poly : ∃ e, ∀ (n b N : ℕ), n ≤ N → b ≤ N → ATSPCore.Circuit.typedCost n b ≤ (N + 2) ^ e
ATSPCore.Circuit.typed_obstructions {V I T : Type} [DecidableEq V] [DecidableEq T] {b : ℕ} (r : V → T)
  (a : ATSPCore.Circuit.Instance V I b) {l : List V} (full : ∀ (v : V), v ∈ l) :
  ATSPCore.Obstructions (ATSPCore.Typed.Clear r a.w) (ATSPCore.Circuit.typedIn r l a)
ATSPCore.Circuit.typed_card {V I T : Type} [DecidableEq V] [DecidableEq T] {b : ℕ} (r : V → T)
  (a : ATSPCore.Circuit.Instance V I b) {l : List V} (full : ∀ (v : V), v ∈ l) (S : Finset V) :
  (ATSPCore.Circuit.typedIn r l a S).card ≤ 4
ATSPCore.Circuit.typed_recognition {V I T : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq T] (r : V → T) (b : ℕ) :
  have n := Fintype.card V;
  have g := ATSPCore.Circuit.gOracleCost n (ATSPCore.Circuit.typedCost n b);
  have c := ATSPCore.Circuit.typedNet V I r b;
  c.ops.length ≤ g ∧
    ∀ (o : ATSPCore.Emit.Order V) (a : ATSPCore.Circuit.Instance V I b) (m : ℕ),
      have z := ATSPCore.Circuit.searchBits o c (ATSPCore.Circuit.fields a) m;
      ATSPCore.Circuit.AnswerOf (ATSPCore.Typed.Clear r a.w) m z.value ∧
        z.ticks ≤ ATSPCore.Circuit.time n g 2 (min m n) ∧ z.peak ≤ ATSPCore.Circuit.live n g (min m n)
ATSPCore.Circuit.typed_agrees {V I T : Type} [Fintype V] {b : ℕ} (r : V → T) (a : ATSPCore.Circuit.Instance V I b)
  (m : ℕ) {z : Option (ATSPCore.Circuit.Mask V)} (h : ATSPCore.Circuit.AnswerOf (ATSPCore.Typed.Clear r a.w) m z) :
  (z = none ↔ ATSPCore.Typed.recognize r a.w m = none) ∧
    ∀ (u : ATSPCore.Circuit.Mask V),
      z = some u → ∃ S, u = ATSPCore.Circuit.vector S ∧ ATSPCore.Typed.OneSided r a.w S ∧ Fintype.card V ≤ S.card + m
ATSPCore.Circuit.cell_typed {V I T : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq T] (r : V → T) (b : ℕ) :
  have n := Fintype.card V;
  have g := ATSPCore.Circuit.gOracleCost n (ATSPCore.Circuit.typedCost n b);
  have c := ATSPCore.Circuit.typedNet V I r b;
  c.ops.length ≤ g ∧
    ∀ (o : ATSPCore.Emit.Order V) (m : ℕ),
      have d := min m n;
      (ATSPCore.Cells.searchCmd o c d).size ≤ (d + 1) * (2 * g + 24 * n + 43) + 2 * n + 4 ∧
        (ATSPCore.Cells.work (ATSPCore.Cells.searchCmd o c d)).card ≤ g + n + 2 + (d + 1) * (5 * n + 4) ∧
          ∀ (a : ATSPCore.Circuit.Instance V I b)
            (s : ATSPCore.Cells.Store (ATSPCore.Cells.Slot (ATSPCore.Circuit.Address V I b) V)),
            s ATSPCore.Cells.Slot.zero = false →
              (∀ (i : ATSPCore.Circuit.Address V I b), s (ATSPCore.Cells.Slot.input i) = ATSPCore.Circuit.fields a i) →
                ∃ s' u,
                  ATSPCore.Cells.Runs (ATSPCore.Cells.searchCmd o c d) s s' u ∧
                    (ATSPCore.Cells.answer s' = none ↔ ATSPCore.Typed.recognize r a.w m = none) ∧
                      (∀ (v : ATSPCore.Circuit.Mask V),
                          ATSPCore.Cells.answer s' = some v →
                            ∃ S,
                              v = ATSPCore.Circuit.vector S ∧
                                ATSPCore.Typed.OneSided r a.w S ∧ Fintype.card V ≤ S.card + m) ∧
                        u ≤ (7 * n + 7) * ATSPCore.Circuit.time n g 2 d + n + 1
theorem ATSPCore.Typed.consistent_empty : ∀ {V : Type} {w : V → V → ℤ} {a : ℕ} (g : ATSPCore.Typed.Guess V a),
  ATSPCore.Typed.Consistent w g ∅ :=
fun {V} {w} {a} g u hu => absurd hu (Finset.notMem_empty u)
ATSPCore.Typed.consistent_mono {V : Type} {w : V → V → ℤ} {a✝ : ℕ} {g : ATSPCore.Typed.Guess V a✝} {U U' : Finset V}
  (sub : U' ⊆ U) (h : ATSPCore.Typed.Consistent w g U) : ATSPCore.Typed.Consistent w g U'
inductive ATSPCore.Circuit.GuessSlot : Type → ℕ → Type
number of parameters: 2
constructors:
ATSPCore.Circuit.GuessSlot.anchor : {V : Type} → {a : ℕ} → V → ATSPCore.Circuit.GuessSlot V a
ATSPCore.Circuit.GuessSlot.second : {V : Type} → {a : ℕ} → V → ATSPCore.Circuit.GuessSlot V a
ATSPCore.Circuit.GuessSlot.reps : {V : Type} → {a : ℕ} → Fin a → Option (V × V) → ATSPCore.Circuit.GuessSlot V a
def ATSPCore.Circuit.guessBits : {V : Type} →
  {a : ℕ} → ATSPCore.Typed.Guess V a → ATSPCore.Circuit.GuessSlot V a → Bool :=
fun {V} {a} g x =>
  match x with
  | ATSPCore.Circuit.GuessSlot.anchor v => decide (g.1 = v)
  | ATSPCore.Circuit.GuessSlot.second v => decide (g.2.1 = v)
  | ATSPCore.Circuit.GuessSlot.reps i t => decide (g.2.2 i = t)
def ATSPCore.Circuit.guessFields : {V I : Type} →
  {b a : ℕ} →
    ATSPCore.Circuit.Instance V I b →
      ATSPCore.Typed.Guess V a → ATSPCore.Circuit.Address V I b ⊕ ATSPCore.Circuit.GuessSlot V a → Bool :=
fun {V I} {b a} A g => Sum.elim (ATSPCore.Circuit.fields A) (ATSPCore.Circuit.guessBits g)
def ATSPCore.Circuit.guessLoad : {V I : Type} →
  {b a : ℕ} →
    ATSPCore.Circuit.GuessDom V I b a → (ATSPCore.Circuit.Address V I b ⊕ ATSPCore.Circuit.GuessSlot V a) ⊕ V → Bool :=
fun {V I} {b a} z => Sum.elim (ATSPCore.Circuit.guessFields z.1 z.2.2) (ATSPCore.Circuit.vector z.2.1)
@[reducible] def ATSPCore.Circuit.GuessEngine : Type → Type → ℕ → ℕ → Type :=
fun V I b a => ATSPCore.Circuit.Net ((ATSPCore.Circuit.Address V I b ⊕ ATSPCore.Circuit.GuessSlot V a) ⊕ V) V
structure ATSPCore.Circuit.GuessBits {X V : Type} (G : ATSPCore.Circuit.Bank X) (a : ℕ)
  (g : X → ATSPCore.Typed.Guess V a) : Type
number of parameters: 5
fields:
  ATSPCore.Circuit.GuessBits.anchor : (u : V) → G.At fun z => (g z).1 = u
  ATSPCore.Circuit.GuessBits.second : (u : V) → G.At fun z => (g z).2.1 = u
  ATSPCore.Circuit.GuessBits.reps : (i : Fin a) → (t : Option (V × V)) → G.At fun z => (g z).2.2 i = t
constructor:
  ATSPCore.Circuit.GuessBits.mk {X V : Type} {G : ATSPCore.Circuit.Bank X} {a : ℕ} {g : X → ATSPCore.Typed.Guess V a}
    (anchor : (u : V) → G.At fun z => (g z).1 = u) (second : (u : V) → G.At fun z => (g z).2.1 = u)
    (reps : (i : Fin a) → (t : Option (V × V)) → G.At fun z => (g z).2.2 i = t) : ATSPCore.Circuit.GuessBits G a g
def ATSPCore.Circuit.firstPrice : {V : Type} → (V → V → ℤ) → Option (V × V) → V → ℤ :=
fun {V} w x x_1 =>
  match x, x_1 with
  | none, x => 0
  | some p, v => w p.1 v
def ATSPCore.Circuit.secondPrice : {V : Type} → (V → V → ℤ) → Option (V × V) → V → ℤ :=
fun {V} w x x_1 =>
  match x, x_1 with
  | none, x => 0
  | some p, v => w p.2 v
def ATSPCore.Circuit.protoAt : {V : Type} → [DecidableEq V] → (V → V → ℤ) → V → Option (V × V) → V → ℤ :=
fun {V} [DecidableEq V] w c x x_1 =>
  match x, x_1 with
  | none, x => 0
  | some p, v => if v = p.1 then w p.2 v - w p.2 c else w p.1 v - w p.1 c
def ATSPCore.Circuit.shiftAt : {V : Type} →
  [DecidableEq V] → {a : ℕ} → (V → V → ℤ) → ATSPCore.Typed.Guess V a → V → Fin a → ℤ :=
fun {V} [DecidableEq V] {a} w g u i =>
  if u = g.1 then w u g.2.1 - ATSPCore.Circuit.protoAt w g.1 (g.2.2 i) g.2.1 else w u g.1
def ATSPCore.Circuit.agreesAt : {V : Type} →
  [DecidableEq V] → {a : ℕ} → (V → V → ℤ) → ATSPCore.Typed.Guess V a → V → Fin a → V → Prop :=
fun {V} [DecidableEq V] {a} w g u i v =>
  w u v = ATSPCore.Circuit.shiftAt w g u i + ATSPCore.Circuit.protoAt w g.1 (g.2.2 i) v
ATSPCore.Circuit.protoAt_eq {V : Type} [DecidableEq V] {w : V → V → ℤ} (c : V) (t : Option (V × V)) (v : V) :
  ATSPCore.Circuit.protoAt w c t v = ATSPCore.Typed.protoOf w c t v
ATSPCore.Circuit.proto_eq {V : Type} [DecidableEq V] {a : ℕ} {w : V → V → ℤ} (g : ATSPCore.Typed.Guess V a) (i : Fin a)
  (v : V) : ATSPCore.Circuit.protoAt w g.1 (g.2.2 i) v = ATSPCore.Typed.proto w g i v
ATSPCore.Circuit.shiftAt_eq {V : Type} [DecidableEq V] {a : ℕ} {w : V → V → ℤ} (g : ATSPCore.Typed.Guess V a) (u : V)
  (i : Fin a) : ATSPCore.Circuit.shiftAt w g u i = ATSPCore.Typed.shift w g u i
ATSPCore.Circuit.agreesAt_iff {V : Type} [DecidableEq V] {a : ℕ} {w : V → V → ℤ} (g : ATSPCore.Typed.Guess V a) (u : V)
  (i : Fin a) (v : V) : ATSPCore.Circuit.agreesAt w g u i v ↔ ATSPCore.Typed.Agrees w g u i v
def ATSPCore.Circuit.selCost : ℕ → ℕ → ℕ :=
fun r k => r * (k + 2) + 1
def ATSPCore.Circuit.subCost : ℕ → ℕ → ℕ → ℕ :=
fun n k l => ATSPCore.Circuit.addCost n (ATSPCore.Circuit.addCost n k 1) (l + 1)
def ATSPCore.Circuit.muxCost : ℕ → ℕ → ℕ → ℕ :=
fun kc kA kB => 2 * kc + kA + kB + 4
def ATSPCore.Circuit.repCost : ℕ → ℕ :=
fun n => ATSPCore.Circuit.selCost (n * n + 1) 1
def ATSPCore.Circuit.repAtCost : ℕ → ℕ :=
fun n => ATSPCore.Circuit.selCost n (ATSPCore.Circuit.repCost n)
def ATSPCore.Circuit.protoCost : ℕ → ℕ → ℕ :=
fun n b =>
  ATSPCore.Circuit.muxCost (n + 1)
    (ATSPCore.Circuit.subCost (b + 4) (ATSPCore.Circuit.repCost n) (ATSPCore.Circuit.repAtCost n))
    (ATSPCore.Circuit.subCost (b + 4) (ATSPCore.Circuit.repCost n) (ATSPCore.Circuit.repAtCost n))
def ATSPCore.Circuit.protoAtCost : ℕ → ℕ → ℕ :=
fun n b => ATSPCore.Circuit.selCost n (ATSPCore.Circuit.protoCost n b)
def ATSPCore.Circuit.shiftCost : ℕ → ℕ → ℕ :=
fun n b =>
  ATSPCore.Circuit.muxCost 0
    (ATSPCore.Circuit.subCost (b + 4) (ATSPCore.Circuit.selCost n 0) (ATSPCore.Circuit.protoAtCost n b))
    (ATSPCore.Circuit.selCost n 0)
def ATSPCore.Circuit.agreeCost : ℕ → ℕ → ℕ :=
fun n b =>
  ATSPCore.Circuit.wordEqCost (b + 3) 0
    (ATSPCore.Circuit.addCost (b + 4) (ATSPCore.Circuit.shiftCost n b) (ATSPCore.Circuit.protoCost n b))
def ATSPCore.Circuit.guessCost : ℕ → ℕ → ℕ → ℕ :=
fun n a b => ATSPCore.Circuit.allCost n (a * (ATSPCore.Circuit.allCost n (ATSPCore.Circuit.agreeCost n b + 2) + 3) + 2)
ATSPCore.Circuit.proto_fits {V : Type} [DecidableEq V] {a : ℕ} {w : V → V → ℤ} {b : ℕ}
  (hw : ∀ (u v : V), ATSPCore.Circuit.fits (w u v) b) (g : ATSPCore.Typed.Guess V a) (i : Fin a) (v : V) :
  ATSPCore.Circuit.fits (ATSPCore.Circuit.protoAt w g.1 (g.2.2 i) v) (b + 1)
ATSPCore.Circuit.shift_fits {V : Type} [DecidableEq V] {a : ℕ} {w : V → V → ℤ} {b : ℕ}
  (hw : ∀ (u v : V), ATSPCore.Circuit.fits (w u v) b) (g : ATSPCore.Typed.Guess V a) (u : V) (i : Fin a) :
  ATSPCore.Circuit.fits (ATSPCore.Circuit.shiftAt w g u i) (b + 2)
ATSPCore.Circuit.agree_fits {V : Type} [DecidableEq V] {a : ℕ} {w : V → V → ℤ} {b : ℕ}
  (hw : ∀ (u v : V), ATSPCore.Circuit.fits (w u v) b) (g : ATSPCore.Typed.Guess V a) (u : V) (i : Fin a) (v : V) :
  ATSPCore.Circuit.fits (w u v - (ATSPCore.Circuit.shiftAt w g u i + ATSPCore.Circuit.protoAt w g.1 (g.2.2 i) v))
      (b + 3) ∧
    ATSPCore.Circuit.fits (w u v - (ATSPCore.Circuit.shiftAt w g u i + ATSPCore.Circuit.protoAt w g.1 (g.2.2 i) v) - 1)
      (b + 3)
ATSPCore.Circuit.proto_first {X V : Type} {a : ℕ} [DecidableEq V] (w : X → V → V → ℤ) (i : Fin a) (v : V) (z : X)
  {g : X → ATSPCore.Typed.Guess V a} (h : Option.map Prod.fst ((g z).2.2 i) = some v) :
  ATSPCore.Circuit.protoAt (w z) (g z).1 ((g z).2.2 i) v =
    ATSPCore.Circuit.secondPrice (w z) ((g z).2.2 i) v - ATSPCore.Circuit.secondPrice (w z) ((g z).2.2 i) (g z).1
ATSPCore.Circuit.proto_second {X V : Type} {a : ℕ} [DecidableEq V] (w : X → V → V → ℤ) (i : Fin a) (v : V) (z : X)
  {g : X → ATSPCore.Typed.Guess V a} (h : ¬Option.map Prod.fst ((g z).2.2 i) = some v) :
  ATSPCore.Circuit.protoAt (w z) (g z).1 ((g z).2.2 i) v =
    ATSPCore.Circuit.firstPrice (w z) ((g z).2.2 i) v - ATSPCore.Circuit.firstPrice (w z) ((g z).2.2 i) (g z).1
ATSPCore.Circuit.guess_size (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] (b a : ℕ) :
  (ATSPCore.Circuit.guessNet V I b a).ops.length ≤
    ATSPCore.Circuit.gOracleCost (Fintype.card V) (ATSPCore.Circuit.guessCost (Fintype.card V) a b)
ATSPCore.Circuit.guess_run {V I : Type} {b a : ℕ} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] (A : ATSPCore.Circuit.Instance V I b) (g : ATSPCore.Typed.Guess V a) (S : Finset V) :
  ATSPCore.Circuit.Net.run (ATSPCore.Circuit.guessNet V I b a) (ATSPCore.Circuit.guessLoad (A, S, g)) =
    ATSPCore.Circuit.vector (ATSPCore.Circuit.guessIn A.w (ATSPCore.Emit.Enum.items V) g S)
ATSPCore.Circuit.guess_serves {V I : Type} {b a : ℕ} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V]
  [ATSPCore.Emit.Enum I] [DecidableEq V] (A : ATSPCore.Circuit.Instance V I b) (g : ATSPCore.Typed.Guess V a) :
  ATSPCore.Circuit.Serves (ATSPCore.Circuit.guessNet V I b a) (ATSPCore.Circuit.guessFields A g)
    (ATSPCore.Circuit.guessIn A.w (ATSPCore.Emit.Enum.items V) g)
ATSPCore.Meter.Poly.guess {X : Type} {s n a b : X → ℕ} (hn : ATSPCore.Meter.Poly s n) (ha : ATSPCore.Meter.Poly s a)
  (hb : ATSPCore.Meter.Poly s b) : ATSPCore.Meter.Poly s fun x => ATSPCore.Circuit.guessCost (n x) (a x) (b x)
ATSPCore.Meter.Poly.guess_poly :
  ∃ e, ∀ (n a b N : ℕ), n ≤ N → a ≤ N → b ≤ N → ATSPCore.Circuit.guessCost n a b ≤ (N + 2) ^ e
ATSPCore.Circuit.guess_obstructions {V : Type} [DecidableEq V] {a : ℕ} (w : V → V → ℤ) (g : ATSPCore.Typed.Guess V a)
  {l : List V} (full : ∀ (v : V), v ∈ l) :
  ATSPCore.Obstructions (ATSPCore.Typed.Consistent w g) (ATSPCore.Circuit.guessIn w l g)
ATSPCore.Circuit.guess_card {V : Type} [DecidableEq V] {a : ℕ} (w : V → V → ℤ) (g : ATSPCore.Typed.Guess V a)
  {l : List V} (full : ∀ (v : V), v ∈ l) (S : Finset V) : (ATSPCore.Circuit.guessIn w l g S).card ≤ a + 1
ATSPCore.Circuit.guess_recognition {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] {a : ℕ} (g : ATSPCore.Typed.Guess V a) (b : ℕ) :
  have n := Fintype.card V;
  have h := ATSPCore.Circuit.gOracleCost n (ATSPCore.Circuit.guessCost n a b);
  have c := ATSPCore.Circuit.guessNet V I b a;
  c.ops.length ≤ h ∧
    ∀ (o : ATSPCore.Emit.Order V) (A : ATSPCore.Circuit.Instance V I b) (m : ℕ),
      have z := ATSPCore.Circuit.traverse o c (ATSPCore.Circuit.guessFields A g) (min m n) fun x => true;
      ATSPCore.Circuit.AnswerOf (ATSPCore.Typed.Consistent A.w g) m z.value ∧
        z.ticks ≤ ATSPCore.Circuit.time n h (a - 1) (min m n) ∧ z.peak ≤ ATSPCore.Circuit.live n h (min m n)
ATSPCore.Circuit.guess_agrees {V : Type} [Fintype V] {a : ℕ} (w : V → V → ℤ) (g : ATSPCore.Typed.Guess V a) (m : ℕ)
  {z : Option (ATSPCore.Circuit.Mask V)} (h : ATSPCore.Circuit.AnswerOf (ATSPCore.Typed.Consistent w g) m z) :
  (z = none ↔ ATSPCore.search (ATSPCore.Typed.conflict w g) m Finset.univ = none) ∧
    ∀ (u : ATSPCore.Circuit.Mask V),
      z = some u → ∃ S, u = ATSPCore.Circuit.vector S ∧ ATSPCore.Typed.Core w a S ∧ Fintype.card V ≤ S.card + m
ATSPCore.Circuit.cell_guess {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] (b a : ℕ) :
  have n := Fintype.card V;
  have h := ATSPCore.Circuit.gOracleCost n (ATSPCore.Circuit.guessCost n a b);
  have c := ATSPCore.Circuit.guessNet V I b a;
  c.ops.length ≤ h ∧
    ∀ (o : ATSPCore.Emit.Order V) (m : ℕ),
      have d := min m n;
      (ATSPCore.Cells.searchCmd o c d).size ≤ (d + 1) * (2 * h + 24 * n + 43) + 2 * n + 4 ∧
        (ATSPCore.Cells.work (ATSPCore.Cells.searchCmd o c d)).card ≤ h + n + 2 + (d + 1) * (5 * n + 4) ∧
          ∀ (A : ATSPCore.Circuit.Instance V I b) (g : ATSPCore.Typed.Guess V a)
            (s :
              ATSPCore.Cells.Store
                (ATSPCore.Cells.Slot (ATSPCore.Circuit.Address V I b ⊕ ATSPCore.Circuit.GuessSlot V a) V)),
            s ATSPCore.Cells.Slot.zero = false →
              (∀ (i : ATSPCore.Circuit.Address V I b ⊕ ATSPCore.Circuit.GuessSlot V a),
                  s (ATSPCore.Cells.Slot.input i) = ATSPCore.Circuit.guessFields A g i) →
                ∃ s' u,
                  ATSPCore.Cells.Runs (ATSPCore.Cells.searchCmd o c d) s s' u ∧
                    (ATSPCore.Cells.answer s' = none ↔
                        ATSPCore.search (ATSPCore.Typed.conflict A.w g) m Finset.univ = none) ∧
                      (∀ (v : ATSPCore.Circuit.Mask V),
                          ATSPCore.Cells.answer s' = some v →
                            ∃ S,
                              v = ATSPCore.Circuit.vector S ∧
                                ATSPCore.Typed.Core A.w a S ∧ Fintype.card V ≤ S.card + m) ∧
                        u ≤ (7 * n + 7) * ATSPCore.Circuit.time n h (a - 1) d + n + 1
inductive ATSPCore.Cells.GuessAux : Type → ℕ → Type
number of parameters: 2
constructors:
ATSPCore.Cells.GuessAux.waitAnchor : {V : Type} → {a : ℕ} → V → ATSPCore.Cells.GuessAux V a
ATSPCore.Cells.GuessAux.seenAnchor : {V : Type} → {a : ℕ} → ATSPCore.Cells.GuessAux V a
ATSPCore.Cells.GuessAux.goAnchor : {V : Type} → {a : ℕ} → ATSPCore.Cells.GuessAux V a
ATSPCore.Cells.GuessAux.waitSecond : {V : Type} → {a : ℕ} → V → ATSPCore.Cells.GuessAux V a
ATSPCore.Cells.GuessAux.seenSecond : {V : Type} → {a : ℕ} → ATSPCore.Cells.GuessAux V a
ATSPCore.Cells.GuessAux.goSecond : {V : Type} → {a : ℕ} → ATSPCore.Cells.GuessAux V a
ATSPCore.Cells.GuessAux.waitReps : {V : Type} → {a : ℕ} → Fin a → Option (V × V) → ATSPCore.Cells.GuessAux V a
ATSPCore.Cells.GuessAux.seenReps : {V : Type} → {a : ℕ} → Fin a → ATSPCore.Cells.GuessAux V a
ATSPCore.Cells.GuessAux.goReps : {V : Type} → {a : ℕ} → Fin a → ATSPCore.Cells.GuessAux V a
ATSPCore.Cells.GuessAux.hit : {V : Type} → {a : ℕ} → ATSPCore.Cells.GuessAux V a
@[reducible] def ATSPCore.Cells.GCell : Type → Type → ℕ → ℕ → Type :=
fun V I b a =>
  ATSPCore.Cells.Slot (ATSPCore.Circuit.Address V I b ⊕ ATSPCore.Circuit.GuessSlot V a) V ⊕ ATSPCore.Cells.GuessAux V a
def ATSPCore.Cells.levelTime : ℕ → ℕ → ℕ :=
fun r t => (r + 1) * (t + 5 * r + 5) + 2 * r + 3
def ATSPCore.Cells.searchTime : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun n a b m =>
  (7 * n + 7) *
        ATSPCore.Circuit.time n (ATSPCore.Circuit.gOracleCost n (ATSPCore.Circuit.guessCost n a b)) (a - 1) (min m n) +
      n +
    3
def ATSPCore.Cells.typesTime : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
fun n a b m x => Nat.brecOn x (ATSPCore.Cells.typesTime._f n a b m)
def ATSPCore.Cells.guessTime : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun n a b m => ATSPCore.Cells.levelTime n (ATSPCore.Cells.levelTime n (ATSPCore.Cells.typesTime n a b m a))
def ATSPCore.Cells.guessSearchCode : ℕ → ℕ → ℕ :=
fun n g => (n + 1) * (2 * g + 24 * n + 43) + 2 * n + 6
def ATSPCore.Cells.typesCode : ℕ → ℕ → ℕ → ℕ :=
fun n g x => Nat.brecOn x (ATSPCore.Cells.typesCode._f n g)
def ATSPCore.Cells.guessCmdCode : ℕ → ℕ → ℕ → ℕ :=
fun n g a => ATSPCore.Cells.typesCode n g a + 24 * n + 46
def ATSPCore.Cells.guessCells : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun n g d a => g + n + 2 + (d + 1) * (5 * n + 4) + (2 * n + a * (n * n + 1)) + 2 * a + 5
def ATSPCore.Cells.Matches : (V I : Type) →
  (b a : ℕ) → ATSPCore.Cells.Store (ATSPCore.Cells.GCell V I b a) → ℕ → ATSPCore.Typed.Guess V a → Prop :=
fun V I b a s k g =>
  (∀ (v : V),
      s (ATSPCore.Cells.anchorCell V I b a v) = ATSPCore.Circuit.guessBits g (ATSPCore.Circuit.GuessSlot.anchor v)) ∧
    (∀ (v : V),
        s (ATSPCore.Cells.secondCell V I b a v) = ATSPCore.Circuit.guessBits g (ATSPCore.Circuit.GuessSlot.second v)) ∧
      ∀ (j : Fin a),
        k ≤ ↑j →
          ∀ (t : Option (V × V)),
            s (ATSPCore.Cells.repCell V I b a j t) = ATSPCore.Circuit.guessBits g (ATSPCore.Circuit.GuessSlot.reps j t)
def ATSPCore.Cells.Rejected : {V I : Type} →
  [Fintype V] → {b : ℕ} → ATSPCore.Circuit.Instance V I b → (a : ℕ) → ℕ → ATSPCore.Typed.Guess V a → Prop :=
fun {V I} [Fintype V] {b} A a m g => ATSPCore.search (ATSPCore.Typed.conflict A.w g) m Finset.univ = none
structure ATSPCore.Cells.GuessFound (V I : Type) [Fintype V] (b a m : ℕ) (A : ATSPCore.Circuit.Instance V I b)
  (S : Finset V) (s : ATSPCore.Cells.Store (ATSPCore.Cells.GCell V I b a)) : Prop
number of parameters: 9
fields:
  ATSPCore.Cells.GuessFound.found : s (Sum.inl ATSPCore.Cells.Slot.found) = true
  ATSPCore.Cells.GuessFound.result : ∀ (v : V), s (Sum.inl (ATSPCore.Cells.Slot.result v)) = ATSPCore.Circuit.vector S v
  ATSPCore.Cells.GuessFound.core : ATSPCore.Typed.Core A.w a S
  ATSPCore.Cells.GuessFound.size : Fintype.card V ≤ S.card + m
constructor:
  ATSPCore.Cells.GuessFound.mk {V I : Type} [Fintype V] {b a m : ℕ} {A : ATSPCore.Circuit.Instance V I b} {S : Finset V}
    {s : ATSPCore.Cells.Store (ATSPCore.Cells.GCell V I b a)} (found : s (Sum.inl ATSPCore.Cells.Slot.found) = true)
    (result : ∀ (v : V), s (Sum.inl (ATSPCore.Cells.Slot.result v)) = ATSPCore.Circuit.vector S v)
    (core : ATSPCore.Typed.Core A.w a S) (size : Fintype.card V ≤ S.card + m) :
    ATSPCore.Cells.GuessFound V I b a m A S s
def ATSPCore.Cells.Written : (V I : Type) → (b a : ℕ) → ℕ → ATSPCore.Cells.GCell V I b a → Prop :=
fun V I b a k x =>
  match x with
  | Sum.inl ATSPCore.Cells.Slot.zero => False
  | Sum.inl (ATSPCore.Cells.Slot.input (Sum.inl val)) => False
  | Sum.inl (ATSPCore.Cells.Slot.input (Sum.inr (ATSPCore.Circuit.GuessSlot.anchor v))) => False
  | Sum.inl (ATSPCore.Cells.Slot.input (Sum.inr (ATSPCore.Circuit.GuessSlot.second v))) => False
  | Sum.inl (ATSPCore.Cells.Slot.input (Sum.inr (ATSPCore.Circuit.GuessSlot.reps i t))) => ↑i < k
  | Sum.inl val => True
  | Sum.inr (ATSPCore.Cells.GuessAux.waitReps i t) => ↑i < k
  | Sum.inr (ATSPCore.Cells.GuessAux.seenReps i) => ↑i < k
  | Sum.inr (ATSPCore.Cells.GuessAux.goReps i) => ↑i < k
  | Sum.inr ATSPCore.Cells.GuessAux.hit => True
  | x => False
inductive ATSPCore.Cells.GuessFixed : (V I : Type) → (b a : ℕ) → ℕ → ATSPCore.Cells.GCell V I b a → Prop
number of parameters: 5
constructors:
ATSPCore.Cells.GuessFixed.anchor : ∀ {V I : Type} {b a k : ℕ} (v : V),
  ATSPCore.Cells.GuessFixed V I b a k (ATSPCore.Cells.anchorCell V I b a v)
ATSPCore.Cells.GuessFixed.second : ∀ {V I : Type} {b a k : ℕ} (v : V),
  k ≤ a → ATSPCore.Cells.GuessFixed V I b a k (ATSPCore.Cells.secondCell V I b a v)
ATSPCore.Cells.GuessFixed.reps : ∀ {V I : Type} {b a k : ℕ} (j : Fin a) (t : Option (V × V)),
  k ≤ ↑j → ATSPCore.Cells.GuessFixed V I b a k (ATSPCore.Cells.repCell V I b a j t)
ATSPCore.Cells.Level.rest_subset {A α : Type} [DecidableEq A] (L : ATSPCore.Cells.Level A α) (l : List α) :
  L.rest l ⊆ L.cells l
ATSPCore.Cells.Level.wrap_sim {A α : Type} [DecidableEq A] [DecidableEq α] (L : ATSPCore.Cells.Level A α) (hit : A)
  (body : ATSPCore.Cells.Cmd A) (l : List α) (ap : L.Apart hit body l) (k : ℕ) (hk : l.length ≤ k) {Keep : A → Prop}
  (hkeep : ∀ (z : A), Keep z → z ∉ L.cells l ∧ z ∉ body.writes ∧ z ≠ hit) {Base : ATSPCore.Cells.Store A → Prop}
  (hbase :
    ∀ (s s' : ATSPCore.Cells.Store A), (∀ z ∉ L.cells l, z ∉ body.writes → z ≠ hit → s' z = s z) → Base s → Base s')
  {Q : α → Prop} {W : ATSPCore.Cells.Store A → Prop} {T : ℕ}
  (hW : ∀ (s s' : ATSPCore.Cells.Store A), (∀ z ∉ L.rest l, s' z = s z) → W s → W s') {s : ATSPCore.Cells.Store A}
  (hRs : Base s) (hhit : s hit = false)
  (hbody :
    ∀ x ∈ l,
      ∀ (s₁ : ATSPCore.Cells.Store A),
        Base s₁ →
          (∀ (z : A), Keep z → s₁ z = s z) →
            s₁ hit = false →
              (∀ y ∈ l, s₁ (L.cur y) = decide (y = x)) →
                ∃ s' t, ATSPCore.Cells.Runs body s₁ s' t ∧ (s' hit = true ∨ Q x) ∧ (s' hit = true → W s') ∧ t ≤ T) :
  ∃ s' u,
    ATSPCore.Cells.Runs (L.run k l hit body) s s' u ∧
      (s' hit = true ∨ ∀ x ∈ l, Q x) ∧
        (s' hit = true → W s') ∧
          (∀ z ∉ L.cells l, z ∉ body.writes → z ≠ hit → s' z = s z) ∧
            Base s' ∧ (∀ (z : A), Keep z → s' z = s z) ∧ u ≤ (l.length + 1) * (T + 5 * l.length + 5) + 2 * l.length + 3
'ATSPCore.Cells.Level.rest_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Level.wrap_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
ATSPCore.Cells.Written.mono {V I : Type} {b a k k' : ℕ} (h : k ≤ k') (z : ATSPCore.Cells.GCell V I b a) :
  ATSPCore.Cells.Written V I b a k z → ATSPCore.Cells.Written V I b a k' z
ATSPCore.Cells.written_not_data {V I : Type} {b a k : ℕ} {z : ATSPCore.Cells.GCell V I b a}
  (h : ATSPCore.Cells.Written V I b a k z) : ¬ATSPCore.Cells.GuessData V I b a z
ATSPCore.Cells.hit_not {V I : Type} {b a : ℕ} {z : ATSPCore.Cells.GCell V I b a}
  (e : z = ATSPCore.Cells.hitCell V I b a) : ¬ATSPCore.Cells.GuessData V I b a z ∧ ¬ATSPCore.Cells.AnswerCell V I b a z
ATSPCore.Cells.GuessFixed.not_hit {V I : Type} {b a k : ℕ} {z : ATSPCore.Cells.GCell V I b a}
  (h : ATSPCore.Cells.GuessFixed V I b a k z) : z ≠ ATSPCore.Cells.hitCell V I b a
ATSPCore.Cells.GuessFixed.not_written {V I : Type} {b a k k' : ℕ} (hk : k ≤ k') {z : ATSPCore.Cells.GCell V I b a}
  (h : ATSPCore.Cells.GuessFixed V I b a k' z) : ¬ATSPCore.Cells.Written V I b a k z
ATSPCore.Cells.Anchored.not_written {V I : Type} {b a k : ℕ} {z : ATSPCore.Cells.GCell V I b a}
  (h : ATSPCore.Cells.Anchored V I b a z) : ¬ATSPCore.Cells.Written V I b a k z
ATSPCore.Cells.anchor_quiet {V I : Type} {b a : ℕ} {l : List V} {z : ATSPCore.Cells.GCell V I b a}
  (h : z ∈ (ATSPCore.Cells.anchorLevel V I b a).cells l) :
  ¬ATSPCore.Cells.GuessData V I b a z ∧ ¬ATSPCore.Cells.AnswerCell V I b a z ∧ z ≠ ATSPCore.Cells.hitCell V I b a
ATSPCore.Cells.second_quiet {V I : Type} {b a : ℕ} {l : List V} {z : ATSPCore.Cells.GCell V I b a}
  (h : z ∈ (ATSPCore.Cells.secondLevel V I b a).cells l) :
  ¬ATSPCore.Cells.GuessData V I b a z ∧ ¬ATSPCore.Cells.AnswerCell V I b a z ∧ z ≠ ATSPCore.Cells.hitCell V I b a
ATSPCore.Cells.reps_quiet {V I : Type} {b a : ℕ} {i : Fin a} {l : List (Option (V × V))}
  {z : ATSPCore.Cells.GCell V I b a} (h : z ∈ (ATSPCore.Cells.repsLevel V I b a i).cells l) :
  ¬ATSPCore.Cells.GuessData V I b a z ∧ ¬ATSPCore.Cells.AnswerCell V I b a z ∧ z ≠ ATSPCore.Cells.hitCell V I b a
ATSPCore.Cells.GuessLoaded.congr {V I : Type} {b a : ℕ} {A : ATSPCore.Circuit.Instance V I b}
  {s s' : ATSPCore.Cells.Store (ATSPCore.Cells.GCell V I b a)}
  (h : ∀ (z : ATSPCore.Cells.GCell V I b a), ATSPCore.Cells.GuessData V I b a z → s' z = s z)
  (hl : ATSPCore.Cells.GuessLoaded V I b a A s) : ATSPCore.Cells.GuessLoaded V I b a A s'
ATSPCore.Cells.searchInto {V I : Type} [Fintype V] {b a : ℕ} (o : ATSPCore.Emit.Order V)
  (c : ATSPCore.Circuit.Net ((ATSPCore.Circuit.Address V I b ⊕ ATSPCore.Circuit.GuessSlot V a) ⊕ V) V) (d : ℕ) :
  ATSPCore.Cells.Cmd.Into (ATSPCore.Cells.Scratch (d + 1)) (ATSPCore.Cells.searchCmd o c d)
ATSPCore.Cells.search_written {V I : Type} {b a : ℕ} (k d : ℕ)
  (z' : ATSPCore.Cells.Slot (ATSPCore.Circuit.Address V I b ⊕ ATSPCore.Circuit.GuessSlot V a) V) :
  ATSPCore.Cells.Scratch d z' → ATSPCore.Cells.Written V I b a k (Sum.inl z')
ATSPCore.Cells.guessSearchAt_writes {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m : ℕ) {z : ATSPCore.Cells.GCell V I b a}
  (hz : z ∈ (ATSPCore.Cells.guessSearchAt V I b a o m).writes) : ATSPCore.Cells.Written V I b a 0 z
ATSPCore.Cells.typeLevels_writes {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m k : ℕ) (hk : k ≤ a)
  (z : ATSPCore.Cells.GCell V I b a) :
  z ∈ (ATSPCore.Cells.typeLevels V I b a o m k hk).writes → ATSPCore.Cells.Written V I b a k z
ATSPCore.Cells.secondRun_writes {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m : ℕ) {z : ATSPCore.Cells.GCell V I b a}
  (hz : z ∈ (ATSPCore.Cells.secondRun V I b a o m).writes) :
  z ∈ (ATSPCore.Cells.secondLevel V I b a).cells (ATSPCore.Emit.Enum.items V) ∨ ATSPCore.Cells.Written V I b a a z
ATSPCore.Cells.guessSearchCmd_writes {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m : ℕ) {z : ATSPCore.Cells.GCell V I b a}
  (hz : z ∈ (ATSPCore.Cells.guessSearchCmd V I b a o m).writes) :
  z ∈ (ATSPCore.Cells.anchorLevel V I b a).cells (ATSPCore.Emit.Enum.items V) ∨
    z ∈ (ATSPCore.Cells.secondLevel V I b a).cells (ATSPCore.Emit.Enum.items V) ∨ ATSPCore.Cells.Written V I b a a z
ATSPCore.Cells.typeLevels_dataFree {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m k : ℕ) (hk : k ≤ a)
  {z : ATSPCore.Cells.GCell V I b a} (hz : z ∈ (ATSPCore.Cells.typeLevels V I b a o m k hk).writes) :
  ¬ATSPCore.Cells.GuessData V I b a z
ATSPCore.Cells.secondRun_dataFree {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m : ℕ) {z : ATSPCore.Cells.GCell V I b a}
  (hz : z ∈ (ATSPCore.Cells.secondRun V I b a o m).writes) : ¬ATSPCore.Cells.GuessData V I b a z
ATSPCore.Cells.guessSearchCmd_dataFree {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V]
  [ATSPCore.Emit.Enum I] [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m : ℕ)
  {z : ATSPCore.Cells.GCell V I b a} (hz : z ∈ (ATSPCore.Cells.guessSearchCmd V I b a o m).writes) :
  ¬ATSPCore.Cells.GuessData V I b a z
ATSPCore.Cells.repsLevel_fixed {V I : Type} [Fintype V] [ATSPCore.Emit.Enum V] {b a : ℕ} {i : Fin a}
  {z : ATSPCore.Cells.GCell V I b a} (h : ATSPCore.Cells.GuessFixed V I b a (↑i + 1) z) :
  z ∉ (ATSPCore.Cells.repsLevel V I b a i).cells (ATSPCore.Emit.Enum.items (Option (V × V)))
ATSPCore.Cells.secondLevel_anchored {V I : Type} [Fintype V] [ATSPCore.Emit.Enum V] {b a : ℕ}
  {z : ATSPCore.Cells.GCell V I b a} (h : ATSPCore.Cells.Anchored V I b a z) :
  z ∉ (ATSPCore.Cells.secondLevel V I b a).cells (ATSPCore.Emit.Enum.items V)
ATSPCore.Cells.repsLevel_body {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m : ℕ) (i : Fin a)
  {z : ATSPCore.Cells.GCell V I b a} (hz : z ∈ (ATSPCore.Cells.typeLevels V I b a o m ↑i ⋯).writes)
  (t : Option (V × V)) :
  z ≠ Sum.inr (ATSPCore.Cells.GuessAux.waitReps i t) ∧
    z ≠ ATSPCore.Cells.repCell V I b a i t ∧
      z ≠ Sum.inr (ATSPCore.Cells.GuessAux.seenReps i) ∧ z ≠ Sum.inr (ATSPCore.Cells.GuessAux.goReps i)
ATSPCore.Cells.secondLevel_body {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m : ℕ) {z : ATSPCore.Cells.GCell V I b a}
  (hz : z ∈ (ATSPCore.Cells.typeLevels V I b a o m a ⋯).writes) (v : V) :
  z ≠ Sum.inr (ATSPCore.Cells.GuessAux.waitSecond v) ∧
    z ≠ ATSPCore.Cells.secondCell V I b a v ∧
      z ≠ Sum.inr ATSPCore.Cells.GuessAux.seenSecond ∧ z ≠ Sum.inr ATSPCore.Cells.GuessAux.goSecond
ATSPCore.Cells.anchorLevel_body {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m : ℕ) {z : ATSPCore.Cells.GCell V I b a}
  (hz : z ∈ (ATSPCore.Cells.secondRun V I b a o m).writes) (v : V) :
  z ≠ Sum.inr (ATSPCore.Cells.GuessAux.waitAnchor v) ∧
    z ≠ ATSPCore.Cells.anchorCell V I b a v ∧
      z ≠ Sum.inr ATSPCore.Cells.GuessAux.seenAnchor ∧ z ≠ Sum.inr ATSPCore.Cells.GuessAux.goAnchor
ATSPCore.Cells.repsLevel_apart {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m : ℕ) (i : Fin a) :
  (ATSPCore.Cells.repsLevel V I b a i).Apart (ATSPCore.Cells.hitCell V I b a)
    (ATSPCore.Cells.typeLevels V I b a o m ↑i ⋯) (ATSPCore.Emit.Enum.items (Option (V × V)))
ATSPCore.Cells.secondLevel_apart {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m : ℕ) :
  (ATSPCore.Cells.secondLevel V I b a).Apart (ATSPCore.Cells.hitCell V I b a)
    (ATSPCore.Cells.typeLevels V I b a o m a ⋯) (ATSPCore.Emit.Enum.items V)
ATSPCore.Cells.anchorLevel_apart {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m : ℕ) :
  (ATSPCore.Cells.anchorLevel V I b a).Apart (ATSPCore.Cells.hitCell V I b a) (ATSPCore.Cells.secondRun V I b a o m)
    (ATSPCore.Emit.Enum.items V)
ATSPCore.Cells.answer_not_cells {V I : Type} {b a : ℕ} {α : Type}
  {L : ATSPCore.Cells.Level (ATSPCore.Cells.GCell V I b a) α} {l : List α} {z : ATSPCore.Cells.GCell V I b a}
  (hc : ∀ z ∈ L.cells l, ¬ATSPCore.Cells.AnswerCell V I b a z) (hz : ATSPCore.Cells.AnswerCell V I b a z) :
  z ∉ L.cells l
ATSPCore.Cells.GuessFound.congr {V I : Type} [Fintype V] {b a : ℕ} {A : ATSPCore.Circuit.Instance V I b} {m : ℕ}
  {S : Finset V} {s s' : ATSPCore.Cells.Store (ATSPCore.Cells.GCell V I b a)}
  (h : ∀ (z : ATSPCore.Cells.GCell V I b a), ATSPCore.Cells.AnswerCell V I b a z → s' z = s z)
  (hf : ATSPCore.Cells.GuessFound V I b a m A S s) : ATSPCore.Cells.GuessFound V I b a m A S s'
ATSPCore.Cells.answer_of_found {V X : Type} {s : ATSPCore.Cells.Store (ATSPCore.Cells.Slot X V)}
  (h : s ATSPCore.Cells.Slot.found = true) : ATSPCore.Cells.answer s = some fun v => s (ATSPCore.Cells.Slot.result v)
ATSPCore.Cells.answer_of_clear {V X : Type} {s : ATSPCore.Cells.Store (ATSPCore.Cells.Slot X V)}
  (h : s ATSPCore.Cells.Slot.found = false) : ATSPCore.Cells.answer s = none
ATSPCore.Cells.bits_true {p : Prop} {inst : Decidable p} (h : p) : decide p = true
ATSPCore.Cells.bits_of_true {p : Prop} {inst : Decidable p} (h : decide p = true) : p
ATSPCore.Cells.decide_of_eq {p q : Prop} {ip : Decidable p} {iq : Decidable q} (h : decide p = decide q) (hp : p) : q
ATSPCore.Cells.withRep_self {V : Type} {a : ℕ} (g : ATSPCore.Typed.Guess V a) (k : Fin a) :
  ATSPCore.Cells.withRep g k (g.2.2 k) = g
ATSPCore.Cells.withSecond_self {V : Type} {a : ℕ} (g : ATSPCore.Typed.Guess V a) {x : V} (h : x = g.2.1) :
  ATSPCore.Cells.withSecond g x = g
ATSPCore.Cells.withRep_ne {V : Type} {a : ℕ} (g : ATSPCore.Typed.Guess V a) (k : Fin a) (x : Option (V × V)) {j : Fin a}
  (h : j ≠ k) : (ATSPCore.Cells.withRep g k x).2.2 j = g.2.2 j
ATSPCore.Cells.reps_withRep {V : Type} {a : ℕ} (g : ATSPCore.Typed.Guess V a) (k : Fin a) (x : Option (V × V)) :
  (ATSPCore.Cells.withRep g k x).2.2 k = x
ATSPCore.Cells.guessBits_anchor_withRep {V : Type} {a : ℕ} (g : ATSPCore.Typed.Guess V a) (k : Fin a)
  (x : Option (V × V)) (v : V) :
  ATSPCore.Circuit.guessBits (ATSPCore.Cells.withRep g k x) (ATSPCore.Circuit.GuessSlot.anchor v) =
    ATSPCore.Circuit.guessBits g (ATSPCore.Circuit.GuessSlot.anchor v)
ATSPCore.Cells.guessBits_second_withRep {V : Type} {a : ℕ} (g : ATSPCore.Typed.Guess V a) (k : Fin a)
  (x : Option (V × V)) (v : V) :
  ATSPCore.Circuit.guessBits (ATSPCore.Cells.withRep g k x) (ATSPCore.Circuit.GuessSlot.second v) =
    ATSPCore.Circuit.guessBits g (ATSPCore.Circuit.GuessSlot.second v)
ATSPCore.Cells.guessBits_anchor_withSecond {V : Type} {a : ℕ} (g : ATSPCore.Typed.Guess V a) (x v : V) :
  ATSPCore.Circuit.guessBits (ATSPCore.Cells.withSecond g x) (ATSPCore.Circuit.GuessSlot.anchor v) =
    ATSPCore.Circuit.guessBits g (ATSPCore.Circuit.GuessSlot.anchor v)
ATSPCore.Cells.guessBits_withRep_ne {V : Type} {a : ℕ} (g : ATSPCore.Typed.Guess V a) (k : Fin a) (x : Option (V × V))
  {j : Fin a} (h : j ≠ k) (t : Option (V × V)) :
  ATSPCore.Circuit.guessBits (ATSPCore.Cells.withRep g k x) (ATSPCore.Circuit.GuessSlot.reps j t) =
    ATSPCore.Circuit.guessBits g (ATSPCore.Circuit.GuessSlot.reps j t)
ATSPCore.Cells.decide_repBits {V : Type} [DecidableEq V] {a : ℕ} (g : ATSPCore.Typed.Guess V a) (j : Fin a)
  (x t : Option (V × V)) (h : g.2.2 j = x) :
  decide (t = x) = ATSPCore.Circuit.guessBits g (ATSPCore.Circuit.GuessSlot.reps j t)
ATSPCore.Cells.decide_anchorBits {V : Type} [DecidableEq V] {a : ℕ} (g : ATSPCore.Typed.Guess V a) (c v : V)
  (h : g.1 = c) : decide (v = c) = ATSPCore.Circuit.guessBits g (ATSPCore.Circuit.GuessSlot.anchor v)
ATSPCore.Cells.decide_secondBits {V : Type} [DecidableEq V] {a : ℕ} (g : ATSPCore.Typed.Guess V a) (x v : V)
  (h : g.2.1 = x) : decide (v = x) = ATSPCore.Circuit.guessBits g (ATSPCore.Circuit.GuessSlot.second v)
ATSPCore.Cells.anchor_of_bits {V : Type} {a : ℕ} {g g' : ATSPCore.Typed.Guess V a}
  (h :
    ATSPCore.Circuit.guessBits g (ATSPCore.Circuit.GuessSlot.anchor g.1) =
      ATSPCore.Circuit.guessBits g' (ATSPCore.Circuit.GuessSlot.anchor g.1)) :
  g'.1 = g.1
ATSPCore.Cells.second_of_bits {V : Type} {a : ℕ} {g g' : ATSPCore.Typed.Guess V a}
  (h :
    ATSPCore.Circuit.guessBits g (ATSPCore.Circuit.GuessSlot.second g.2.1) =
      ATSPCore.Circuit.guessBits g' (ATSPCore.Circuit.GuessSlot.second g.2.1)) :
  g'.2.1 = g.2.1
ATSPCore.Cells.reps_of_bits {V : Type} {a : ℕ} {g g' : ATSPCore.Typed.Guess V a} {j : Fin a}
  (h :
    ATSPCore.Circuit.guessBits g (ATSPCore.Circuit.GuessSlot.reps j (g.2.2 j)) =
      ATSPCore.Circuit.guessBits g' (ATSPCore.Circuit.GuessSlot.reps j (g.2.2 j))) :
  g'.2.2 j = g.2.2 j
ATSPCore.Cells.Matches.ext {V I : Type} {b a : ℕ} {s : ATSPCore.Cells.Store (ATSPCore.Cells.GCell V I b a)}
  {g g' : ATSPCore.Typed.Guess V a} (h : ATSPCore.Cells.Matches V I b a s 0 g)
  (h' : ATSPCore.Cells.Matches V I b a s 0 g') : g = g'
ATSPCore.Cells.Matches.put {V I : Type} [DecidableEq V] {b a : ℕ}
  {s s₁ : ATSPCore.Cells.Store (ATSPCore.Cells.GCell V I b a)} {k : Fin a} (hk : ↑k + 1 ≤ a) {x : Option (V × V)}
  {g : ATSPCore.Typed.Guess V a} (h : ATSPCore.Cells.Matches V I b a s (↑k + 1) g)
  (keep : ∀ (z : ATSPCore.Cells.GCell V I b a), ATSPCore.Cells.GuessFixed V I b a (↑k + 1) z → s₁ z = s z)
  (cur : ∀ (t : Option (V × V)), s₁ (ATSPCore.Cells.repCell V I b a k t) = decide (t = x)) :
  ATSPCore.Cells.Matches V I b a s₁ (↑k) (ATSPCore.Cells.withRep g k x)
ATSPCore.Cells.Matches.second {V I : Type} [DecidableEq V] {b a : ℕ}
  {s s₁ : ATSPCore.Cells.Store (ATSPCore.Cells.GCell V I b a)} {x : V} {g : ATSPCore.Typed.Guess V a}
  (keep : ∀ (z : ATSPCore.Cells.GCell V I b a), ATSPCore.Cells.Anchored V I b a z → s₁ z = s z)
  (hga :
    ∀ (v : V),
      s (ATSPCore.Cells.anchorCell V I b a v) = ATSPCore.Circuit.guessBits g (ATSPCore.Circuit.GuessSlot.anchor v))
  (cur : ∀ (v : V), s₁ (ATSPCore.Cells.secondCell V I b a v) = decide (v = x)) :
  ATSPCore.Cells.Matches V I b a s₁ a (ATSPCore.Cells.withSecond g x)
ATSPCore.Cells.Matches.anchored {V I : Type} [DecidableEq V] {b a : ℕ}
  {s : ATSPCore.Cells.Store (ATSPCore.Cells.GCell V I b a)} {c : V}
  (cur : ∀ (v : V), s (ATSPCore.Cells.anchorCell V I b a v) = decide (v = c)) :
  ∃ g,
    ∀ (v : V),
      s (ATSPCore.Cells.anchorCell V I b a v) = ATSPCore.Circuit.guessBits g (ATSPCore.Circuit.GuessSlot.anchor v)
ATSPCore.Cells.guessSearchAt_sim {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (A : ATSPCore.Circuit.Instance V I b) (m : ℕ)
  (g : ATSPCore.Typed.Guess V a) (s : ATSPCore.Cells.Store (ATSPCore.Cells.GCell V I b a))
  (hl : ATSPCore.Cells.GuessLoaded V I b a A s) (hh : s (ATSPCore.Cells.hitCell V I b a) = false)
  (hm : ATSPCore.Cells.Matches V I b a s 0 g) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Cells.guessSearchAt V I b a o m) s s' t ∧
      (s' (ATSPCore.Cells.hitCell V I b a) = true ∨ ATSPCore.Cells.Rejected A a m g) ∧
        (s' (ATSPCore.Cells.hitCell V I b a) = true → ∃ S, ATSPCore.Cells.GuessFound V I b a m A S s') ∧
          t ≤ ATSPCore.Cells.searchTime (Fintype.card V) a b m
ATSPCore.Cells.typeLevels_sim {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (A : ATSPCore.Circuit.Instance V I b) (m k : ℕ)
  (hk : k ≤ a) (s : ATSPCore.Cells.Store (ATSPCore.Cells.GCell V I b a)) :
  ATSPCore.Cells.GuessLoaded V I b a A s →
    s (ATSPCore.Cells.hitCell V I b a) = false →
      (∃ g, ATSPCore.Cells.Matches V I b a s k g) →
        ∃ s' t,
          ATSPCore.Cells.Runs (ATSPCore.Cells.typeLevels V I b a o m k hk) s s' t ∧
            (s' (ATSPCore.Cells.hitCell V I b a) = true ∨
                ∀ (g : ATSPCore.Typed.Guess V a),
                  ATSPCore.Cells.Matches V I b a s k g → ATSPCore.Cells.Rejected A a m g) ∧
              (s' (ATSPCore.Cells.hitCell V I b a) = true → ∃ S, ATSPCore.Cells.GuessFound V I b a m A S s') ∧
                t ≤ ATSPCore.Cells.typesTime (Fintype.card V) a b m k
ATSPCore.Cells.secondRun_sim {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (A : ATSPCore.Circuit.Instance V I b) (m : ℕ)
  (s : ATSPCore.Cells.Store (ATSPCore.Cells.GCell V I b a)) (hl : ATSPCore.Cells.GuessLoaded V I b a A s)
  (hh : s (ATSPCore.Cells.hitCell V I b a) = false)
  (he :
    ∃ g,
      ∀ (v : V),
        s (ATSPCore.Cells.anchorCell V I b a v) = ATSPCore.Circuit.guessBits g (ATSPCore.Circuit.GuessSlot.anchor v)) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Cells.secondRun V I b a o m) s s' t ∧
      (s' (ATSPCore.Cells.hitCell V I b a) = true ∨
          ∀ (g : ATSPCore.Typed.Guess V a),
            (∀ (v : V),
                s (ATSPCore.Cells.anchorCell V I b a v) =
                  ATSPCore.Circuit.guessBits g (ATSPCore.Circuit.GuessSlot.anchor v)) →
              ATSPCore.Cells.Rejected A a m g) ∧
        (s' (ATSPCore.Cells.hitCell V I b a) = true → ∃ S, ATSPCore.Cells.GuessFound V I b a m A S s') ∧
          t ≤ ATSPCore.Cells.levelTime (Fintype.card V) (ATSPCore.Cells.typesTime (Fintype.card V) a b m a)
ATSPCore.Cells.guessSearchCmd_sim {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (A : ATSPCore.Circuit.Instance V I b) (m : ℕ)
  (s : ATSPCore.Cells.Store (ATSPCore.Cells.GCell V I b a)) (hl : ATSPCore.Cells.GuessLoaded V I b a A s)
  (hh : s (ATSPCore.Cells.hitCell V I b a) = false) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Cells.guessSearchCmd V I b a o m) s s' t ∧
      (s' (ATSPCore.Cells.hitCell V I b a) = true ∨ ∀ (g : ATSPCore.Typed.Guess V a), ATSPCore.Cells.Rejected A a m g) ∧
        (s' (ATSPCore.Cells.hitCell V I b a) = true → ∃ S, ATSPCore.Cells.GuessFound V I b a m A S s') ∧
          t ≤ ATSPCore.Cells.guessTime (Fintype.card V) a b m
ATSPCore.Cells.guessSearchCmd_run {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (A : ATSPCore.Circuit.Instance V I b) (m : ℕ)
  (s : ATSPCore.Cells.Store (ATSPCore.Cells.GCell V I b a)) (hl : ATSPCore.Cells.GuessLoaded V I b a A s)
  (hh : s (ATSPCore.Cells.hitCell V I b a) = false) :
  ∃ s' u,
    ATSPCore.Cells.Runs (ATSPCore.Cells.guessSearchCmd V I b a o m) s s' u ∧
      (s' (ATSPCore.Cells.hitCell V I b a) = false → ATSPCore.Typed.guessSearch A.w a m = none) ∧
        (s' (ATSPCore.Cells.hitCell V I b a) = true → ∃ S, ATSPCore.Cells.GuessFound V I b a m A S s') ∧
          u ≤ ATSPCore.Cells.guessTime (Fintype.card V) a b m
ATSPCore.Cells.guessSearchCmd_decides {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (A : ATSPCore.Circuit.Instance V I b) (m : ℕ)
  (hnm : 2 * a + m < Fintype.card V) (s : ATSPCore.Cells.Store (ATSPCore.Cells.GCell V I b a))
  (hl : ATSPCore.Cells.GuessLoaded V I b a A s) (hh : s (ATSPCore.Cells.hitCell V I b a) = false) :
  ∃ s' u,
    ATSPCore.Cells.Runs (ATSPCore.Cells.guessSearchCmd V I b a o m) s s' u ∧
      (s' (ATSPCore.Cells.hitCell V I b a) = false ↔ ATSPCore.Typed.recognizeCore A.w a m = none) ∧
        (s' (ATSPCore.Cells.hitCell V I b a) = true → ∃ S, ATSPCore.Cells.GuessFound V I b a m A S s') ∧
          u ≤ ATSPCore.Cells.guessTime (Fintype.card V) a b m
ATSPCore.Cells.reps_count {V : Type} [Fintype V] [ATSPCore.Emit.Enum V] :
  (ATSPCore.Emit.Enum.items (Option (V × V))).length = Fintype.card V * Fintype.card V + 1
ATSPCore.Cells.guessSearchAt_size {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m : ℕ) :
  (ATSPCore.Cells.guessSearchAt V I b a o m).size ≤
    ATSPCore.Cells.guessSearchCode (Fintype.card V) (ATSPCore.Cells.guessGates (Fintype.card V) a b)
ATSPCore.Cells.typeLevels_size {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m k : ℕ) (hk : k ≤ a) :
  (ATSPCore.Cells.typeLevels V I b a o m k hk).size ≤
    ATSPCore.Cells.typesCode (Fintype.card V) (ATSPCore.Cells.guessGates (Fintype.card V) a b) k
ATSPCore.Cells.secondRun_size {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m : ℕ) :
  (ATSPCore.Cells.secondRun V I b a o m).size ≤
    ATSPCore.Cells.typesCode (Fintype.card V) (ATSPCore.Cells.guessGates (Fintype.card V) a b) a + 12 * Fintype.card V +
      23
ATSPCore.Cells.guessSearchCmd_size {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m : ℕ) :
  (ATSPCore.Cells.guessSearchCmd V I b a o m).size ≤
    ATSPCore.Cells.guessCmdCode (Fintype.card V) (ATSPCore.Cells.guessGates (Fintype.card V) a b) a
ATSPCore.Cells.anchor_allowed {V I : Type} {b a : ℕ} {l : List V} {g d : ℕ} {z : ATSPCore.Cells.GCell V I b a}
  (h : z ∈ (ATSPCore.Cells.anchorLevel V I b a).cells l) : ATSPCore.Cells.GAllowed V I b a g d z
ATSPCore.Cells.second_allowed {V I : Type} {b a : ℕ} {l : List V} {g d : ℕ} {z : ATSPCore.Cells.GCell V I b a}
  (h : z ∈ (ATSPCore.Cells.secondLevel V I b a).cells l) : ATSPCore.Cells.GAllowed V I b a g d z
ATSPCore.Cells.reps_allowed {V I : Type} {b a : ℕ} {i : Fin a} {l : List (Option (V × V))} {g d : ℕ}
  {z : ATSPCore.Cells.GCell V I b a} (h : z ∈ (ATSPCore.Cells.repsLevel V I b a i).cells l) :
  ATSPCore.Cells.GAllowed V I b a g d z
ATSPCore.Cells.Allowed.mono {X V : Type} {g g' d d' : ℕ} {z : ATSPCore.Cells.Slot X V}
  (h : ATSPCore.Cells.Allowed g d z) (hg : g ≤ g') (hd : d ≤ d') : ATSPCore.Cells.Allowed g' d' z
ATSPCore.Cells.guessSearchAt_uses {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m : ℕ) {g d : ℕ}
  (hg : (ATSPCore.Circuit.guessNet V I b a).ops.length ≤ g) (hd : min m (Fintype.card V) ≤ d) :
  ATSPCore.Cells.Cmd.Uses (ATSPCore.Cells.GAllowed V I b a g d) (ATSPCore.Cells.guessSearchAt V I b a o m)
ATSPCore.Cells.typeLevels_uses {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m : ℕ) {g d : ℕ}
  (hg : (ATSPCore.Circuit.guessNet V I b a).ops.length ≤ g) (hd : min m (Fintype.card V) ≤ d) (k : ℕ) (hk : k ≤ a) :
  ATSPCore.Cells.Cmd.Uses (ATSPCore.Cells.GAllowed V I b a g d) (ATSPCore.Cells.typeLevels V I b a o m k hk)
ATSPCore.Cells.secondRun_uses {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m : ℕ) {g d : ℕ}
  (hg : (ATSPCore.Circuit.guessNet V I b a).ops.length ≤ g) (hd : min m (Fintype.card V) ≤ d) :
  ATSPCore.Cells.Cmd.Uses (ATSPCore.Cells.GAllowed V I b a g d) (ATSPCore.Cells.secondRun V I b a o m)
ATSPCore.Cells.guessSearchCmd_uses {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m : ℕ) {g d : ℕ}
  (hg : (ATSPCore.Circuit.guessNet V I b a).ops.length ≤ g) (hd : min m (Fintype.card V) ≤ d) :
  ATSPCore.Cells.Cmd.Uses (ATSPCore.Cells.GAllowed V I b a g d) (ATSPCore.Cells.guessSearchCmd V I b a o m)
ATSPCore.Cells.mem_gRoom {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I] {b a g d : ℕ}
  {z : ATSPCore.Cells.GCell V I b a} (h : ATSPCore.Cells.GAllowed V I b a g d z)
  (hz :
    ∀ (i : ATSPCore.Circuit.Address V I b ⊕ ATSPCore.Circuit.GuessSlot V a),
      z ≠ Sum.inl (ATSPCore.Cells.Slot.input i)) :
  z ∈ ATSPCore.Cells.gRoom V I b a g d
ATSPCore.Cells.card_auxIndex {V : Type} [Fintype V] {a : ℕ} :
  Fintype.card ((V ⊕ V ⊕ Fin a × Option (V × V)) ⊕ (Fin 4 ⊕ Fin a × Bool) ⊕ Unit) =
    2 * Fintype.card V + a * (Fintype.card V * Fintype.card V + 1) + 2 * a + 5
ATSPCore.Cells.card_gRoom {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I] {b a : ℕ} (g d : ℕ) :
  (ATSPCore.Cells.gRoom V I b a g d).card ≤ ATSPCore.Cells.guessCells (Fintype.card V) g d a
ATSPCore.Cells.guessSearchCmd_room {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m : ℕ) :
  (ATSPCore.Cells.gWork V I b a (ATSPCore.Cells.guessSearchCmd V I b a o m)).card ≤
    ATSPCore.Cells.guessCells (Fintype.card V) (ATSPCore.Cells.guessGates (Fintype.card V) a b) (min m (Fintype.card V))
      a
ATSPCore.Cells.cell_guessSearch {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b a : ℕ} (o : ATSPCore.Emit.Order V) (m : ℕ) :
  have n := Fintype.card V;
  have g := ATSPCore.Circuit.gOracleCost n (ATSPCore.Circuit.guessCost n a b);
  (ATSPCore.Circuit.guessNet V I b a).ops.length ≤ g ∧
    (ATSPCore.Cells.guessSearchCmd V I b a o m).size ≤ ATSPCore.Cells.guessCmdCode n g a ∧
      (ATSPCore.Cells.gWork V I b a (ATSPCore.Cells.guessSearchCmd V I b a o m)).card ≤
          ATSPCore.Cells.guessCells n g (min m n) a ∧
        ∀ (A : ATSPCore.Circuit.Instance V I b) (s : ATSPCore.Cells.Store (ATSPCore.Cells.GCell V I b a)),
          s (Sum.inl ATSPCore.Cells.Slot.zero) = false →
            (∀ (i : ATSPCore.Circuit.Address V I b),
                s (Sum.inl (ATSPCore.Cells.Slot.input (Sum.inl i))) = ATSPCore.Circuit.fields A i) →
              s (ATSPCore.Cells.hitCell V I b a) = false →
                ∃ s' u,
                  ATSPCore.Cells.Runs (ATSPCore.Cells.guessSearchCmd V I b a o m) s s' u ∧
                    (s' (ATSPCore.Cells.hitCell V I b a) = false → ATSPCore.Typed.guessSearch A.w a m = none) ∧
                      (s' (ATSPCore.Cells.hitCell V I b a) = true →
                          ∃ S,
                            s' (Sum.inl ATSPCore.Cells.Slot.found) = true ∧
                              (∀ (v : V), s' (Sum.inl (ATSPCore.Cells.Slot.result v)) = ATSPCore.Circuit.vector S v) ∧
                                ATSPCore.Typed.Core A.w a S ∧ Fintype.card V ≤ S.card + m) ∧
                        u ≤ ATSPCore.Cells.guessTime n a b m
ATSPCore.Cells.nest_mono (r c : ℕ) {k t t' : ℕ} : t ≤ t' → ATSPCore.Cells.nest r c k t ≤ ATSPCore.Cells.nest r c k t'
ATSPCore.Cells.nest_le (r c k t : ℕ) : ATSPCore.Cells.nest r c k t ≤ (r + 1) ^ k * (t + k * c)
ATSPCore.Cells.levelTime_nest (r t : ℕ) : ATSPCore.Cells.levelTime r t ≤ ATSPCore.Cells.nest r (7 * r + 8) 1 t
ATSPCore.Cells.typesTime_nest (n a b m k : ℕ) :
  ATSPCore.Cells.typesTime n a b m k ≤
    ATSPCore.Cells.nest (n * n + 1) (7 * n * n + 15) k (ATSPCore.Cells.searchTime n a b m)
ATSPCore.Cells.guessTime_le (n a b m : ℕ) :
  ATSPCore.Cells.guessTime n a b m ≤
    (n + 1) ^ 2 * (n * n + 2) ^ a * (ATSPCore.Cells.searchTime n a b m + (7 * n * n + 15) * a + 14 * n + 16)
ATSPCore.Cells.count_le (n a : ℕ) (hn : 1 ≤ n) : (n + 1) ^ 2 * (n * n + 2) ^ a ≤ (n + 1) ^ (2 * a + 2)
ATSPCore.Cells.guessTime_closed (n a b m : ℕ) (hn : 1 ≤ n) :
  ATSPCore.Cells.guessTime n a b m ≤
    (n + 1) ^ (2 * a + 2) * (ATSPCore.Cells.searchTime n a b m + (7 * n * n + 15) * a + 14 * n + 16)
ATSPCore.Cells.searchTime_le' (n a b m : ℕ) (ha : 1 ≤ a) :
  ATSPCore.Cells.searchTime n a b m ≤
    (7 * n + 7) *
          ((min m n + 1) * (a + 1) ^ min m n * ATSPCore.Circuit.localTicks n (ATSPCore.Cells.guessGates n a b)) +
        n +
      3
ATSPCore.Cells.guessTime_nodes (n a b m : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) :
  ATSPCore.Cells.guessTime n a b m ≤
    (n + 1) ^ (2 * a + 2) *
      ((7 * n + 7) *
              ((min m n + 1) * (a + 1) ^ min m n * ATSPCore.Circuit.localTicks n (ATSPCore.Cells.guessGates n a b)) +
            (7 * n * n + 15) * a +
          15 * n +
        19)
ATSPCore.Typed.clearS_map {V T : Type} {w : V → V → ℤ} (r : V → T) (U : Finset V) :
  ATSPCore.Typed.ClearS w (fun u u' => r u = r u') U ↔ ATSPCore.Typed.Clear r w U
ATSPCore.Typed.clearS_congr {V : Type} {w : V → V → ℤ} {S S' : V → V → Prop} {U : Finset V}
  (h : ∀ u ∈ U, ∀ u' ∈ U, S u u' ↔ S' u u') : ATSPCore.Typed.ClearS w S U ↔ ATSPCore.Typed.ClearS w S' U
ATSPCore.Typed.candMap_pos {V : Type} {k a : ℕ} {pos : Fin k → V} {ty : Fin k → Fin a} (hinj : Function.Injective pos)
  (i : Fin k) : ATSPCore.Typed.candMap pos ty a (pos i) = ↑(ty i)
ATSPCore.Typed.mem_candSet {V : Type} {k : ℕ} [DecidableEq V] {pos : Fin k → V} {u : V} :
  u ∈ ATSPCore.Typed.candSet pos ↔ ∃ i, pos i = u
ATSPCore.Typed.sameOf_cand {V : Type} {k a : ℕ} (pos : Fin k → V) (ty : Fin k → Fin a) (u u' : V) :
  ATSPCore.Typed.sameOf (fun v t => ∃ i, pos i = v ∧ ty i = t) u u' ↔ ATSPCore.Typed.SameType pos ty u u'
ATSPCore.Typed.clearS_sameOf {V : Type} {w : V → V → ℤ} {k a : ℕ} (pos : Fin k → V) (ty : Fin k → Fin a)
  (U : Finset V) :
  ATSPCore.Typed.ClearS w (ATSPCore.Typed.sameOf fun v t => ∃ i, pos i = v ∧ ty i = t) U ↔
    ATSPCore.Typed.ClearS w (ATSPCore.Typed.SameType pos ty) U
ATSPCore.Typed.card_candSet {V : Type} {k : ℕ} [DecidableEq V] {pos : Fin k → V} (hinj : Function.Injective pos) :
  (ATSPCore.Typed.candSet pos).card = k
ATSPCore.Typed.core_of_cand {V : Type} {w : V → V → ℤ} {k a : ℕ} [DecidableEq V] {pos : Fin k → V} {ty : Fin k → Fin a}
  (hinj : Function.Injective pos)
  (h : ATSPCore.Typed.ClearS w (ATSPCore.Typed.SameType pos ty) (ATSPCore.Typed.candSet pos)) :
  ATSPCore.Typed.Core w a (ATSPCore.Typed.candSet pos)
ATSPCore.Typed.exists_candSet {V : Type} [DecidableEq V] (U : Finset V) :
  ∃ pos, Function.Injective pos ∧ ATSPCore.Typed.candSet pos = U
ATSPCore.Typed.extend_eq {V : Type} {a : ℕ} {U : Finset V} {ρ : ↥U → Fin a} {u : V} (h h' : u ∈ U) :
  ATSPCore.Typed.extend a U ρ u = ↑(ρ ⟨u, h'⟩)
ATSPCore.Typed.cand_of_clear {V : Type} {w : V → V → ℤ} {k a : ℕ} [DecidableEq V] {U : Finset V} {ρ : ↥U → Fin a}
  (hk : U.card = k) (hc : ATSPCore.Typed.Clear (ATSPCore.Typed.extend a U ρ) w U) :
  ∃ pos ty,
    Function.Injective pos ∧
      ATSPCore.Typed.candSet pos = U ∧
        ATSPCore.Typed.ClearS w (ATSPCore.Typed.SameType pos ty) (ATSPCore.Typed.candSet pos)
ATSPCore.Typed.cand_iff {V : Type} {w : V → V → ℤ} {k a : ℕ} [DecidableEq V] :
  (∃ pos ty,
      Function.Injective pos ∧ ATSPCore.Typed.ClearS w (ATSPCore.Typed.SameType pos ty) (ATSPCore.Typed.candSet pos)) ↔
    ∃ U, U.card = k ∧ ATSPCore.Typed.Core w a U
ATSPCore.Typed.smallSearch_none_iff {V : Type} {w : V → V → ℤ} {a : ℕ} [Fintype V] {k : ℕ} :
  ATSPCore.Typed.smallSearch w a k = none ↔ ¬∃ U, U.card = k ∧ ATSPCore.Typed.Core w a U
ATSPCore.Typed.smallSearch_none_iff_cand {V : Type} {w : V → V → ℤ} {a : ℕ} [DecidableEq V] [Fintype V] {k : ℕ} :
  ATSPCore.Typed.smallSearch w a k = none ↔
    ∀ (pos : Fin k → V) (ty : Fin k → Fin a),
      ¬(Function.Injective pos ∧ ATSPCore.Typed.ClearS w (ATSPCore.Typed.SameType pos ty) (ATSPCore.Typed.candSet pos))
ATSPCore.Circuit.noRectS_iff {X V : Type} [DecidableEq V] (σ : X → V → V → Prop) (w : X → V → V → ℤ) (u u' v v' : V)
  (x : X) : ATSPCore.Circuit.noRectS σ w u u' v v' x ↔ ¬ATSPCore.Typed.RectS (w x) (σ x) u u' v v'
ATSPCore.Circuit.noTriS_iff {X V : Type} [DecidableEq V] (σ : X → V → V → Prop) (w : X → V → V → ℤ) (x y z : V)
  (a : X) : ATSPCore.Circuit.noTriS σ w x y z a ↔ ¬ATSPCore.Typed.TriS (w a) (σ a) x y z
ATSPCore.Circuit.members_candSetWire (V I : Type) (b k a : ℕ) [Fintype V] [DecidableEq V]
  (z : ATSPCore.Circuit.Cand V I b k a) :
  ATSPCore.Circuit.members (ATSPCore.Circuit.candSetWire V I b k a) z = ATSPCore.Typed.candSet z.2.1
ATSPCore.Circuit.cand_size (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [DecidableEq V] (b k a : ℕ) :
  (ATSPCore.Circuit.candNet V I b k a).ops.length ≤ ATSPCore.Circuit.candCost (Fintype.card V) k a b
ATSPCore.Circuit.cand_compiled_set {V I : Type} {b k a : ℕ} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V]
  [DecidableEq V] (z : ATSPCore.Circuit.Cand V I b k a) (v : V) :
  (ATSPCore.Circuit.candNet V I b k a).run (ATSPCore.Circuit.candLoad z) (Sum.inl v) = true ↔
    v ∈ ATSPCore.Typed.candSet z.2.1
ATSPCore.Circuit.cand_compiled_distinct {V I : Type} {b k a : ℕ} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V]
  [DecidableEq V] (z : ATSPCore.Circuit.Cand V I b k a) :
  (ATSPCore.Circuit.candNet V I b k a).run (ATSPCore.Circuit.candLoad z) (Sum.inr (Sum.inl ())) = true ↔
    Function.Injective z.2.1
ATSPCore.Circuit.cand_compiled_clear {V I : Type} {b k a : ℕ} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V]
  [DecidableEq V] (z : ATSPCore.Circuit.Cand V I b k a) :
  (ATSPCore.Circuit.candNet V I b k a).run (ATSPCore.Circuit.candLoad z) (Sum.inr (Sum.inr ())) = true ↔
    ATSPCore.Typed.ClearS z.1.w (ATSPCore.Circuit.candSameRel V I b k a z) (ATSPCore.Typed.candSet z.2.1)
ATSPCore.Circuit.cand_compiled_clear' {V I : Type} {b k a : ℕ} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V]
  [DecidableEq V] (A : ATSPCore.Circuit.Instance V I b) (pos : Fin k → V) (ty : Fin k → Fin a) :
  (ATSPCore.Circuit.candNet V I b k a).run (ATSPCore.Circuit.candLoad (A, pos, ty)) (Sum.inr (Sum.inr ())) = true ↔
    ATSPCore.Typed.ClearS A.w (ATSPCore.Typed.SameType pos ty) (ATSPCore.Typed.candSet pos)
ATSPCore.Circuit.cand_run_set {V I : Type} {b k a : ℕ} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [DecidableEq V]
  (z : ATSPCore.Circuit.Cand V I b k a) (v : V) :
  (ATSPCore.Circuit.candNet V I b k a).run (ATSPCore.Circuit.candLoad z) (Sum.inl v) =
    decide (v ∈ ATSPCore.Typed.candSet z.2.1)
ATSPCore.Meter.Poly.same {X : Type} {s n d b : X → ℕ} (hn : ATSPCore.Meter.Poly s n) (hd : ATSPCore.Meter.Poly s d)
  (hb : ATSPCore.Meter.Poly s b) : ATSPCore.Meter.Poly s fun x => ATSPCore.Circuit.sameCost (n x) (d x) (b x)
ATSPCore.Meter.Poly.cand {X : Type} {s n k a b : X → ℕ} (hn : ATSPCore.Meter.Poly s n) (hk : ATSPCore.Meter.Poly s k)
  (ha : ATSPCore.Meter.Poly s a) (hb : ATSPCore.Meter.Poly s b) :
  ATSPCore.Meter.Poly s fun x => ATSPCore.Circuit.candCost (n x) (k x) (a x) (b x)
ATSPCore.Meter.Poly.cand_poly :
  ∃ e, ∀ (n k a b N : ℕ), n ≤ N → k ≤ N → a ≤ N → b ≤ N → ATSPCore.Circuit.candCost n k a b ≤ (N + 2) ^ e
ATSPCore.Cells.smallWritten_plain {V I : Type} {b k a j : ℕ} {z : ATSPCore.Cells.SCell V I b k a}
  (h₁ : ATSPCore.Cells.smallIndex V I b k a z = none) (h₂ : ATSPCore.Cells.SmallPlain V I b k a z) :
  ATSPCore.Cells.SmallWritten V I b k a j z
ATSPCore.Cells.smallWritten_indexed {k : ℕ} {V I : Type} {b a j : ℕ} {i : Fin k} {z : ATSPCore.Cells.SCell V I b k a}
  (h : ATSPCore.Cells.smallIndex V I b k a z = some i) (hj : ↑i < j) : ATSPCore.Cells.SmallWritten V I b k a j z
ATSPCore.Cells.SmallWritten.mono {V I : Type} {b k a j j' : ℕ} (h : j ≤ j') (z : ATSPCore.Cells.SCell V I b k a) :
  ATSPCore.Cells.SmallWritten V I b k a j z → ATSPCore.Cells.SmallWritten V I b k a j' z
ATSPCore.Cells.small_written_not_data {V I : Type} {b k a j : ℕ} {z : ATSPCore.Cells.SCell V I b k a}
  (h : ATSPCore.Cells.SmallWritten V I b k a j z) : ¬ATSPCore.Cells.SmallData V I b k a z
ATSPCore.Cells.small_hit_not {V I : Type} {b k a : ℕ} {z : ATSPCore.Cells.SCell V I b k a}
  (e : z = ATSPCore.Cells.smallHit V I b k a) : ¬ATSPCore.Cells.SmallData V I b k a z
ATSPCore.Cells.small_flags_not_answer {V I : Type} {b k a : ℕ} {z : ATSPCore.Cells.SCell V I b k a}
  (e : z = ATSPCore.Cells.smallDistinct V I b k a ∨ z = ATSPCore.Cells.smallClear V I b k a) :
  ¬ATSPCore.Cells.SmallAnswer V I b k a z
ATSPCore.Cells.SmallFixed.not_hit {V I : Type} {b k a j : ℕ} {z : ATSPCore.Cells.SCell V I b k a}
  (h : ATSPCore.Cells.SmallFixed V I b k a j z) : z ≠ ATSPCore.Cells.smallHit V I b k a
ATSPCore.Cells.SmallFixed.not_written {V I : Type} {b k a j j' : ℕ} (hj : j ≤ j') {z : ATSPCore.Cells.SCell V I b k a}
  (h : ATSPCore.Cells.SmallFixed V I b k a j' z) : ¬ATSPCore.Cells.SmallWritten V I b k a j z
ATSPCore.Cells.SmallKeep.not_hit {V I : Type} {b k a j : ℕ} {z : ATSPCore.Cells.SCell V I b k a}
  (h : ATSPCore.Cells.SmallKeep V I b k a j z) : z ≠ ATSPCore.Cells.smallHit V I b k a
ATSPCore.Cells.SmallKeep.not_written {V I : Type} {b k a j : ℕ} {z : ATSPCore.Cells.SCell V I b k a}
  (h : ATSPCore.Cells.SmallKeep V I b k a j z) : ¬ATSPCore.Cells.SmallWritten V I b k a j z
ATSPCore.Cells.smallPosLevel_quiet {V I : Type} {b k a : ℕ} {i : Fin k} {l : List V}
  {z : ATSPCore.Cells.SCell V I b k a} (h : z ∈ (ATSPCore.Cells.smallPosLevel V I b k a i).cells l) :
  ¬ATSPCore.Cells.SmallData V I b k a z ∧
    ¬ATSPCore.Cells.SmallAnswer V I b k a z ∧ z ≠ ATSPCore.Cells.smallHit V I b k a
ATSPCore.Cells.smallTyLevel_quiet {V I : Type} {b k a : ℕ} {i : Fin k} {l : List (Fin a)}
  {z : ATSPCore.Cells.SCell V I b k a} (h : z ∈ (ATSPCore.Cells.smallTyLevel V I b k a i).cells l) :
  ¬ATSPCore.Cells.SmallData V I b k a z ∧
    ¬ATSPCore.Cells.SmallAnswer V I b k a z ∧ z ≠ ATSPCore.Cells.smallHit V I b k a
ATSPCore.Cells.SmallFixed.not_posLevel {V I : Type} [Fintype V] [ATSPCore.Emit.Enum V] {b k a j : ℕ} (hj : j + 1 ≤ k)
  {z : ATSPCore.Cells.SCell V I b k a} (h : ATSPCore.Cells.SmallFixed V I b k a (j + 1) z) :
  z ∉ (ATSPCore.Cells.smallPosLevel V I b k a ⟨j, hj⟩).cells (ATSPCore.Emit.Enum.items V)
ATSPCore.Cells.SmallKeep.not_tyLevel {V I : Type} {b k a j : ℕ} (hj : j + 1 ≤ k) {z : ATSPCore.Cells.SCell V I b k a}
  (h : ATSPCore.Cells.SmallKeep V I b k a j z) :
  z ∉ (ATSPCore.Cells.smallTyLevel V I b k a ⟨j, hj⟩).cells (ATSPCore.Emit.Enum.items (Fin a))
ATSPCore.Cells.SmallFixed.not_tyLevel {V I : Type} {b k a j : ℕ} (hj : j + 1 ≤ k) {z : ATSPCore.Cells.SCell V I b k a}
  (h : ATSPCore.Cells.SmallFixed V I b k a (j + 1) z) :
  z ∉ (ATSPCore.Cells.smallTyLevel V I b k a ⟨j, hj⟩).cells (ATSPCore.Emit.Enum.items (Fin a))
ATSPCore.Cells.SmallLoaded.congr {V I : Type} {b k a : ℕ} {A : ATSPCore.Circuit.Instance V I b}
  {s s' : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a)}
  (h : ∀ (z : ATSPCore.Cells.SCell V I b k a), ATSPCore.Cells.SmallData V I b k a z → s' z = s z)
  (hl : ATSPCore.Cells.SmallLoaded V I b k a A s) : ATSPCore.Cells.SmallLoaded V I b k a A s'
ATSPCore.Cells.smallBody_writes {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a : ℕ} {z : ATSPCore.Cells.SCell V I b k a}
  (hz : z ∈ (ATSPCore.Cells.smallBody V I b k a).writes) : ATSPCore.Cells.SmallWritten V I b k a 0 z
ATSPCore.Cells.smallTyRun_writes {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a : ℕ} (i : Fin k) (body : ATSPCore.Cells.Cmd (ATSPCore.Cells.SCell V I b k a))
  {z : ATSPCore.Cells.SCell V I b k a} (hz : z ∈ (ATSPCore.Cells.smallTyRun V I b k a i body).writes) :
  z ∈ (ATSPCore.Cells.smallTyLevel V I b k a i).cells (ATSPCore.Emit.Enum.items (Fin a)) ∨ z ∈ body.writes
ATSPCore.Cells.smallLevels_writes {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a : ℕ} (j : ℕ) (hj : j ≤ k) (z : ATSPCore.Cells.SCell V I b k a) :
  z ∈ (ATSPCore.Cells.smallLevels V I b k a j hj).writes → ATSPCore.Cells.SmallWritten V I b k a j z
ATSPCore.Cells.smallLevels_dataFree {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a : ℕ} (j : ℕ) (hj : j ≤ k) {z : ATSPCore.Cells.SCell V I b k a}
  (hz : z ∈ (ATSPCore.Cells.smallLevels V I b k a j hj).writes) : ¬ATSPCore.Cells.SmallData V I b k a z
ATSPCore.Cells.smallTyRun_dataFree {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a : ℕ} (i : Fin k) (hj : ↑i + 1 ≤ k) {z : ATSPCore.Cells.SCell V I b k a}
  (hz : z ∈ (ATSPCore.Cells.smallTyRun V I b k a i (ATSPCore.Cells.smallLevels V I b k a ↑i ⋯)).writes) :
  ¬ATSPCore.Cells.SmallData V I b k a z
ATSPCore.Cells.smallTyLevel_body {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a : ℕ} (i : Fin k) {z : ATSPCore.Cells.SCell V I b k a}
  (hz : z ∈ (ATSPCore.Cells.smallLevels V I b k a ↑i ⋯).writes) (t : Fin a) :
  z ≠ Sum.inr (ATSPCore.Cells.SmallAux.waitTy i t) ∧
    z ≠ ATSPCore.Cells.smallTyCell V I b k a i t ∧
      z ≠ Sum.inr (ATSPCore.Cells.SmallAux.seenTy i) ∧ z ≠ Sum.inr (ATSPCore.Cells.SmallAux.goTy i)
ATSPCore.Cells.smallTyRun_body {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a : ℕ} (i : Fin k) (hj : ↑i + 1 ≤ k) {z : ATSPCore.Cells.SCell V I b k a}
  (hz : z ∈ (ATSPCore.Cells.smallTyRun V I b k a i (ATSPCore.Cells.smallLevels V I b k a ↑i ⋯)).writes) (v : V) :
  z ≠ Sum.inr (ATSPCore.Cells.SmallAux.waitPos i v) ∧
    z ≠ ATSPCore.Cells.smallPosCell V I b k a i v ∧
      z ≠ Sum.inr (ATSPCore.Cells.SmallAux.seenPos i) ∧ z ≠ Sum.inr (ATSPCore.Cells.SmallAux.goPos i)
ATSPCore.Cells.smallTyLevel_apart {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a : ℕ} (i : Fin k) (hj : ↑i + 1 ≤ k) :
  (ATSPCore.Cells.smallTyLevel V I b k a i).Apart (ATSPCore.Cells.smallHit V I b k a)
    (ATSPCore.Cells.smallLevels V I b k a ↑i ⋯) (ATSPCore.Emit.Enum.items (Fin a))
ATSPCore.Cells.smallPosLevel_apart {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a : ℕ} (i : Fin k) (hj : ↑i + 1 ≤ k) :
  (ATSPCore.Cells.smallPosLevel V I b k a i).Apart (ATSPCore.Cells.smallHit V I b k a)
    (ATSPCore.Cells.smallTyRun V I b k a i (ATSPCore.Cells.smallLevels V I b k a ↑i ⋯)) (ATSPCore.Emit.Enum.items V)
ATSPCore.Cells.SmallFound.congr {V I : Type} [Fintype V] {b a : ℕ} {A : ATSPCore.Circuit.Instance V I b} {k : ℕ}
  {S : Finset V} {s s' : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a)}
  (h : ∀ (z : ATSPCore.Cells.SCell V I b k a), ATSPCore.Cells.SmallAnswer V I b k a z → s' z = s z)
  (hf : ATSPCore.Cells.SmallFound V I b k a A S s) : ATSPCore.Cells.SmallFound V I b k a A S s'
ATSPCore.Cells.withPos_self {V : Type} {k : ℕ} (pos : Fin k → V) (i : Fin k) {x : V} (h : x = pos i) :
  ATSPCore.Cells.withPos pos i x = pos
ATSPCore.Cells.withPos_ne {V : Type} {k : ℕ} (pos : Fin k → V) (i : Fin k) (x : V) {j : Fin k} (h : j ≠ i) :
  ATSPCore.Cells.withPos pos i x j = pos j
ATSPCore.Cells.withTy_ne {k a : ℕ} (ty : Fin k → Fin a) (i : Fin k) (x : Fin a) {j : Fin k} (h : j ≠ i) :
  ATSPCore.Cells.withTy ty i x j = ty j
ATSPCore.Cells.withTy_self {k a : ℕ} (ty : Fin k → Fin a) (i : Fin k) {x : Fin a} (h : x = ty i) :
  ATSPCore.Cells.withTy ty i x = ty
ATSPCore.Cells.small_decide_comm {α : Type} [DecidableEq α] (x y : α) : decide (y = x) = decide (x = y)
ATSPCore.Cells.CandMatch.ext {V I : Type} [DecidableEq V] {b k a : ℕ}
  {s : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a)} {pos pos' : Fin k → V} {ty ty' : Fin k → Fin a}
  (h : ATSPCore.Cells.CandMatch s 0 pos ty) (h' : ATSPCore.Cells.CandMatch s 0 pos' ty') : pos = pos' ∧ ty = ty'
ATSPCore.Cells.CandMatch.mono {V I : Type} [DecidableEq V] {b k a : ℕ}
  {s : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a)} {j j' : ℕ} (hj : j ≤ j') {pos : Fin k → V}
  {ty : Fin k → Fin a} (h : ATSPCore.Cells.CandMatch s j pos ty) : ATSPCore.Cells.CandMatch s j' pos ty
ATSPCore.Cells.CandMatch.transfer {V I : Type} [DecidableEq V] {b k a : ℕ}
  {s s₁ : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a)} {j : ℕ} {pos : Fin k → V} {ty : Fin k → Fin a}
  (keep : ∀ (z : ATSPCore.Cells.SCell V I b k a), ATSPCore.Cells.SmallFixed V I b k a j z → s₁ z = s z)
  (h : ATSPCore.Cells.CandMatch s j pos ty) : ATSPCore.Cells.CandMatch s₁ j pos ty
ATSPCore.Cells.CandMarked.transfer {V I : Type} [DecidableEq V] {b k a : ℕ}
  {s s₁ : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a)} {j : ℕ}
  (keep : ∀ (z : ATSPCore.Cells.SCell V I b k a), ATSPCore.Cells.SmallFixed V I b k a j z → s₁ z = s z)
  (h : ATSPCore.Cells.CandMarked s j) : ATSPCore.Cells.CandMarked s₁ j
ATSPCore.Cells.CandMarked.any {V I : Type} [DecidableEq V] {b k a : ℕ}
  {s : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a)} : ATSPCore.Cells.CandMarked s k
ATSPCore.Cells.CandMarked.cand {V I : Type} [DecidableEq V] {b k a : ℕ}
  {s : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a)} (h : ATSPCore.Cells.CandMarked s 0) :
  ∃ pos ty, ATSPCore.Cells.CandMatch s 0 pos ty
ATSPCore.Cells.CandMatch.pos_eq {V I : Type} [DecidableEq V] {b k a : ℕ}
  {s : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a)} {j : ℕ} {pos : Fin k → V} {ty : Fin k → Fin a} {i : Fin k}
  {x : V} (h : ATSPCore.Cells.CandMatch s j pos ty) (hj : j ≤ ↑i)
  (cur : ∀ (v : V), s (ATSPCore.Cells.smallPosCell V I b k a i v) = decide (v = x)) : pos i = x
ATSPCore.Cells.CandMatch.putTy {V I : Type} [DecidableEq V] {b k a : ℕ}
  {s s₁ : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a)} {i : Fin k} {x : Fin a} {y : V} {pos : Fin k → V}
  {ty : Fin k → Fin a} (h : ATSPCore.Cells.CandMatch s (↑i + 1) pos ty)
  (keep : ∀ (z : ATSPCore.Cells.SCell V I b k a), ATSPCore.Cells.SmallKeep V I b k a (↑i) z → s₁ z = s z)
  (cur : ∀ (t : Fin a), s₁ (ATSPCore.Cells.smallTyCell V I b k a i t) = decide (t = x))
  (curp : ∀ (v : V), s₁ (ATSPCore.Cells.smallPosCell V I b k a i v) = decide (v = y)) :
  ATSPCore.Cells.CandMatch s₁ (↑i) (ATSPCore.Cells.withPos pos i y) (ATSPCore.Cells.withTy ty i x)
ATSPCore.Cells.smallWiring {V I : Type} {b k a : ℕ} :
  ATSPCore.Cells.Wiring (Sum.inl ATSPCore.Cells.Slot.zero) (ATSPCore.Cells.smallIn V I b k a) fun t =>
    Sum.inl (ATSPCore.Cells.Slot.tape t)
ATSPCore.Cells.smallOutCell_inj {V I : Type} {b k a : ℕ} (o o' : ATSPCore.Circuit.CandOut V)
  (h : ATSPCore.Cells.smallOutCell V I b k a o = ATSPCore.Cells.smallOutCell V I b k a o') : o = o'
ATSPCore.Cells.smallBody_sim {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a : ℕ} (A : ATSPCore.Circuit.Instance V I b) (pos : Fin k → V)
  (ty : Fin k → Fin a) (s : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a))
  (hl : ATSPCore.Cells.SmallLoaded V I b k a A s) (hh : s (ATSPCore.Cells.smallHit V I b k a) = false)
  (hm : ATSPCore.Cells.CandMatch s 0 pos ty) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Cells.smallBody V I b k a) s s' t ∧
      (s' (ATSPCore.Cells.smallHit V I b k a) = true ∨ ATSPCore.Cells.SmallRejected A pos ty) ∧
        (s' (ATSPCore.Cells.smallHit V I b k a) = true →
            Function.Injective pos ∧
              ATSPCore.Typed.ClearS A.w (ATSPCore.Typed.SameType pos ty) (ATSPCore.Typed.candSet pos) ∧
                ∀ (v : V),
                  s' (Sum.inl (ATSPCore.Cells.Slot.result v)) =
                    ATSPCore.Circuit.vector (ATSPCore.Typed.candSet pos) v) ∧
          t ≤ ATSPCore.Cells.smallBodyTime (Fintype.card V) k a b
ATSPCore.Cells.smallLevels_sim {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a : ℕ} (A : ATSPCore.Circuit.Instance V I b) (j : ℕ) (hj : j ≤ k)
  (s : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a)) :
  ATSPCore.Cells.SmallLoaded V I b k a A s →
    s (ATSPCore.Cells.smallHit V I b k a) = false →
      ATSPCore.Cells.CandMarked s j →
        ∃ s' t,
          ATSPCore.Cells.Runs (ATSPCore.Cells.smallLevels V I b k a j hj) s s' t ∧
            (s' (ATSPCore.Cells.smallHit V I b k a) = true ∨
                ∀ (pos : Fin k → V) (ty : Fin k → Fin a),
                  ATSPCore.Cells.CandMatch s j pos ty → ATSPCore.Cells.SmallRejected A pos ty) ∧
              (s' (ATSPCore.Cells.smallHit V I b k a) = true → ∃ S, ATSPCore.Cells.SmallFound V I b k a A S s') ∧
                t ≤ ATSPCore.Cells.smallLevelsTime (Fintype.card V) k a b j
ATSPCore.Cells.smallSearchCmd_sim {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a : ℕ} (A : ATSPCore.Circuit.Instance V I b)
  (s : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a)) (hl : ATSPCore.Cells.SmallLoaded V I b k a A s)
  (hh : s (ATSPCore.Cells.smallHit V I b k a) = false) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Cells.smallSearchCmd V I b k a) s s' t ∧
      (s' (ATSPCore.Cells.smallHit V I b k a) = true ∨
          ∀ (pos : Fin k → V) (ty : Fin k → Fin a), ATSPCore.Cells.SmallRejected A pos ty) ∧
        (s' (ATSPCore.Cells.smallHit V I b k a) = true → ∃ S, ATSPCore.Cells.SmallFound V I b k a A S s') ∧
          t ≤ ATSPCore.Cells.smallTime (Fintype.card V) k a b
ATSPCore.Cells.smallSearchCmd_run {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a : ℕ} (A : ATSPCore.Circuit.Instance V I b)
  (s : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a)) (hl : ATSPCore.Cells.SmallLoaded V I b k a A s)
  (hh : s (ATSPCore.Cells.smallHit V I b k a) = false) :
  ∃ s' u,
    ATSPCore.Cells.Runs (ATSPCore.Cells.smallSearchCmd V I b k a) s s' u ∧
      (s' (ATSPCore.Cells.smallHit V I b k a) = false ↔ ATSPCore.Typed.smallSearch A.w a k = none) ∧
        (s' (ATSPCore.Cells.smallHit V I b k a) = true → ∃ S, ATSPCore.Cells.SmallFound V I b k a A S s') ∧
          u ≤ ATSPCore.Cells.smallTime (Fintype.card V) k a b
ATSPCore.Cells.smallSearchCmd_decides {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a : ℕ} (A : ATSPCore.Circuit.Instance V I b) (m : ℕ)
  (hkm : k = Fintype.card V - m) (hnm : Fintype.card V ≤ 2 * a + m)
  (s : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a)) (hl : ATSPCore.Cells.SmallLoaded V I b k a A s)
  (hh : s (ATSPCore.Cells.smallHit V I b k a) = false) :
  ∃ s' u,
    ATSPCore.Cells.Runs (ATSPCore.Cells.smallSearchCmd V I b k a) s s' u ∧
      (s' (ATSPCore.Cells.smallHit V I b k a) = false ↔ ATSPCore.Typed.recognizeCore A.w a m = none) ∧
        (s' (ATSPCore.Cells.smallHit V I b k a) = true → ∃ S, ATSPCore.Cells.SmallFound V I b k a A S s') ∧
          u ≤ ATSPCore.Cells.smallTime (Fintype.card V) k a b
ATSPCore.Cells.each_blocks {A γ : Type} [DecidableEq A] (l : List γ) (f : γ → ATSPCore.Cells.Cmd A) (own : γ → Finset A)
  (τ : ℕ) (g : γ → ATSPCore.Cells.Store A → A → Bool) (nd : l.Nodup)
  (h :
    ∀ x ∈ l,
      ∀ (s : ATSPCore.Cells.Store A),
        ∃ s' t, ATSPCore.Cells.Runs (f x) s s' t ∧ t ≤ τ ∧ (∀ z ∉ own x, s' z = s z) ∧ ∀ z ∈ own x, s' z = g x s z)
  (gcongr :
    ∀ x ∈ l,
      ∀ (s t : ATSPCore.Cells.Store A), (∀ (z : A), (∀ y ∈ l, z ∉ own y) → s z = t z) → ∀ (z : A), g x s z = g x t z)
  (apart : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z ∈ own x, z ∉ own y) (s : ATSPCore.Cells.Store A) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Cells.each l f) s s' t ∧
      t ≤ l.length * τ ∧ (∀ (z : A), (∀ x ∈ l, z ∉ own x) → s' z = s z) ∧ ∀ x ∈ l, ∀ z ∈ own x, s' z = g x s z
ATSPCore.Cells.run_andLits {A α : Type} [DecidableEq A] (acc : A) (l : List α) (src : α → A) (lit : α → Bool)
  (hs : ∀ b ∈ l, src b ≠ acc) (s : ATSPCore.Cells.Store A) :
  ∃ s',
    ATSPCore.Cells.Runs (ATSPCore.Cells.andLits acc l src lit) s s' (l.length + 1) ∧
      (s' acc = ATSPCore.Cells.allOf l fun b => decide (s (src b) = lit b)) ∧ ∀ (z : A), z ≠ acc → s' z = s z
ATSPCore.Build.cell_emit {I O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O] [ATSPCore.Emit.Enum I]
  [ATSPCore.Emit.Enum O] (c : ATSPCore.Circuit.Net I O) (k q w : ℕ) (enc : I → ℕ) (henc : ∀ (i : I), enc i < 2 ^ q)
  (hinj : Function.Injective enc) (hk : c.ops.length ≤ k) (hw : k ≤ 2 ^ w)
  (s : ATSPCore.Cells.Store (ATSPCore.Build.Room I O k q w))
  (hs : ∀ (x : ATSPCore.Build.Bp O k q w), s (Sum.inl x) = ATSPCore.Build.blueprint enc c k q w x) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Build.emitter enc k q w) s s' t ∧
      t ≤ Fintype.card (ATSPCore.Build.Atom I O k) * max (w + 3) (q + 2) ∧
        (∀ (y : ATSPCore.Build.Code I O k), s' (Sum.inr y) = ATSPCore.Meter.image k c y) ∧
          ∀ (z : ATSPCore.Build.Bp O k q w ⊕ ATSPCore.Build.Code I O k),
            (∀ (y : ATSPCore.Build.Code I O k), z ≠ Sum.inr y) → s' z = s z
ATSPCore.Build.loaded_unique {O : Type} {k q w : ℕ} {I : Type} {c d : ATSPCore.Circuit.Net I O} (hc : c.ops.length ≤ k)
  (hd : d.ops.length ≤ k) {s' : ATSPCore.Cells.Store (ATSPCore.Build.Room I O k q w)}
  (h : ∀ (y : ATSPCore.Build.Code I O k), s' (Sum.inr y) = ATSPCore.Meter.image k c y)
  (h' : ∀ (y : ATSPCore.Build.Code I O k), s' (Sum.inr y) = ATSPCore.Meter.image k d y) : d = c
ATSPCore.Build.emitter_cells {I O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O] [ATSPCore.Emit.Enum I]
  [ATSPCore.Emit.Enum O] (enc : I → ℕ) (k q w : ℕ) {Q : ATSPCore.Build.Room I O k q w → Prop}
  (hb : ∀ (x : ATSPCore.Build.Bp O k q w), Q (Sum.inl x)) (hc : ∀ (y : ATSPCore.Build.Code I O k), Q (Sum.inr y))
  (z : ATSPCore.Build.Room I O k q w) (hz : z ∈ (ATSPCore.Build.emitter enc k q w).cells) : Q z
ATSPCore.Build.emitter_code {I O : Type} [Fintype I] [Fintype O] [ATSPCore.Emit.Enum I] [ATSPCore.Emit.Enum O]
  (enc : I → ℕ) (k q w : ℕ) :
  (ATSPCore.Build.emitter enc k q w).size ≤
    ATSPCore.Meter.netSize (Fintype.card I) (Fintype.card O) k * (max (2 * w + 7) (2 * q + 5) + 1) + 1
ATSPCore.Build.atom_count {I O : Type} [Fintype I] [Fintype O] (k : ℕ) :
  Fintype.card (ATSPCore.Build.Atom I O k) = ATSPCore.Meter.netSize (Fintype.card I) (Fintype.card O) k
'ATSPCore.Cells.each_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.run_andLits' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.cell_emit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.loaded_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.emitter_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.emitter_code' depends on axioms: [propext, Classical.choice, Quot.sound]
ATSPCore.Build.emitTime_le (i o k : ℕ) : ATSPCore.Build.emitTime i o k ≤ (max i (max o k) + 2) ^ 5
ATSPCore.Build.constructed_of_size {I O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O]
  [ATSPCore.Emit.Enum I] [ATSPCore.Emit.Enum O] (c : ATSPCore.Circuit.Net I O) (k : ℕ) (hk : c.ops.length ≤ k) :
  ATSPCore.Build.Constructed c k
ATSPCore.Build.constructed_unique {I O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O]
  [ATSPCore.Emit.Enum I] [ATSPCore.Emit.Enum O] {c : ATSPCore.Circuit.Net I O} {k : ℕ}
  (h : ATSPCore.Build.Constructed c k) (hk : c.ops.length ≤ k)
  (s : ATSPCore.Cells.Store (ATSPCore.Build.Room I O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)))
  (hs :
    ∀ (x : ATSPCore.Build.Bp O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)),
      s (Sum.inl x) =
        ATSPCore.Build.blueprint ATSPCore.Build.index c k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k) x) :
  ∃ s',
    (∀ (y : ATSPCore.Build.Code I O k), s' (Sum.inr y) = ATSPCore.Meter.image k c y) ∧
      ∀ (d : ATSPCore.Circuit.Net I O), d.ops.length ≤ k → (ATSPCore.Meter.image k d = fun y => s' (Sum.inr y)) → d = c
ATSPCore.Build.constructed_cand {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b k a : ℕ) :
  ATSPCore.Build.Constructed (ATSPCore.Circuit.candNet V I b k a) (ATSPCore.Circuit.candCost (Fintype.card V) k a b)
ATSPCore.Build.card_candPin {V I : Type} [Fintype V] [Fintype I] (b k a : ℕ) :
  Fintype.card (ATSPCore.Circuit.CandPin V I b k a) =
    ATSPCore.Circuit.inputBits (Fintype.card V) (Fintype.card I) b + (k * Fintype.card V + k * a)
ATSPCore.Build.constructed_typed {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {T : Type} [DecidableEq T] (r : V → T) (b : ℕ) :
  ATSPCore.Build.Constructed (ATSPCore.Circuit.typedNet V I r b)
    (ATSPCore.Circuit.gOracleCost (Fintype.card V) (ATSPCore.Circuit.typedCost (Fintype.card V) b))
ATSPCore.Build.constructed_oracle {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b L : ℕ) :
  ATSPCore.Build.Constructed (ATSPCore.Circuit.oracleNet V I b L)
    (ATSPCore.Circuit.obstructionGates (Fintype.card V) (Fintype.card I) b L)
ATSPCore.Build.constructed_detect {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b : ℕ) :
  ATSPCore.Build.Constructed (ATSPCore.Meter.detectNet V I b)
    (Fintype.card (V × V) * ATSPCore.Circuit.testCost (Fintype.card I) b)
ATSPCore.Build.constructed_wiring {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b : ℕ) :
  ATSPCore.Build.Constructed (ATSPCore.Emit.wiring V I b) (Fintype.card (ATSPCore.Emit.Outlet V I b) * 6)
ATSPCore.Build.constructed_match {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b : ℕ) :
  ATSPCore.Build.Constructed (ATSPCore.Chip.matchNet V I b)
    (ATSPCore.Chip.matchGates (Fintype.card V) (Fintype.card I) b)
ATSPCore.Build.constructed_guard {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (L : ℕ) :
  ATSPCore.Build.Constructed (ATSPCore.Guard.guardNet V I L) (ATSPCore.Guard.guardProgram V I L).net.ops.length
'ATSPCore.Build.emitTime_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_of_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_cand' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_typed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_oracle' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_detect' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_wiring' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_match' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
ATSPCore.Circuit.GuessSlot.card {V : Type} {a : ℕ} [Fintype V] :
  Fintype.card (ATSPCore.Circuit.GuessSlot V a) = 2 * Fintype.card V + a * (Fintype.card V * Fintype.card V + 1)
ATSPCore.Build.Constructed.fifth {I O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O]
  [ATSPCore.Emit.Enum I] [ATSPCore.Emit.Enum O] {c : ATSPCore.Circuit.Net I O} {k : ℕ}
  (h : ATSPCore.Build.Constructed c k)
  (s : ATSPCore.Cells.Store (ATSPCore.Build.Room I O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)))
  (hs :
    ∀ (x : ATSPCore.Build.Bp O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)),
      s (Sum.inl x) =
        ATSPCore.Build.blueprint ATSPCore.Build.index c k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k) x) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Build.emitter ATSPCore.Build.index k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)) s
        s' t ∧
      t ≤ (max (Fintype.card I) (max (Fintype.card O) k) + 2) ^ 5 ∧
        (∀ (y : ATSPCore.Build.Code I O k), s' (Sum.inr y) = ATSPCore.Meter.image k c y) ∧
          ∀ (z : ATSPCore.Build.Bp O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k) ⊕ ATSPCore.Build.Code I O k),
            (∀ (y : ATSPCore.Build.Code I O k), z ≠ Sum.inr y) → s' z = s z
ATSPCore.Build.plus_size (b : ℕ) : (ATSPCore.Circuit.plusNet b).ops.length ≤ ATSPCore.Build.sumSize b
ATSPCore.Build.least_size (b : ℕ) : (ATSPCore.Circuit.leastNet b).ops.length ≤ ATSPCore.Build.minSize b
ATSPCore.Build.constructed_plus (b : ℕ) :
  ATSPCore.Build.Constructed (ATSPCore.Circuit.plusNet b) (ATSPCore.Build.sumSize b)
ATSPCore.Build.constructed_least (b : ℕ) :
  ATSPCore.Build.Constructed (ATSPCore.Circuit.leastNet b) (ATSPCore.Build.minSize b)
ATSPCore.Build.constructed_arithmetic (b : ℕ) (c : ATSPCore.Circuit.Arithmetic b) :
  ATSPCore.Build.Constructed c.plus (ATSPCore.Circuit.scalarGates b) ∧
    ATSPCore.Build.Constructed c.least (ATSPCore.Circuit.scalarGates b)
ATSPCore.Build.card_port {V : Type} [Fintype V] : Fintype.card (ATSPCore.Meter.Pick.Port V) = 4 * Fintype.card V + 1
ATSPCore.Build.card_out {V : Type} [Fintype V] : Fintype.card (ATSPCore.Meter.Pick.Out V) = 2 * Fintype.card V + 2
ATSPCore.Build.constructed_step {V : Type} [Fintype V] [ATSPCore.Emit.Enum V] [DecidableEq V] :
  ATSPCore.Build.Constructed (ATSPCore.Meter.Pick.stepProgram V).net (ATSPCore.Build.stepSize (Fintype.card V))
ATSPCore.Build.constructed_guess {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b a : ℕ) :
  ATSPCore.Build.Constructed (ATSPCore.Circuit.guessNet V I b a)
    (ATSPCore.Circuit.gOracleCost (Fintype.card V) (ATSPCore.Circuit.guessCost (Fintype.card V) a b))
ATSPCore.Build.card_guessPin {V I : Type} [Fintype V] [Fintype I] (b a : ℕ) :
  Fintype.card ((ATSPCore.Circuit.Address V I b ⊕ ATSPCore.Circuit.GuessSlot V a) ⊕ V) =
    ATSPCore.Circuit.inputBits (Fintype.card V) (Fintype.card I) b +
        (2 * Fintype.card V + a * (Fintype.card V * Fintype.card V + 1)) +
      Fintype.card V
'ATSPCore.Circuit.GuessSlot.card' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.Constructed.fifth' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.plus_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.least_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_least' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.card_port' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.card_out' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_guess' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.card_guessPin' depends on axioms: [propext, Classical.choice, Quot.sound]
ATSPCore.Cells.Cmd.top {A : Type} : ATSPCore.Cells.Cmd A → ℕ
ATSPCore.Cells.Cmd.Flat {A : Type} : ATSPCore.Cells.Cmd A → Prop
ATSPCore.Build.nodes {A : Type} : ATSPCore.Cells.Cmd A → List (ATSPCore.Build.Node A)
ATSPCore.Build.rebuild {A : Type} (fuel : ℕ) :
  List (ATSPCore.Build.Node A) → ATSPCore.Cells.Cmd A × List (ATSPCore.Build.Node A)
ATSPCore.Build.treeImage {A : Type} [DecidableEq A] {r : ℕ} (k v : ℕ) (lay : Fin r → A) (p : ATSPCore.Cells.Cmd A) :
  ATSPCore.Build.TCode k v r → Bool
ATSPCore.Build.treeBlueprint {A : Type} (k q v : ℕ) (idx : A → ℕ) (p : ATSPCore.Cells.Cmd A) :
  ATSPCore.Build.TBp k q v → Bool
ATSPCore.Build.treeEmitter (k q v r : ℕ) (num : Fin r → ℕ) : ATSPCore.Cells.Cmd (ATSPCore.Build.TRoom k q v r)
ATSPCore.Build.treeTime (r k q v : ℕ) : ℕ
ATSPCore.Build.TreeConstructed {A : Type} [DecidableEq A] (p : ATSPCore.Cells.Cmd A) (S : Finset A) (k v : ℕ) : Prop
ATSPCore.Build.LaidOut {A : Type} [DecidableEq A] (p : ATSPCore.Cells.Cmd A) (R K v : ℕ) : Prop
ATSPCore.Build.searchCode (n g d : ℕ) : ℕ
ATSPCore.Build.evalCode (Nv Nq b n j : ℕ) : ℕ
ATSPCore.Build.evalTop (R n : ℕ) : ℕ
ATSPCore.Build.evalWidth (R n : ℕ) : ℕ
ATSPCore.Build.recoverWidth (n R v : ℕ) : ℕ
ATSPCore.Cells.Cmd.top_each {A α : Type} {l : List α} {f : α → ATSPCore.Cells.Cmd A} {t : ℕ}
  (h : ∀ x ∈ l, (f x).top ≤ t) : (ATSPCore.Cells.each l f).top ≤ t
ATSPCore.Cells.Cmd.top_each_gate {A α : Type} (l : List α) (g : α → Bool → Bool → Bool) (a b c : α → A) :
  (ATSPCore.Cells.each l fun x => ATSPCore.Cells.Cmd.gate (g x) (a x) (b x) (c x)).top = 0
ATSPCore.Cells.Cmd.top_tape {A : Type} (I : Type) (zero : A) (inp : I → A) (reg : ℕ → A)
  (l : List (ATSPCore.Circuit.Instruction I)) : (ATSPCore.Cells.tapeCmd zero inp reg l).top = 0
ATSPCore.Cells.Cmd.top_net {A : Type} (I O : Type) (zero : A) (inp : I → A) (reg : ℕ → A) (c : ATSPCore.Circuit.Net I O)
  (outs : List O) (cell : O → A) : (ATSPCore.Cells.netCmd zero inp reg c outs cell).top = 0
ATSPCore.Cells.Cmd.top_rename {A : Type} (B : Type) (f : A → B) (p : ATSPCore.Cells.Cmd A) :
  (ATSPCore.Cells.Cmd.rename f p).top = p.top
ATSPCore.Cells.Cmd.top_andLits {A α : Type} (acc : A) (l : List α) (src : α → A) (lit : α → Bool) :
  (ATSPCore.Cells.andLits acc l src lit).top = 0
ATSPCore.Cells.Cmd.top_orInto {A α : Type} (acc : A) (l : List α) (src : α → A) :
  (ATSPCore.Cells.orInto acc l src).top = 0
ATSPCore.Cells.Cmd.top_each_flat {A α : Type} {l : List α} {f : α → ATSPCore.Cells.Cmd A}
  (h : ∀ (x : α), (f x).top = 0) : (ATSPCore.Cells.each l f).top = 0
ATSPCore.Cells.Cmd.Flat.top {A : Type} {p : ATSPCore.Cells.Cmd A} (h : p.Flat) : p.top = 0
ATSPCore.Cells.Cmd.Flat.put {A : Type} (v : Bool) (c : A) : (ATSPCore.Cells.put v c).Flat
ATSPCore.Cells.Cmd.Flat.copy {A : Type} (a c : A) : (ATSPCore.Cells.copy a c).Flat
ATSPCore.Cells.Cmd.Flat.each {A α : Type} {l : List α} {f : α → ATSPCore.Cells.Cmd A} (h : ∀ x ∈ l, (f x).Flat) :
  (ATSPCore.Cells.each l f).Flat
ATSPCore.Cells.Cmd.Flat.orInto {A α : Type} (acc : A) (l : List α) (src : α → A) :
  (ATSPCore.Cells.orInto acc l src).Flat
ATSPCore.Cells.Cmd.Flat.andLits {A α : Type} (acc : A) (l : List α) (src : α → A) (lit : α → Bool) :
  (ATSPCore.Cells.andLits acc l src lit).Flat
ATSPCore.Cells.Cmd.Flat.tape {A : Type} (I : Type) (zero : A) (inp : I → A) (reg : ℕ → A)
  (l : List (ATSPCore.Circuit.Instruction I)) : (ATSPCore.Cells.tapeCmd zero inp reg l).Flat
ATSPCore.Cells.Cmd.Flat.net {A : Type} (I O : Type) (zero : A) (inp : I → A) (reg : ℕ → A)
  (c : ATSPCore.Circuit.Net I O) (outs : List O) (cell : O → A) : (ATSPCore.Cells.netCmd zero inp reg c outs cell).Flat
ATSPCore.Cells.Cmd.Flat.rename {A B : Type} (f : A → B) {p : ATSPCore.Cells.Cmd A} (h : p.Flat) :
  (ATSPCore.Cells.Cmd.rename f p).Flat
ATSPCore.Cells.Level.run_top {A α : Type} (L : ATSPCore.Cells.Level A α) (k : ℕ) (l : List α) (hit : A)
  (body : ATSPCore.Cells.Cmd A) : (L.run k l hit body).top ≤ max (k + 1) body.top
ATSPCore.Build.Node.cellAt_nop {A : Type} (i : ATSPCore.Build.Pos) : ATSPCore.Build.Node.nop.cellAt i = none
ATSPCore.Build.Node.cellAt_seqN {A : Type} (i : ATSPCore.Build.Pos) : ATSPCore.Build.Node.seqN.cellAt i = none
ATSPCore.Build.Node.cellAt_gate_first {A : Type} (f : Bool → Bool → Bool) (x y z : A) :
  (ATSPCore.Build.Node.gate f x y z).cellAt ATSPCore.Build.Pos.first = some x
ATSPCore.Build.Node.cellAt_gate_second {A : Type} (f : Bool → Bool → Bool) (x y z : A) :
  (ATSPCore.Build.Node.gate f x y z).cellAt ATSPCore.Build.Pos.second = some y
ATSPCore.Build.Node.cellAt_gate_third {A : Type} (f : Bool → Bool → Bool) (x y z : A) :
  (ATSPCore.Build.Node.gate f x y z).cellAt ATSPCore.Build.Pos.third = some z
ATSPCore.Build.Node.cellAt_testN_first {A : Type} (x : A) :
  (ATSPCore.Build.Node.testN x).cellAt ATSPCore.Build.Pos.first = some x
ATSPCore.Build.Node.cellAt_testN_other {A : Type} (x : A) (i : ATSPCore.Build.Pos) (h : i ≠ ATSPCore.Build.Pos.first) :
  (ATSPCore.Build.Node.testN x).cellAt i = none
ATSPCore.Build.Node.cellAt_loopN_first {A : Type} (n : ℕ) (x : A) :
  (ATSPCore.Build.Node.loopN n x).cellAt ATSPCore.Build.Pos.first = some x
ATSPCore.Build.Node.cellAt_loopN_other {A : Type} (n : ℕ) (x : A) (i : ATSPCore.Build.Pos)
  (h : i ≠ ATSPCore.Build.Pos.first) : (ATSPCore.Build.Node.loopN n x).cellAt i = none
ATSPCore.Build.nodes_length {A : Type} (p : ATSPCore.Cells.Cmd A) : (ATSPCore.Build.nodes p).length = p.size
ATSPCore.Build.nodes_top {A : Type} (p : ATSPCore.Cells.Cmd A) (n : ATSPCore.Build.Node A) :
  n ∈ ATSPCore.Build.nodes p → n.top ≤ p.top
ATSPCore.Build.nodes_cells {A : Type} [DecidableEq A] (p : ATSPCore.Cells.Cmd A) (n : ATSPCore.Build.Node A) :
  n ∈ ATSPCore.Build.nodes p → ∀ (i : ATSPCore.Build.Pos) (a : A), n.cellAt i = some a → a ∈ p.cells
ATSPCore.Build.rebuild_nodes {A : Type} (p : ATSPCore.Cells.Cmd A) (fuel : ℕ) (rest : List (ATSPCore.Build.Node A))
  (h : p.size ≤ fuel) : ATSPCore.Build.rebuild fuel (ATSPCore.Build.nodes p ++ rest) = (p, rest)
ATSPCore.Build.nodes_inj {A : Type} {p p' : ATSPCore.Cells.Cmd A}
  (h : ATSPCore.Build.nodes p = ATSPCore.Build.nodes p') : p = p'
ATSPCore.Build.nodeBits_code {A : Type} [DecidableEq A] {r : ℕ} (v : ℕ) (lay : Fin r → A) (n : ATSPCore.Build.Node A) :
  ATSPCore.Build.nodeBits v lay n (Sum.inl n.tag) = true
ATSPCore.Build.line_set {A : Type} [DecidableEq A] {n : ATSPCore.Build.Node A} {i : ATSPCore.Build.Pos} {a : A}
  (h : n.line i a = true) : n.cellAt i = some a
ATSPCore.Build.line_eq {A : Type} [DecidableEq A] {n n' : ATSPCore.Build.Node A} {i : ATSPCore.Build.Pos} {a : A}
  (h : n.line i a = n'.line i a) (hc : n.cellAt i = some a) : n'.cellAt i = some a
ATSPCore.Build.nodeBits_inj {A : Type} [DecidableEq A] {r : ℕ} {n n' : ATSPCore.Build.Node A} {v : ℕ} {lay : Fin r → A}
  (hrange : ∀ (i : ATSPCore.Build.Pos) (a : A), n.cellAt i = some a → ∃ e, lay e = a)
  (hrange' : ∀ (i : ATSPCore.Build.Pos) (a : A), n'.cellAt i = some a → ∃ e, lay e = a) (ht : n.top ≤ 2 ^ v)
  (ht' : n'.top ≤ 2 ^ v) (h : ATSPCore.Build.nodeBits v lay n = ATSPCore.Build.nodeBits v lay n') : n = n'
ATSPCore.Build.treeImage_slot {A : Type} [DecidableEq A] {r : ℕ} {n : ATSPCore.Build.Node A} {k v : ℕ} {lay : Fin r → A}
  {p : ATSPCore.Cells.Cmd A} {j : ℕ} (hj : j < k) (e : (ATSPCore.Build.nodes p)[j]? = some n)
  (x : ATSPCore.Build.NodeBits v r) :
  ATSPCore.Build.treeImage k v lay p (⟨j, hj⟩, x) = ATSPCore.Build.nodeBits v lay n x
ATSPCore.Build.treeBlueprint_slot {A : Type} {n : ATSPCore.Build.Node A} {k q v : ℕ} {p : ATSPCore.Cells.Cmd A} {j : ℕ}
  (hj : j < k) (idx : A → ℕ) (e : (ATSPCore.Build.nodes p)[j]? = some n) (x : ATSPCore.Build.NodeCells q v) :
  ATSPCore.Build.treeBlueprint k q v idx p (⟨j, hj⟩, x) = ATSPCore.Build.nodeCells q v idx n x
ATSPCore.Build.treeImage_free {A : Type} [DecidableEq A] {r k v : ℕ} {lay : Fin r → A} {p : ATSPCore.Cells.Cmd A}
  {j : ℕ} (hj : j < k) (e : (ATSPCore.Build.nodes p)[j]? = none) (x : ATSPCore.Build.NodeBits v r) :
  ATSPCore.Build.treeImage k v lay p (⟨j, hj⟩, x) = false
ATSPCore.Build.treeBlueprint_free {A : Type} {k q v : ℕ} {p : ATSPCore.Cells.Cmd A} {j : ℕ} (hj : j < k) (idx : A → ℕ)
  (e : (ATSPCore.Build.nodes p)[j]? = none) (x : ATSPCore.Build.NodeCells q v) :
  ATSPCore.Build.treeBlueprint k q v idx p (⟨j, hj⟩, x) = false
ATSPCore.Build.image_unique {A : Type} [DecidableEq A] {r k v : ℕ} {lay : Fin r → A} {p p' : ATSPCore.Cells.Cmd A}
  (hat : ∀ n ∈ ATSPCore.Build.nodes p, ∀ (i : ATSPCore.Build.Pos) (a : A), n.cellAt i = some a → ∃ e, lay e = a)
  (hat' : ∀ n ∈ ATSPCore.Build.nodes p', ∀ (i : ATSPCore.Build.Pos) (a : A), n.cellAt i = some a → ∃ e, lay e = a)
  (hk : p.size ≤ k) (hk' : p'.size ≤ k) (ht : p.top ≤ 2 ^ v) (ht' : p'.top ≤ 2 ^ v)
  (h : ATSPCore.Build.treeImage k v lay p = ATSPCore.Build.treeImage k v lay p') : p = p'
ATSPCore.Build.cellNumber_some {A : Type} (idx : A → ℕ) {n : ATSPCore.Build.Node A} {i : ATSPCore.Build.Pos} {z : A}
  (h : n.cellAt i = some z) : ATSPCore.Build.cellNumber idx n i = idx z
ATSPCore.Build.cellNumber_none {A : Type} (idx : A → ℕ) {n : ATSPCore.Build.Node A} {i : ATSPCore.Build.Pos}
  (h : n.cellAt i = none) : ATSPCore.Build.cellNumber idx n i = 0
ATSPCore.Build.idxValue_bits {C : Type} {q m e : ℕ} (pc : Fin q → C) (s : ATSPCore.Cells.Store C)
  (hb : ∀ (b : Fin q), s (pc b) = ATSPCore.Build.bit (↑b) m) (hm : m < 2 ^ q) (he : e < 2 ^ q) :
  ATSPCore.Build.idxValue pc s e = decide (m = e)
ATSPCore.Build.idxValue_congr {C : Type} {q : ℕ} (pc : Fin q → C) (e : ℕ) {s t : ATSPCore.Cells.Store C}
  (h : ∀ (b : Fin q), s (pc b) = t (pc b)) : ATSPCore.Build.idxValue pc s e = ATSPCore.Build.idxValue pc t e
ATSPCore.Build.idxLine_run {C : Type} {q : ℕ} [DecidableEq C] {pc : Fin q → C} {cl : C} (e : ℕ)
  (far : ∀ (b : Fin q), pc b ≠ cl) (s : ATSPCore.Cells.Store C) :
  ∃ s',
    ATSPCore.Cells.Runs (ATSPCore.Build.idxLine pc cl e) s s' (q + 1) ∧
      s' cl = ATSPCore.Build.idxValue pc s e ∧ ∀ (z : C), z ≠ cl → s' z = s z
ATSPCore.Build.treeAtomValue_congr {C : Type} {k v r : ℕ} (q : ℕ) (bpc : ATSPCore.Build.TBp k q v → C) (num : Fin r → ℕ)
  (y : ATSPCore.Build.TCode k v r) {s t : ATSPCore.Cells.Store C}
  (h : ∀ (x : ATSPCore.Build.TBp k q v), s (bpc x) = t (bpc x)) :
  ATSPCore.Build.treeAtomValue q bpc num s y = ATSPCore.Build.treeAtomValue q bpc num t y
ATSPCore.Build.treeAtom_run {C : Type} {k v r : ℕ} [DecidableEq C] (q : ℕ) (bpc : ATSPCore.Build.TBp k q v → C)
  (clc : ATSPCore.Build.TCode k v r → C) (num : Fin r → ℕ)
  (far : ∀ (x : ATSPCore.Build.TBp k q v) (y : ATSPCore.Build.TCode k v r), bpc x ≠ clc y)
  (y : ATSPCore.Build.TCode k v r) (s : ATSPCore.Cells.Store C) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Build.treeAtomCmd q bpc clc num y) s s' t ∧
      t ≤ q + 1 ∧ (∀ (z : C), z ≠ clc y → s' z = s z) ∧ s' (clc y) = ATSPCore.Build.treeAtomValue q bpc num s y
ATSPCore.Build.treeAtom_block {C : Type} {k v r : ℕ} [DecidableEq C] (q : ℕ) (bpc : ATSPCore.Build.TBp k q v → C)
  (clc : ATSPCore.Build.TCode k v r → C) (num : Fin r → ℕ)
  (far : ∀ (x : ATSPCore.Build.TBp k q v) (y : ATSPCore.Build.TCode k v r), bpc x ≠ clc y)
  (y : ATSPCore.Build.TCode k v r) (s : ATSPCore.Cells.Store C) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Build.treeAtomCmd q bpc clc num y) s s' t ∧
      t ≤ q + 1 ∧ (∀ z ∉ {clc y}, s' z = s z) ∧ ∀ z ∈ {clc y}, s' z = ATSPCore.Build.treeAtomValue q bpc num s y
ATSPCore.Build.size_treeAtomCmd {C : Type} {k v r : ℕ} (q : ℕ) (bpc : ATSPCore.Build.TBp k q v → C)
  (clc : ATSPCore.Build.TCode k v r → C) (num : Fin r → ℕ) (y : ATSPCore.Build.TCode k v r) :
  (ATSPCore.Build.treeAtomCmd q bpc clc num y).size ≤ 2 * q + 3
ATSPCore.Build.uses_treeAtomCmd {C : Type} {k v r : ℕ} (q : ℕ) (bpc : ATSPCore.Build.TBp k q v → C)
  (clc : ATSPCore.Build.TCode k v r → C) (num : Fin r → ℕ) {Q : C → Prop}
  (hb : ∀ (x : ATSPCore.Build.TBp k q v), Q (bpc x)) (hc : ∀ (y : ATSPCore.Build.TCode k v r), Q (clc y))
  (y : ATSPCore.Build.TCode k v r) : ATSPCore.Cells.Cmd.Uses Q (ATSPCore.Build.treeAtomCmd q bpc clc num y)
ATSPCore.Build.treeAtomValue_node {A : Type} [DecidableEq A] {C : Type} {k q v r : ℕ} {n : ATSPCore.Build.Node A}
  (idx : A → ℕ) (lay : Fin r → A) (num : Fin r → ℕ) (hnum : ∀ (e : Fin r), num e = idx (lay e))
  (hsep : ∀ (e e' : Fin r), idx (lay e) = idx (lay e') → lay e = lay e') (hpos : ∀ (e : Fin r), 0 < num e)
  (hlt : ∀ (e : Fin r), num e < 2 ^ q)
  (hcell : ∀ (i : ATSPCore.Build.Pos) (a : A), n.cellAt i = some a → ∃ e, lay e = a) (j : Fin k)
  (x : ATSPCore.Build.NodeBits v r) (bpc : ATSPCore.Build.TBp k q v → C) (s : ATSPCore.Cells.Store C)
  (hs : ∀ (y : ATSPCore.Build.NodeCells q v), s (bpc (j, y)) = ATSPCore.Build.nodeCells q v idx n y) :
  ATSPCore.Build.treeAtomValue q bpc num s (j, x) = ATSPCore.Build.nodeBits v lay n x
ATSPCore.Build.treeAtomValue_free {C : Type} {k q v r : ℕ} (num : Fin r → ℕ) (hpos : ∀ (e : Fin r), 0 < num e)
  (hlt : ∀ (e : Fin r), num e < 2 ^ q) (j : Fin k) (x : ATSPCore.Build.NodeBits v r)
  (bpc : ATSPCore.Build.TBp k q v → C) (s : ATSPCore.Cells.Store C)
  (hs : ∀ (y : ATSPCore.Build.NodeCells q v), s (bpc (j, y)) = false) :
  ATSPCore.Build.treeAtomValue q bpc num s (j, x) = false
ATSPCore.Build.treeEmitCmd_run {A : Type} [DecidableEq A] {C : Type} [DecidableEq C] {r : ℕ} (p : ATSPCore.Cells.Cmd A)
  (k q v : ℕ) (lay : Fin r → A) (idx : A → ℕ) (hsep : ∀ (e e' : Fin r), idx (lay e) = idx (lay e') → lay e = lay e')
  (hpos : ∀ (e : Fin r), 0 < idx (lay e)) (hlt : ∀ (e : Fin r), idx (lay e) < 2 ^ q)
  (hat : ∀ n ∈ ATSPCore.Build.nodes p, ∀ (i : ATSPCore.Build.Pos) (a : A), n.cellAt i = some a → ∃ e, lay e = a)
  (bpc : ATSPCore.Build.TBp k q v → C) (clc : ATSPCore.Build.TCode k v r → C)
  (inj : ∀ (x y : ATSPCore.Build.TCode k v r), clc x = clc y → x = y)
  (far : ∀ (x : ATSPCore.Build.TBp k q v) (y : ATSPCore.Build.TCode k v r), bpc x ≠ clc y) (s : ATSPCore.Cells.Store C)
  (hs : ∀ (x : ATSPCore.Build.TBp k q v), s (bpc x) = ATSPCore.Build.treeBlueprint k q v idx p x) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Build.treeEmitCmd q bpc clc fun e => idx (lay e)) s s' t ∧
      t ≤ Fintype.card (ATSPCore.Build.TCode k v r) * (q + 1) ∧
        (∀ (y : ATSPCore.Build.TCode k v r), s' (clc y) = ATSPCore.Build.treeImage k v lay p y) ∧
          ∀ (z : C), (∀ (y : ATSPCore.Build.TCode k v r), z ≠ clc y) → s' z = s z
ATSPCore.Build.cell_tree {A : Type} [DecidableEq A] {r : ℕ} (p : ATSPCore.Cells.Cmd A) (k q v : ℕ) (lay : Fin r → A)
  (idx : A → ℕ) (hsep : ∀ (e e' : Fin r), idx (lay e) = idx (lay e') → lay e = lay e')
  (hpos : ∀ (e : Fin r), 0 < idx (lay e)) (hlt : ∀ (e : Fin r), idx (lay e) < 2 ^ q)
  (hat : ∀ n ∈ ATSPCore.Build.nodes p, ∀ (i : ATSPCore.Build.Pos) (a : A), n.cellAt i = some a → ∃ e, lay e = a)
  (s : ATSPCore.Cells.Store (ATSPCore.Build.TRoom k q v r))
  (hs : ∀ (x : ATSPCore.Build.TBp k q v), s (Sum.inl x) = ATSPCore.Build.treeBlueprint k q v idx p x) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Build.treeEmitter k q v r fun e => idx (lay e)) s s' t ∧
      t ≤ Fintype.card (ATSPCore.Build.TCode k v r) * (q + 1) ∧
        (∀ (y : ATSPCore.Build.TCode k v r), s' (Sum.inr y) = ATSPCore.Build.treeImage k v lay p y) ∧
          ∀ (z : ATSPCore.Build.TBp k q v ⊕ ATSPCore.Build.TCode k v r),
            (∀ (y : ATSPCore.Build.TCode k v r), z ≠ Sum.inr y) → s' z = s z
ATSPCore.Build.treeEmitter_cells (k q v r : ℕ) (num : Fin r → ℕ) {Q : ATSPCore.Build.TRoom k q v r → Prop}
  (hb : ∀ (x : ATSPCore.Build.TBp k q v), Q (Sum.inl x)) (hc : ∀ (y : ATSPCore.Build.TCode k v r), Q (Sum.inr y))
  (z : ATSPCore.Build.TRoom k q v r) (hz : z ∈ (ATSPCore.Build.treeEmitter k q v r num).cells) : Q z
ATSPCore.Build.tree_count (k v r : ℕ) : Fintype.card (ATSPCore.Build.TCode k v r) = ATSPCore.Build.treeCount r k v
ATSPCore.Build.treeEmitter_code (k q v r : ℕ) (num : Fin r → ℕ) :
  (ATSPCore.Build.treeEmitter k q v r num).size ≤ ATSPCore.Build.treeCount r k v * (2 * q + 4) + 1
ATSPCore.Build.treeTime_le (r k v : ℕ) :
  ATSPCore.Build.treeTime r k (Nat.clog 2 (r + 1)) v ≤ (max r (max k (v + 1)) + 2) ^ 5
ATSPCore.Build.lineCell_mem {A : Type} (S : Finset A) (e : Fin S.card) : ATSPCore.Build.lineCell S e ∈ S
ATSPCore.Build.lineCell_surj {A : Type} (S : Finset A) {a : A} (h : a ∈ S) : ∃ e, ATSPCore.Build.lineCell S e = a
ATSPCore.Build.lineCell_injective {A : Type} (S : Finset A) : Function.Injective (ATSPCore.Build.lineCell S)
ATSPCore.Build.cellIndex_pos {A : Type} [DecidableEq A] (S : Finset A) {z : A} (h : z ∈ S) :
  0 < ATSPCore.Build.cellIndex S z
ATSPCore.Build.cellIndex_lt {A : Type} [DecidableEq A] (S : Finset A) {z : A} (h : z ∈ S) :
  ATSPCore.Build.cellIndex S z < 2 ^ Nat.clog 2 (S.card + 1)
ATSPCore.Build.cellIndex_injective {A : Type} [DecidableEq A] (S : Finset A) {z z' : A} (h : z ∈ S) (h' : z' ∈ S)
  (e : ATSPCore.Build.cellIndex S z = ATSPCore.Build.cellIndex S z') : z = z'
ATSPCore.Build.tree_constructed_of_size {A : Type} [DecidableEq A] (p : ATSPCore.Cells.Cmd A) (S : Finset A)
  (hsub : p.cells ⊆ S) (k v : ℕ) : ATSPCore.Build.TreeConstructed p S k v
ATSPCore.Build.tree_constructed_unique {A : Type} [DecidableEq A] {p : ATSPCore.Cells.Cmd A} {S : Finset A} {k v : ℕ}
  (h : ATSPCore.Build.TreeConstructed p S k v) (hk : p.size ≤ k) (hv : p.top ≤ 2 ^ v)
  (s : ATSPCore.Cells.Store (ATSPCore.Build.TRoom k (Nat.clog 2 (S.card + 1)) v S.card))
  (hs :
    ∀ (x : ATSPCore.Build.TBp k (Nat.clog 2 (S.card + 1)) v),
      s (Sum.inl x) = ATSPCore.Build.treeBlueprint k (Nat.clog 2 (S.card + 1)) v (ATSPCore.Build.cellIndex S) p x) :
  ∃ s',
    (∀ (y : ATSPCore.Build.TCode k v S.card),
        s' (Sum.inr y) = ATSPCore.Build.treeImage k v (ATSPCore.Build.lineCell S) p y) ∧
      ∀ (p'' : ATSPCore.Cells.Cmd A),
        p''.cells ⊆ S →
          p''.size ≤ k →
            p''.top ≤ 2 ^ v →
              (ATSPCore.Build.treeImage k v (ATSPCore.Build.lineCell S) p'' = fun y => s' (Sum.inr y)) → p'' = p
ATSPCore.Build.TreeConstructed.fifth {A : Type} [DecidableEq A] {p : ATSPCore.Cells.Cmd A} {S : Finset A} {k v : ℕ}
  (h : ATSPCore.Build.TreeConstructed p S k v)
  (s : ATSPCore.Cells.Store (ATSPCore.Build.TRoom k (Nat.clog 2 (S.card + 1)) v S.card))
  (hs :
    ∀ (x : ATSPCore.Build.TBp k (Nat.clog 2 (S.card + 1)) v),
      s (Sum.inl x) = ATSPCore.Build.treeBlueprint k (Nat.clog 2 (S.card + 1)) v (ATSPCore.Build.cellIndex S) p x) :
  ∃ s' t,
    ATSPCore.Cells.Runs
        (ATSPCore.Build.treeEmitter k (Nat.clog 2 (S.card + 1)) v S.card fun e =>
          ATSPCore.Build.cellIndex S (ATSPCore.Build.lineCell S e))
        s s' t ∧
      t ≤ (max S.card (max k (v + 1)) + 2) ^ 5 ∧
        (∀ (y : ATSPCore.Build.TCode k v S.card),
            s' (Sum.inr y) = ATSPCore.Build.treeImage k v (ATSPCore.Build.lineCell S) p y) ∧
          ∀ (z : ATSPCore.Build.TBp k (Nat.clog 2 (S.card + 1)) v ⊕ ATSPCore.Build.TCode k v S.card),
            (∀ (y : ATSPCore.Build.TCode k v S.card), z ≠ Sum.inr y) → s' z = s z
ATSPCore.Cells.Cmd.Flat.clearRow {A : Type} (row : ℕ → A) (n : ℕ) : (ATSPCore.Cells.clearRow row n).Flat
ATSPCore.Cells.Cmd.Flat.shift {A : Type} (row : ℕ → A) (carry w : A) (i : ℕ) :
  (ATSPCore.Cells.shiftAt row carry w i).Flat
ATSPCore.Cells.Cmd.Flat.shiftDown {A : Type} (row : ℕ → A) (carry w : A) (k : ℕ) :
  (ATSPCore.Cells.shiftDown row carry w k).Flat
ATSPCore.Cells.Cmd.Flat.binaryCmd {A : Type} (row : ℕ → A) (carry : A) (n : ℕ) (ws : List A) :
  (ATSPCore.Cells.binaryCmd row carry n ws).Flat
ATSPCore.Cells.Cmd.top_pickCmd {A : Type} (row : ℕ → A) (body : ℕ → ATSPCore.Cells.Cmd A) (i k : ℕ) {t : ℕ}
  (h : ∀ (j : ℕ), (body j).top ≤ t) : (ATSPCore.Cells.pickCmd row body i k).top ≤ t
ATSPCore.Cells.Cmd.Flat.orPairs {A α : Type} (acc : A) (l : List α) (a d : α → A) (t : A) :
  (ATSPCore.Cells.orPairs acc l a d t).Flat
ATSPCore.Cells.Cmd.Flat.unitCmd {A : Type} {b : ℕ} (zero : A) (reg : ℕ → A) (c : ATSPCore.Circuit.UnitNet b)
  (x y out : ATSPCore.Circuit.Lane b → A) : (ATSPCore.Cells.unitCmd zero reg c x y out).Flat
ATSPCore.Cells.Cmd.Flat.copyScalar {A : Type} {b : ℕ} (x out : ATSPCore.Circuit.Lane b → A) :
  (ATSPCore.Cells.copyScalar x out).Flat
ATSPCore.Cells.Cmd.Flat.clearScalar {A : Type} {b : ℕ} (out : ATSPCore.Circuit.Lane b → A) :
  (ATSPCore.Cells.clearScalar out).Flat
ATSPCore.Cells.Cmd.Flat.tickStep {A V : Type} (mask sub : V → A) (carry t u : A) (v : V) :
  (ATSPCore.Cells.tickStep mask sub carry t u v).Flat
ATSPCore.Cells.Cmd.Flat.tickCmd {A V : Type} (mask sub : V → A) (carry t u : A) (l : List V) :
  (ATSPCore.Cells.tickCmd mask sub carry t u l).Flat
ATSPCore.Cells.Cmd.Flat.bump {A : Type} (row : ℕ → A) (t w : A) (i : ℕ) : (ATSPCore.Cells.bumpAt row t w i).Flat
ATSPCore.Cells.Cmd.Flat.bumpDown {A : Type} (row : ℕ → A) (t w : A) (k : ℕ) : (ATSPCore.Cells.bumpDown row t w k).Flat
ATSPCore.Cells.Cmd.Flat.countCmd {A V : Type} (row : ℕ → A) (t : A) (k : ℕ) (l : List V) (bit : V → A) :
  (ATSPCore.Cells.countCmd row t k l bit).Flat
ATSPCore.Cells.Cmd.Flat.halfCmd {A : Type} (ok t : A) (low high : ℕ → A) (n : ℕ) :
  (ATSPCore.Cells.halfCmd ok t low high n).Flat
ATSPCore.Build.top_le_pow (m : ℕ) : m + 1 ≤ 2 ^ m
ATSPCore.Build.guess_top_bound (n : ℕ) : n + 1 ≤ n * n + 2
ATSPCore.Build.eval_top_le (R n : ℕ) : ATSPCore.Build.evalTop R n ≤ 2 ^ ATSPCore.Build.evalWidth R n
ATSPCore.Build.search_size {X V : Type} [Fintype V] {c : ATSPCore.Circuit.Net (X ⊕ V) V} {g : ℕ}
  (o : ATSPCore.Emit.Order V) (hg : c.ops.length ≤ g) (d : ℕ) :
  (ATSPCore.Cells.searchCmd o c d).size ≤ ATSPCore.Build.searchCode (Fintype.card V) g d
ATSPCore.Build.eval_size {V Q : Type} [Fintype V] [Fintype Q] {b : ℕ} (ov : ATSPCore.Emit.Order V)
  (oq : ATSPCore.Emit.Order Q) (c : ATSPCore.Circuit.Arithmetic b) (n j : ℕ) :
  (ATSPCore.Cells.evalCmd ov oq c n j).size ≤ ATSPCore.Build.evalCode ov.items.length oq.items.length b n j
ATSPCore.Build.fireAt_top {X V : Type} [Fintype V] {c : ATSPCore.Circuit.Net (X ⊕ V) V} (o : ATSPCore.Emit.Order V)
  (j : ℕ) : (ATSPCore.Cells.fireAt o c j).top = 0
ATSPCore.Build.reportAt_top {X V : Type} [Fintype V] (o : ATSPCore.Emit.Order V) (j : ℕ) :
  (ATSPCore.Cells.reportAt o j).top = 0
ATSPCore.Build.goAt_top {X V : Type} [Fintype V] (o : ATSPCore.Emit.Order V) (j : ℕ) : (ATSPCore.Cells.goAt o j).top = 0
ATSPCore.Build.pickAt_top {X V : Type} [Fintype V] (o : ATSPCore.Emit.Order V) (j : ℕ) :
  (ATSPCore.Cells.pickAt o j).top = 0
ATSPCore.Build.stepAt_top {X V : Type} [Fintype V] (o : ATSPCore.Emit.Order V) (j : ℕ)
  (child : ATSPCore.Cells.Cmd (ATSPCore.Cells.Slot X V)) : (ATSPCore.Cells.stepAt o j child).top = child.top
ATSPCore.Build.scanAt_top {X V : Type} [Fintype V] (o : ATSPCore.Emit.Order V) (j : ℕ)
  (child : ATSPCore.Cells.Cmd (ATSPCore.Cells.Slot X V)) :
  (ATSPCore.Cells.scanAt o j child).top = max (o.items.length + 1) child.top
ATSPCore.Build.nodeAt_top {X V : Type} [Fintype V] {c : ATSPCore.Circuit.Net (X ⊕ V) V} (o : ATSPCore.Emit.Order V)
  (j : ℕ) (next : ATSPCore.Cells.Cmd (ATSPCore.Cells.Slot X V)) : (ATSPCore.Cells.nodeAt o c j next).top = next.top
ATSPCore.Build.levelAt_top {X V : Type} [Fintype V] {c : ATSPCore.Circuit.Net (X ⊕ V) V} (o : ATSPCore.Emit.Order V)
  (j : ℕ) : (ATSPCore.Cells.levelAt o c j).top ≤ Fintype.card V + 1
ATSPCore.Build.search_top {X V : Type} [Fintype V] {c : ATSPCore.Circuit.Net (X ⊕ V) V} (o : ATSPCore.Emit.Order V)
  (d : ℕ) : (ATSPCore.Cells.searchCmd o c d).top ≤ Fintype.card V + 1
ATSPCore.Build.searchAt_top (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] (b : ℕ) (o : ATSPCore.Emit.Order V) (t d : ℕ) :
  (ATSPCore.Cells.searchAt V I b o t d).top ≤ Fintype.card V + 1
ATSPCore.Build.selectCmd_top (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] (b : ℕ) (o : ATSPCore.Emit.Order V) : (ATSPCore.Cells.selectCmd V I b o).top ≤ Fintype.card V + 1
ATSPCore.Build.detectCmd_top (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] (b : ℕ) : (ATSPCore.Cells.detectCmd V I b).top = 0
ATSPCore.Build.wireCmd_top (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b : ℕ) : (ATSPCore.Cells.wireCmd V I b).top = 0
ATSPCore.Build.front_top (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b : ℕ) (o : ATSPCore.Emit.Order V) (J K : ℕ) :
  (ATSPCore.Cells.frontCmd V I b o J K).top ≤ Fintype.card V + 1
ATSPCore.Build.fetch_top {V Q : Type} [Fintype Q] {b : ℕ} (oq : ATSPCore.Emit.Order Q) (v : V) :
  (ATSPCore.Cells.fetchCmd oq v).top = 0
ATSPCore.Build.min_top {V Q : Type} {b : ℕ} (c : ATSPCore.Circuit.Arithmetic b) (j : ℕ)
  (x out : ATSPCore.Circuit.Lane b → ATSPCore.Cells.WordCell V Q b) : (ATSPCore.Cells.minCmd c j x out).top = 0
ATSPCore.Build.leaf_top {V Q : Type} [Fintype V] [Fintype Q] {b : ℕ} (ov : ATSPCore.Emit.Order V)
  (oq : ATSPCore.Emit.Order Q) (c : ATSPCore.Circuit.Arithmetic b) : (ATSPCore.Cells.leafCmd ov oq c).top = 0
ATSPCore.Build.first_top {V Q : Type} [Fintype Q] {b : ℕ} (oq : ATSPCore.Emit.Order Q) (j : ℕ) :
  (ATSPCore.Cells.firstCmd oq (j + 1)).top = 0
ATSPCore.Build.left_top {V Q : Type} [Fintype V] [Fintype Q] {b : ℕ} (ov : ATSPCore.Emit.Order V)
  (oq : ATSPCore.Emit.Order Q) (j : ℕ) : (ATSPCore.Cells.leftCmd ov oq j).top = 0
ATSPCore.Build.right_top {V Q : Type} [Fintype V] [Fintype Q] {b : ℕ} (ov : ATSPCore.Emit.Order V)
  (oq : ATSPCore.Emit.Order Q) (j : ℕ) : (ATSPCore.Cells.rightCmd ov oq j).top = 0
ATSPCore.Build.midStep_top {V Q : Type} [Fintype V] [Fintype Q] {b : ℕ} (ov : ATSPCore.Emit.Order V)
  (oq : ATSPCore.Emit.Order Q) (c : ATSPCore.Circuit.Arithmetic b) (j : ℕ)
  (child : ATSPCore.Cells.Cmd (ATSPCore.Cells.WordCell V Q b)) :
  (ATSPCore.Cells.midStep ov oq c j child).top = child.top
ATSPCore.Build.midLoop_top {V Q : Type} [Fintype V] [Fintype Q] {b : ℕ} (ov : ATSPCore.Emit.Order V)
  (oq : ATSPCore.Emit.Order Q) (c : ATSPCore.Circuit.Arithmetic b) (j : ℕ)
  (child : ATSPCore.Cells.Cmd (ATSPCore.Cells.WordCell V Q b)) :
  (ATSPCore.Cells.midLoop ov oq c j child).top = max (oq.items.length + 1) child.top
ATSPCore.Build.subsetStep_top {V Q : Type} [Fintype V] [Fintype Q] {b : ℕ} (ov : ATSPCore.Emit.Order V)
  (oq : ATSPCore.Emit.Order Q) (c : ATSPCore.Circuit.Arithmetic b) (n j : ℕ)
  (child : ATSPCore.Cells.Cmd (ATSPCore.Cells.WordCell V Q b)) :
  (ATSPCore.Cells.subsetStep ov oq c n j child).top = max (oq.items.length + 1) child.top
ATSPCore.Build.node_top {V Q : Type} [Fintype V] [Fintype Q] {b : ℕ} (ov : ATSPCore.Emit.Order V)
  (oq : ATSPCore.Emit.Order Q) (c : ATSPCore.Circuit.Arithmetic b) (n j : ℕ)
  (child : ATSPCore.Cells.Cmd (ATSPCore.Cells.WordCell V Q b)) :
  (ATSPCore.Cells.nodeCmd ov oq c n j child).top = max (2 ^ n + 1) (max (oq.items.length + 1) child.top)
ATSPCore.Build.eval_top {V Q : Type} [Fintype V] [Fintype Q] {b : ℕ} (ov : ATSPCore.Emit.Order V)
  (oq : ATSPCore.Emit.Order Q) (c : ATSPCore.Circuit.Arithmetic b) (n j : ℕ) :
  (ATSPCore.Cells.evalCmd ov oq c n j).top ≤ ATSPCore.Build.evalTop oq.items.length n
ATSPCore.Build.table_top {V : Type} [Fintype V] [DecidableEq V] {b e : ℕ} (ov : ATSPCore.Emit.Order V) :
  (ATSPCore.Cells.tableCmd ov).top = 0
ATSPCore.Build.close_top {V : Type} {b e : ℕ} (v a : V) : (ATSPCore.Cells.closeCmd v a).top = 0
ATSPCore.Build.args_top {V : Type} [Fintype V] [DecidableEq V] {b e : ℕ} (ov : ATSPCore.Emit.Order V) (j : ℕ)
  (a v : V) : (ATSPCore.Cells.argsCmd ov j a v).top = 0
ATSPCore.Build.fallUnit_top {V : Type} {b e : ℕ} (u : ATSPCore.Circuit.UnitNet e)
  (x y out : ATSPCore.Circuit.Lane e → ATSPCore.Cells.FallCell V b e) : (ATSPCore.Cells.fallUnit u x y out).top = 0
ATSPCore.Build.guess_top {V : Type} [Fintype V] [DecidableEq V] {b e : ℕ} (ov : ATSPCore.Emit.Order V)
  (c : ATSPCore.Circuit.Arithmetic e) (n j : ℕ) (a v : V) :
  (ATSPCore.Cells.guessCmd ov c n j a v).top = (ATSPCore.Cells.evalCmd ov ov c n j).top
ATSPCore.Build.fall_top {V : Type} [Fintype V] [DecidableEq V] {b e : ℕ} (ov : ATSPCore.Emit.Order V)
  (c : ATSPCore.Circuit.Arithmetic e) (n j : ℕ) (a : V) :
  (ATSPCore.Cells.fallCmd ov c n j a).top ≤ (ATSPCore.Cells.evalCmd ov ov c n j).top
ATSPCore.Build.tally_top (V I : Type) [Fintype V] (b e : ℕ) (o : ATSPCore.Emit.Order V) :
  (ATSPCore.Cells.tallyCmd I b e o).top = 0
ATSPCore.Build.flag_top (V I : Type) [Fintype V] (b e : ℕ) : (ATSPCore.Cells.flagCmd V I b e).top = 0
ATSPCore.Build.fallFirst_top (V I : Type) [Fintype V] [DecidableEq V] (b e : ℕ) (o : ATSPCore.Emit.Order V)
  (c : ATSPCore.Circuit.Arithmetic e) (j : ℕ) {T : ℕ}
  (h : ∀ (a : V), (ATSPCore.Cells.fallCmd o c (Fintype.card V) j a).top ≤ T) :
  (ATSPCore.Cells.fallFirst I o c j).top ≤ T
ATSPCore.Build.continue_top (V I : Type) [Fintype V] [DecidableEq V] (b e : ℕ) (o : ATSPCore.Emit.Order V)
  (c : ATSPCore.Circuit.Arithmetic e) (j : ℕ) (opt : ℕ → ATSPCore.Cells.Cmd (ATSPCore.Cells.RunCell V I b e)) {T F : ℕ}
  (hT : ∀ (t : ℕ), (opt t).top ≤ T) (hF : ∀ (a : V), (ATSPCore.Cells.fallCmd o c (Fintype.card V) j a).top ≤ F) :
  (ATSPCore.Cells.continueCmd o c j opt).top ≤ max T F
ATSPCore.Build.recover_top (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b e : ℕ) (o : ATSPCore.Emit.Order V) (J K : ℕ) (c : ATSPCore.Circuit.Arithmetic e)
  (j : ℕ) (opt : ℕ → ATSPCore.Cells.Cmd (ATSPCore.Cells.RunCell V I b e)) {T F : ℕ} (hT : ∀ (t : ℕ), (opt t).top ≤ T)
  (hF : ∀ (a : V), (ATSPCore.Cells.fallCmd o c (Fintype.card V) j a).top ≤ F) :
  (ATSPCore.Cells.recoverCmd o J K c j opt).top ≤ max (Fintype.card V + 1) (max T F)
ATSPCore.Build.guessSearchAt_top (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b a : ℕ) (o : ATSPCore.Emit.Order V) (m : ℕ) :
  (ATSPCore.Cells.guessSearchAt V I b a o m).top ≤ Fintype.card V + 1
ATSPCore.Build.typeLevels_top (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b a : ℕ) (o : ATSPCore.Emit.Order V) (m k : ℕ) (hk : k ≤ a) :
  (ATSPCore.Cells.typeLevels V I b a o m k hk).top ≤ Fintype.card V * Fintype.card V + 2
ATSPCore.Build.secondRun_top (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b a : ℕ) (o : ATSPCore.Emit.Order V) (m : ℕ) :
  (ATSPCore.Cells.secondRun V I b a o m).top ≤ Fintype.card V * Fintype.card V + 2
ATSPCore.Build.guessSearchCmd_top (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b a : ℕ) (o : ATSPCore.Emit.Order V) (m : ℕ) :
  (ATSPCore.Cells.guessSearchCmd V I b a o m).top ≤ Fintype.card V * Fintype.card V + 2
ATSPCore.Build.smallBody_top (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b k a : ℕ) : (ATSPCore.Cells.smallBody V I b k a).top = 0
ATSPCore.Build.smallLevels_top (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b k a j : ℕ) (hj : j ≤ k) :
  (ATSPCore.Cells.smallLevels V I b k a j hj).top ≤ max (Fintype.card V) a + 1
ATSPCore.Build.smallSearchCmd_top (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b k a : ℕ) :
  (ATSPCore.Cells.smallSearchCmd V I b k a).top ≤ max (Fintype.card V) a + 1
ATSPCore.Build.laidOut_search {X V : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
  {c : ATSPCore.Circuit.Net (X ⊕ V) V} {d g : ℕ} (o : ATSPCore.Emit.Order V) (hg : c.ops.length ≤ g) :
  ATSPCore.Build.LaidOut (ATSPCore.Cells.searchCmd o c d)
    (ATSPCore.Build.searchRoomBound (Fintype.card X) (Fintype.card V) g d)
    (ATSPCore.Build.searchCode (Fintype.card V) g d) (Fintype.card V)
ATSPCore.Build.laidOut_front (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b : ℕ) (o : ATSPCore.Emit.Order V) (J K : ℕ) :
  ATSPCore.Build.LaidOut (ATSPCore.Cells.frontCmd V I b o J K)
    (ATSPCore.Build.frontRoomBound (Fintype.card V) (Fintype.card I) b J K)
    (ATSPCore.Cells.frontCode (Fintype.card V) (Fintype.card I) b J K) (Fintype.card V)
ATSPCore.Build.laidOut_eval {V Q : Type} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q] {b : ℕ}
  (ov : ATSPCore.Emit.Order V) (oq : ATSPCore.Emit.Order Q) (c : ATSPCore.Circuit.Arithmetic b) (n j : ℕ) :
  ATSPCore.Build.LaidOut (ATSPCore.Cells.evalCmd ov oq c n j)
    (ATSPCore.Build.evalRoomBound ov.items.length oq.items.length b n j)
    (ATSPCore.Build.evalCode ov.items.length oq.items.length b n j) (ATSPCore.Build.evalWidth oq.items.length n)
ATSPCore.Build.laidOut_fall {V : Type} [Fintype V] [DecidableEq V] {b e : ℕ} (ov : ATSPCore.Emit.Order V)
  (c : ATSPCore.Circuit.Arithmetic e) (n j : ℕ) (a : V) :
  ATSPCore.Build.LaidOut (ATSPCore.Cells.fallCmd ov c n j a) (ATSPCore.Build.fallRoomBound (Fintype.card V) b e n j)
    (ATSPCore.Cells.fallCode (Fintype.card V) e n j) (ATSPCore.Build.evalWidth ov.items.length n)
ATSPCore.Build.laidOut_recover (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b e : ℕ) (o : ATSPCore.Emit.Order V) (J K : ℕ) (c : ATSPCore.Circuit.Arithmetic e)
  (j : ℕ) (opt : ℕ → ATSPCore.Cells.Cmd (ATSPCore.Cells.RunCell V I b e)) {C v W : ℕ}
  (Ω : Finset (ATSPCore.Cells.RunCell V I b e)) (hC : ∀ (t : ℕ), (opt t).size ≤ C) (hT : ∀ (t : ℕ), (opt t).top ≤ 2 ^ v)
  (hΩ : ∀ (t : ℕ), (opt t).cells ⊆ Ω) (hW : Ω.card ≤ W) :
  ATSPCore.Build.LaidOut (ATSPCore.Cells.recoverCmd o J K c j opt)
    (ATSPCore.Build.recoverRoomBound (Fintype.card V) (Fintype.card I) b J K e j W)
    (ATSPCore.Cells.recoverCode (Fintype.card V) (Fintype.card I) b J K e j C)
    (ATSPCore.Build.recoverWidth (Fintype.card V) o.items.length v)
ATSPCore.Build.laidOut_guessSearch (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b a : ℕ) (o : ATSPCore.Emit.Order V) (m : ℕ) :
  ATSPCore.Build.LaidOut (ATSPCore.Cells.guessSearchCmd V I b a o m)
    (ATSPCore.Build.guessRoomBound (Fintype.card V) (Fintype.card I) a b
      (ATSPCore.Cells.guessGates (Fintype.card V) a b) (min m (Fintype.card V)))
    (ATSPCore.Cells.guessCmdCode (Fintype.card V) (ATSPCore.Cells.guessGates (Fintype.card V) a b) a)
    (Fintype.card V * Fintype.card V + 1)
ATSPCore.Build.laidOut_smallSearch (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b k a : ℕ) :
  ATSPCore.Build.LaidOut (ATSPCore.Cells.smallSearchCmd V I b k a)
    (ATSPCore.Build.smallRoomBound (Fintype.card V) (Fintype.card I) k a b)
    (ATSPCore.Cells.smallCode (Fintype.card V) k a b) (max (Fintype.card V) a)
ATSPCore.Build.LaidOut.time {A : Type} [DecidableEq A] {p : ATSPCore.Cells.Cmd A} {R K v : ℕ}
  (h : ATSPCore.Build.LaidOut p R K v) :
  ∃ S,
    S.card ≤ R ∧
      ∀ (s : ATSPCore.Cells.Store (ATSPCore.Build.TRoom K (Nat.clog 2 (S.card + 1)) v S.card)),
        (∀ (x : ATSPCore.Build.TBp K (Nat.clog 2 (S.card + 1)) v),
            s (Sum.inl x) =
              ATSPCore.Build.treeBlueprint K (Nat.clog 2 (S.card + 1)) v (ATSPCore.Build.cellIndex S) p x) →
          ∃ s' t,
            ATSPCore.Cells.Runs
                (ATSPCore.Build.treeEmitter K (Nat.clog 2 (S.card + 1)) v S.card fun e =>
                  ATSPCore.Build.cellIndex S (ATSPCore.Build.lineCell S e))
                s s' t ∧
              t ≤ (max R (max K (v + 1)) + 2) ^ 5 ∧
                (∀ (y : ATSPCore.Build.TCode K v S.card),
                    s' (Sum.inr y) = ATSPCore.Build.treeImage K v (ATSPCore.Build.lineCell S) p y) ∧
                  ∀ (z : ATSPCore.Build.TBp K (Nat.clog 2 (S.card + 1)) v ⊕ ATSPCore.Build.TCode K v S.card),
                    (∀ (y : ATSPCore.Build.TCode K v S.card), z ≠ Sum.inr y) → s' z = s z
ATSPCore.Cells.sourceCells {C : Type} : ATSPCore.Cells.Sources C → List C
ATSPCore.Cells.sourceValue {C : Type} (s : ATSPCore.Cells.Store C) : ATSPCore.Cells.Sources C → Bool
ATSPCore.Cells.listTime {C : Type} : List C → ℕ
ATSPCore.Cells.sourceTime {C : Type} (x : ATSPCore.Cells.Sources C) : ℕ
ATSPCore.Cells.listBlock {C : Type} (c : C) : List C → ATSPCore.Cells.Cmd C
ATSPCore.Cells.sourceBlock {C : Type} (c : C) (x : ATSPCore.Cells.Sources C) : ATSPCore.Cells.Cmd C
ATSPCore.Cells.listTime_le {C : Type} (l : List C) : ATSPCore.Cells.listTime l ≤ l.length + 3
ATSPCore.Cells.sourceTime_le {C : Type} (x : ATSPCore.Cells.Sources C) :
  ATSPCore.Cells.sourceTime x ≤ (ATSPCore.Cells.sourceCells x).length + 3
ATSPCore.Cells.listBlock_run {C : Type} [DecidableEq C] (c : C) (l : List C) :
  (∀ d ∈ l, d ≠ c) →
    ∀ (s : ATSPCore.Cells.Store C),
      ∃ s' t,
        ATSPCore.Cells.Runs (ATSPCore.Cells.listBlock c l) s s' t ∧
          t ≤ ATSPCore.Cells.listTime l ∧ (∀ (z : C), z ≠ c → s' z = s z) ∧ s' c = l.any s
ATSPCore.Cells.sourceBlock_run {C : Type} [DecidableEq C] (c : C) (x : ATSPCore.Cells.Sources C)
  (far : ∀ d ∈ ATSPCore.Cells.sourceCells x, d ≠ c) (s : ATSPCore.Cells.Store C) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Cells.sourceBlock c x) s s' t ∧
      t ≤ ATSPCore.Cells.sourceTime x ∧ (∀ (z : C), z ≠ c → s' z = s z) ∧ s' c = ATSPCore.Cells.sourceValue s x
ATSPCore.Cells.writeFrom {C γ : Type} (l : List γ) (tgt : γ → C) (src : γ → ATSPCore.Cells.Sources C) :
  ATSPCore.Cells.Cmd C
ATSPCore.Cells.writeFrom_run {C γ : Type} [DecidableEq C] (l : List γ) (tgt : γ → C)
  (src : γ → ATSPCore.Cells.Sources C) (nd : l.Nodup) (inj : ∀ (x y : γ), tgt x = tgt y → x = y)
  (far : ∀ x ∈ l, ∀ d ∈ ATSPCore.Cells.sourceCells (src x), ∀ y ∈ l, d ≠ tgt y) (τ : ℕ)
  (hτ : ∀ x ∈ l, ATSPCore.Cells.sourceTime (src x) ≤ τ) (s : ATSPCore.Cells.Store C) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Cells.writeFrom l tgt src) s s' t ∧
      t ≤ l.length * τ ∧
        (∀ x ∈ l, s' (tgt x) = ATSPCore.Cells.sourceValue s (src x)) ∧ ∀ (z : C), (∀ x ∈ l, tgt x ≠ z) → s' z = s z
ATSPCore.Cells.uses_listBlock {C : Type} {Q : C → Prop} {c : C} {l : List C} (hc : Q c) (hs : ∀ d ∈ l, Q d) :
  ATSPCore.Cells.Cmd.Uses Q (ATSPCore.Cells.listBlock c l)
ATSPCore.Cells.uses_sourceBlock {C : Type} {Q : C → Prop} {c : C} {x : ATSPCore.Cells.Sources C} (hc : Q c)
  (hs : ∀ d ∈ ATSPCore.Cells.sourceCells x, Q d) : ATSPCore.Cells.Cmd.Uses Q (ATSPCore.Cells.sourceBlock c x)
ATSPCore.Cells.writeFrom_uses {C γ : Type} (l : List γ) (tgt : γ → C) (src : γ → ATSPCore.Cells.Sources C)
  {Q : C → Prop} (ht : ∀ x ∈ l, Q (tgt x)) (hs : ∀ x ∈ l, ∀ d ∈ ATSPCore.Cells.sourceCells (src x), Q d) :
  ATSPCore.Cells.Cmd.Uses Q (ATSPCore.Cells.writeFrom l tgt src)
ATSPCore.Cells.size_listBlock {C : Type} (c : C) (l : List C) :
  (ATSPCore.Cells.listBlock c l).size ≤ 2 * ATSPCore.Cells.listTime l + 1
ATSPCore.Cells.size_sourceBlock {C : Type} (c : C) (x : ATSPCore.Cells.Sources C) :
  (ATSPCore.Cells.sourceBlock c x).size ≤ 2 * ATSPCore.Cells.sourceTime x + 1
ATSPCore.Cells.writeFrom_size {C γ : Type} (l : List γ) (tgt : γ → C) (src : γ → ATSPCore.Cells.Sources C) (τ : ℕ)
  (hτ : ∀ x ∈ l, ATSPCore.Cells.sourceTime (src x) ≤ τ) :
  (ATSPCore.Cells.writeFrom l tgt src).size ≤ l.length * (2 * τ + 2) + 1
ATSPCore.Build.pinCell {C I : Type} {q w : ℕ} (num : I → Fin q → C) (p : ATSPCore.Circuit.Pin I) :
  ATSPCore.Build.PinCells q w → ATSPCore.Cells.Sources C
ATSPCore.Build.pinCell_time {C I : Type} {q w : ℕ} (num : I → Fin q → C) (p : ATSPCore.Circuit.Pin I)
  (x : ATSPCore.Build.PinCells q w) : ATSPCore.Cells.sourceTime (ATSPCore.Build.pinCell num p x) = 1
ATSPCore.Build.pinCell_cells {C I : Type} {q w : ℕ} {num : I → Fin q → C} {p : ATSPCore.Circuit.Pin I}
  {x : ATSPCore.Build.PinCells q w} {d : C} (h : d ∈ ATSPCore.Cells.sourceCells (ATSPCore.Build.pinCell num p x)) :
  ∃ i b, p = ATSPCore.Circuit.Pin.input i ∧ d = num i b
ATSPCore.Build.pinCell_bits {C I : Type} [DecidableEq I] {q w : ℕ} (enc : I → ℕ) (num : I → Fin q → C)
  (s : ATSPCore.Cells.Store C) (hnum : ∀ (i : I) (b : Fin q), s (num i b) = ATSPCore.Build.bit (↑b) (enc i))
  (p : ATSPCore.Circuit.Pin I) (x : ATSPCore.Build.PinCells q w) :
  ATSPCore.Cells.sourceValue s (ATSPCore.Build.pinCell num p x) = ATSPCore.Build.pinBits q w enc p x
ATSPCore.Build.putPin {C I : Type} {q w : ℕ} (num : I → Fin q → C) (pc : ATSPCore.Build.PinCells q w → C)
  (p : ATSPCore.Circuit.Pin I) : ATSPCore.Cells.Cmd C
ATSPCore.Build.count_pinCells {q w : ℕ} : (ATSPCore.Emit.Enum.items (ATSPCore.Build.PinCells q w)).length = 2 + q + w
ATSPCore.Build.putPin_run {C I : Type} [DecidableEq I] {q w : ℕ} [DecidableEq C] (enc : I → ℕ) (num : I → Fin q → C)
  (pc : ATSPCore.Build.PinCells q w → C) (inj : ∀ (x y : ATSPCore.Build.PinCells q w), pc x = pc y → x = y)
  (far : ∀ (i : I) (b : Fin q) (x : ATSPCore.Build.PinCells q w), num i b ≠ pc x) (p : ATSPCore.Circuit.Pin I)
  (s : ATSPCore.Cells.Store C) (hnum : ∀ (i : I) (b : Fin q), s (num i b) = ATSPCore.Build.bit (↑b) (enc i)) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Build.putPin num pc p) s s' t ∧
      t ≤ 2 + q + w ∧
        (∀ (x : ATSPCore.Build.PinCells q w), s' (pc x) = ATSPCore.Build.pinBits q w enc p x) ∧
          ∀ (z : C), (∀ (x : ATSPCore.Build.PinCells q w), pc x ≠ z) → s' z = s z
ATSPCore.Build.slotCell {C I : Type} {q w : ℕ} (num : I → Fin q → C) (r : Option (ATSPCore.Circuit.Instruction I)) :
  ATSPCore.Build.SlotCells q w → ATSPCore.Cells.Sources C
ATSPCore.Build.slotCell_time {C I : Type} {q w : ℕ} (num : I → Fin q → C) (r : Option (ATSPCore.Circuit.Instruction I))
  (x : ATSPCore.Build.SlotCells q w) : ATSPCore.Cells.sourceTime (ATSPCore.Build.slotCell num r x) = 1
ATSPCore.Build.slotCell_cells {C I : Type} {q w : ℕ} {num : I → Fin q → C} {r : Option (ATSPCore.Circuit.Instruction I)}
  {x : ATSPCore.Build.SlotCells q w} {d : C} (h : d ∈ ATSPCore.Cells.sourceCells (ATSPCore.Build.slotCell num r x)) :
  ∃ i b, d = num i b
ATSPCore.Build.slotCell_bits {C I : Type} [DecidableEq I] {q w : ℕ} (enc : I → ℕ) (num : I → Fin q → C)
  (s : ATSPCore.Cells.Store C) (hnum : ∀ (i : I) (b : Fin q), s (num i b) = ATSPCore.Build.bit (↑b) (enc i))
  (r : Option (ATSPCore.Circuit.Instruction I)) (x : ATSPCore.Build.SlotCells q w) :
  ATSPCore.Cells.sourceValue s (ATSPCore.Build.slotCell num r x) = ATSPCore.Build.slotBits q w enc r x
ATSPCore.Build.putSlot {C I : Type} {q w : ℕ} (num : I → Fin q → C) (sc : ATSPCore.Build.SlotCells q w → C)
  (r : Option (ATSPCore.Circuit.Instruction I)) : ATSPCore.Cells.Cmd C
ATSPCore.Build.count_slotCells {q w : ℕ} :
  (ATSPCore.Emit.Enum.items (ATSPCore.Build.SlotCells q w)).length = 9 + 2 * q + 2 * w
ATSPCore.Build.putSlot_run {C I : Type} [DecidableEq I] {q w : ℕ} [DecidableEq C] (enc : I → ℕ) (num : I → Fin q → C)
  (sc : ATSPCore.Build.SlotCells q w → C) (inj : ∀ (x y : ATSPCore.Build.SlotCells q w), sc x = sc y → x = y)
  (far : ∀ (i : I) (b : Fin q) (x : ATSPCore.Build.SlotCells q w), num i b ≠ sc x)
  (r : Option (ATSPCore.Circuit.Instruction I)) (s : ATSPCore.Cells.Store C)
  (hnum : ∀ (i : I) (b : Fin q), s (num i b) = ATSPCore.Build.bit (↑b) (enc i)) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Build.putSlot num sc r) s s' t ∧
      t ≤ 9 + 2 * q + 2 * w ∧
        (∀ (x : ATSPCore.Build.SlotCells q w), s' (sc x) = ATSPCore.Build.slotBits q w enc r x) ∧
          ∀ (z : C), (∀ (x : ATSPCore.Build.SlotCells q w), sc x ≠ z) → s' z = s z
ATSPCore.Build.netCell {C I O : Type} (c : ATSPCore.Circuit.Net I O) (k q w : ℕ) (num : I → Fin q → C) :
  ATSPCore.Build.Bp O k q w → ATSPCore.Cells.Sources C
ATSPCore.Build.netCell_time {C I O : Type} (c : ATSPCore.Circuit.Net I O) (k q w : ℕ) (num : I → Fin q → C)
  (x : ATSPCore.Build.Bp O k q w) : ATSPCore.Cells.sourceTime (ATSPCore.Build.netCell c k q w num x) = 1
ATSPCore.Build.netCell_cells {C I O : Type} {c : ATSPCore.Circuit.Net I O} {k q w : ℕ} {num : I → Fin q → C}
  {x : ATSPCore.Build.Bp O k q w} {d : C} (h : d ∈ ATSPCore.Cells.sourceCells (ATSPCore.Build.netCell c k q w num x)) :
  ∃ i b, d = num i b
ATSPCore.Build.netCell_bits {C I O : Type} [DecidableEq I] (c : ATSPCore.Circuit.Net I O) (k q w : ℕ) (enc : I → ℕ)
  (num : I → Fin q → C) (s : ATSPCore.Cells.Store C)
  (hnum : ∀ (i : I) (b : Fin q), s (num i b) = ATSPCore.Build.bit (↑b) (enc i)) (x : ATSPCore.Build.Bp O k q w) :
  ATSPCore.Cells.sourceValue s (ATSPCore.Build.netCell c k q w num x) = ATSPCore.Build.blueprint enc c k q w x
ATSPCore.Build.count_bp (O : Type) [Fintype O] [ATSPCore.Emit.Enum O] (k q w : ℕ) :
  (ATSPCore.Emit.Enum.items (ATSPCore.Build.Bp O k q w)).length = k * (9 + 2 * q + 2 * w) + Fintype.card O * (2 + q + w)
ATSPCore.Build.emitCmd_size {C I O : Type} {k w : ℕ} [Fintype I] [Fintype O] [ATSPCore.Emit.Enum I]
  [ATSPCore.Emit.Enum O] (q : ℕ) (bpc : ATSPCore.Build.Bp O k q w → C) (clc : ATSPCore.Build.Code I O k → C)
  (enc : I → ℕ) :
  (ATSPCore.Build.emitCmd q w bpc clc enc).size ≤
    ATSPCore.Meter.netSize (Fintype.card I) (Fintype.card O) k * (max (2 * w + 7) (2 * q + 5) + 1) + 1
ATSPCore.Build.writeNet {C I O : Type} [Fintype I] [Fintype O] [ATSPCore.Emit.Enum I] [ATSPCore.Emit.Enum O]
  (c : ATSPCore.Circuit.Net I O) (k q w : ℕ) (num : I → Fin q → C) (bpc : ATSPCore.Build.Bp O k q w → C) :
  ATSPCore.Cells.Cmd C
ATSPCore.Build.writeNet_uses {C I O : Type} [Fintype I] [Fintype O] [ATSPCore.Emit.Enum I] [ATSPCore.Emit.Enum O]
  (c : ATSPCore.Circuit.Net I O) (k q w : ℕ) (num : I → Fin q → C) (bpc : ATSPCore.Build.Bp O k q w → C) {Q : C → Prop}
  (hb : ∀ (x : ATSPCore.Build.Bp O k q w), Q (bpc x)) (hn : ∀ (i : I) (b : Fin q), Q (num i b)) :
  ATSPCore.Cells.Cmd.Uses Q (ATSPCore.Build.writeNet c k q w num bpc)
ATSPCore.Build.writeNet_size {C I O : Type} [Fintype I] [Fintype O] [ATSPCore.Emit.Enum I] [ATSPCore.Emit.Enum O]
  (c : ATSPCore.Circuit.Net I O) (k q w : ℕ) (num : I → Fin q → C) (bpc : ATSPCore.Build.Bp O k q w → C) :
  (ATSPCore.Build.writeNet c k q w num bpc).size ≤ (k * (9 + 2 * q + 2 * w) + Fintype.card O * (2 + q + w)) * 4 + 1
ATSPCore.Build.writeNet_run {C I O : Type} [DecidableEq I] [DecidableEq O] [DecidableEq C] [Fintype I] [Fintype O]
  [ATSPCore.Emit.Enum I] [ATSPCore.Emit.Enum O] (c : ATSPCore.Circuit.Net I O) (k q w : ℕ) (enc : I → ℕ)
  (num : I → Fin q → C) (bpc : ATSPCore.Build.Bp O k q w → C)
  (inj : ∀ (x y : ATSPCore.Build.Bp O k q w), bpc x = bpc y → x = y)
  (far : ∀ (i : I) (b : Fin q) (x : ATSPCore.Build.Bp O k q w), num i b ≠ bpc x) (s : ATSPCore.Cells.Store C)
  (hnum : ∀ (i : I) (b : Fin q), s (num i b) = ATSPCore.Build.bit (↑b) (enc i)) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Build.writeNet c k q w num bpc) s s' t ∧
      t ≤ k * (9 + 2 * q + 2 * w) + Fintype.card O * (2 + q + w) ∧
        (∀ (x : ATSPCore.Build.Bp O k q w), s' (bpc x) = ATSPCore.Build.blueprint enc c k q w x) ∧
          ∀ (z : C), (∀ (x : ATSPCore.Build.Bp O k q w), bpc x ≠ z) → s' z = s z
ATSPCore.Build.numbersCmd {C I : Type} {q : ℕ} [Fintype I] [ATSPCore.Emit.Enum I] (enc : I → ℕ) (nc : I × Fin q → C) :
  ATSPCore.Cells.Cmd C
ATSPCore.Build.count_numbers {I : Type} {q : ℕ} [Fintype I] [ATSPCore.Emit.Enum I] :
  (ATSPCore.Emit.Enum.items (I × Fin q)).length = Fintype.card I * q
ATSPCore.Build.numbersCmd_run {C I : Type} [DecidableEq I] {q : ℕ} [DecidableEq C] [Fintype I] [ATSPCore.Emit.Enum I]
  (enc : I → ℕ) (nc : I × Fin q → C) (inj : ∀ (x y : I × Fin q), nc x = nc y → x = y) (s : ATSPCore.Cells.Store C) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Build.numbersCmd enc nc) s s' t ∧
      t ≤ Fintype.card I * q ∧
        (∀ (i : I) (b : Fin q), s' (nc (i, b)) = ATSPCore.Build.bit (↑b) (enc i)) ∧
          ∀ (z : C), (∀ (x : I × Fin q), nc x ≠ z) → s' z = s z
ATSPCore.Build.assembleCmd {C I O : Type} [Fintype I] [Fintype O] [ATSPCore.Emit.Enum I] [ATSPCore.Emit.Enum O]
  (enc : I → ℕ) (c : ATSPCore.Circuit.Net I O) (k q w : ℕ) (nc : I × Fin q → C) (bpc : ATSPCore.Build.Bp O k q w → C)
  (clc : ATSPCore.Build.Code I O k → C) : ATSPCore.Cells.Cmd C
ATSPCore.Build.buildTime (i o k q w : ℕ) : ℕ
ATSPCore.Build.assembleCmd_run {C I O : Type} [DecidableEq I] [DecidableEq C] [Fintype I] [ATSPCore.Emit.Enum I]
  [DecidableEq O] [Fintype O] [ATSPCore.Emit.Enum O] (c : ATSPCore.Circuit.Net I O) (k q w : ℕ) (enc : I → ℕ)
  (henc : ∀ (i : I), enc i < 2 ^ q) (hinj : Function.Injective enc) (hk : c.ops.length ≤ k) (hw : k ≤ 2 ^ w)
  (nc : I × Fin q → C) (bpc : ATSPCore.Build.Bp O k q w → C) (clc : ATSPCore.Build.Code I O k → C)
  (hnc : ∀ (x y : I × Fin q), nc x = nc y → x = y) (hbpc : ∀ (x y : ATSPCore.Build.Bp O k q w), bpc x = bpc y → x = y)
  (hclc : ∀ (x y : ATSPCore.Build.Code I O k), clc x = clc y → x = y)
  (nb : ∀ (p : I × Fin q) (x : ATSPCore.Build.Bp O k q w), nc p ≠ bpc x)
  (nl : ∀ (p : I × Fin q) (y : ATSPCore.Build.Code I O k), nc p ≠ clc y)
  (bl : ∀ (x : ATSPCore.Build.Bp O k q w) (y : ATSPCore.Build.Code I O k), bpc x ≠ clc y) (s : ATSPCore.Cells.Store C) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Build.assembleCmd enc c k q w nc bpc clc) s s' t ∧
      t ≤ ATSPCore.Build.buildTime (Fintype.card I) (Fintype.card O) k q w ∧
        (∀ (i : I) (b : Fin q), s' (nc (i, b)) = ATSPCore.Build.bit (↑b) (enc i)) ∧
          (∀ (x : ATSPCore.Build.Bp O k q w), s' (bpc x) = ATSPCore.Build.blueprint enc c k q w x) ∧
            (∀ (y : ATSPCore.Build.Code I O k), s' (clc y) = ATSPCore.Meter.image k c y) ∧
              ∀ (z : C),
                (∀ (p : I × Fin q), z ≠ nc p) →
                  (∀ (x : ATSPCore.Build.Bp O k q w), z ≠ bpc x) →
                    (∀ (y : ATSPCore.Build.Code I O k), z ≠ clc y) → s' z = s z
ATSPCore.Build.assembler {I O : Type} [Fintype I] [Fintype O] [ATSPCore.Emit.Enum I] [ATSPCore.Emit.Enum O]
  (enc : I → ℕ) (c : ATSPCore.Circuit.Net I O) (k q w : ℕ) : ATSPCore.Cells.Cmd (ATSPCore.Build.AsmRoom I O k q w)
ATSPCore.Build.cell_assemble {I O : Type} [DecidableEq I] [Fintype I] [ATSPCore.Emit.Enum I] [DecidableEq O] [Fintype O]
  [ATSPCore.Emit.Enum O] (c : ATSPCore.Circuit.Net I O) (k q w : ℕ) (enc : I → ℕ) (henc : ∀ (i : I), enc i < 2 ^ q)
  (hinj : Function.Injective enc) (hk : c.ops.length ≤ k) (hw : k ≤ 2 ^ w)
  (s : ATSPCore.Cells.Store (ATSPCore.Build.AsmRoom I O k q w)) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Build.assembler enc c k q w) s s' t ∧
      t ≤ ATSPCore.Build.buildTime (Fintype.card I) (Fintype.card O) k q w ∧
        (∀ (i : I) (b : Fin q), s' (Sum.inl (i, b)) = ATSPCore.Build.bit (↑b) (enc i)) ∧
          (∀ (x : ATSPCore.Build.Bp O k q w), s' (Sum.inr (Sum.inl x)) = ATSPCore.Build.blueprint enc c k q w x) ∧
            (∀ (y : ATSPCore.Build.Code I O k), s' (Sum.inr (Sum.inr y)) = ATSPCore.Meter.image k c y) ∧
              ∀ (z : I × Fin q ⊕ ATSPCore.Build.Bp O k q w ⊕ ATSPCore.Build.Code I O k),
                (∀ (p : I × Fin q), z ≠ Sum.inl p) →
                  (∀ (x : ATSPCore.Build.Bp O k q w), z ≠ Sum.inr (Sum.inl x)) →
                    (∀ (y : ATSPCore.Build.Code I O k), z ≠ Sum.inr (Sum.inr y)) → s' z = s z
ATSPCore.Build.assembler_cells {I O : Type} [DecidableEq I] [Fintype I] [DecidableEq O] [Fintype O]
  [ATSPCore.Emit.Enum I] [ATSPCore.Emit.Enum O] (enc : I → ℕ) (c : ATSPCore.Circuit.Net I O) (k q w : ℕ)
  {Q : ATSPCore.Build.AsmRoom I O k q w → Prop} (hn : ∀ (p : I × Fin q), Q (Sum.inl p))
  (hb : ∀ (x : ATSPCore.Build.Bp O k q w), Q (Sum.inr (Sum.inl x)))
  (hc : ∀ (y : ATSPCore.Build.Code I O k), Q (Sum.inr (Sum.inr y))) (z : ATSPCore.Build.AsmRoom I O k q w)
  (hz : z ∈ (ATSPCore.Build.assembler enc c k q w).cells) : Q z
ATSPCore.Build.assembler_size {I O : Type} [Fintype I] [DecidableEq O] [Fintype O] [ATSPCore.Emit.Enum I]
  [ATSPCore.Emit.Enum O] (enc : I → ℕ) (c : ATSPCore.Circuit.Net I O) (k q w : ℕ) :
  (ATSPCore.Build.assembler enc c k q w).size ≤
    (Fintype.card I * q + (k * (9 + 2 * q + 2 * w) + Fintype.card O * (2 + q + w))) * 4 +
        (ATSPCore.Meter.netSize (Fintype.card I) (Fintype.card O) k * (max (2 * w + 7) (2 * q + 5) + 1) + 1) +
      4
ATSPCore.Build.linear_le_pow5 (c d M : ℕ) (hc : c ≤ 16) (hd : d ≤ 32) : c * M + d ≤ (M + 2) ^ 5
ATSPCore.Build.buildTime_le (i o k : ℕ) :
  ATSPCore.Build.buildTime i o k (Nat.clog 2 i) (Nat.clog 2 k) ≤ (max i (max o k) + 2) ^ 6
ATSPCore.Build.Assembled {I O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O] [ATSPCore.Emit.Enum I]
  [ATSPCore.Emit.Enum O] (c : ATSPCore.Circuit.Net I O) (k : ℕ) : Prop
ATSPCore.Build.assembled_of_size {I O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O]
  [ATSPCore.Emit.Enum I] [ATSPCore.Emit.Enum O] (c : ATSPCore.Circuit.Net I O) (k : ℕ) (hk : c.ops.length ≤ k) :
  ATSPCore.Build.Assembled c k
ATSPCore.Build.Assembled.sixth {I O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O]
  [ATSPCore.Emit.Enum I] [ATSPCore.Emit.Enum O] {c : ATSPCore.Circuit.Net I O} {k : ℕ}
  (h : ATSPCore.Build.Assembled c k)
  (s : ATSPCore.Cells.Store (ATSPCore.Build.AsmRoom I O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k))) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Build.assembler ATSPCore.Build.index c k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k))
        s s' t ∧
      t ≤ (max (Fintype.card I) (max (Fintype.card O) k) + 2) ^ 6 ∧
        (∀ (y : ATSPCore.Build.Code I O k), s' (Sum.inr (Sum.inr y)) = ATSPCore.Meter.image k c y) ∧
          ∀
            (z :
              I × Fin (Nat.clog 2 (Fintype.card I)) ⊕
                ATSPCore.Build.Bp O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k) ⊕ ATSPCore.Build.Code I O k),
            (∀ (p : I × Fin (Nat.clog 2 (Fintype.card I))), z ≠ Sum.inl p) →
              (∀ (x : ATSPCore.Build.Bp O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)), z ≠ Sum.inr (Sum.inl x)) →
                (∀ (y : ATSPCore.Build.Code I O k), z ≠ Sum.inr (Sum.inr y)) → s' z = s z
ATSPCore.Build.Assembled.unique {I O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O]
  [ATSPCore.Emit.Enum I] [ATSPCore.Emit.Enum O] {c : ATSPCore.Circuit.Net I O} {k : ℕ} (hk : c.ops.length ≤ k)
  (s : ATSPCore.Cells.Store (ATSPCore.Build.AsmRoom I O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k))) :
  ∃ s',
    (∀ (y : ATSPCore.Build.Code I O k), s' (Sum.inr (Sum.inr y)) = ATSPCore.Meter.image k c y) ∧
      ∀ (d : ATSPCore.Circuit.Net I O),
        d.ops.length ≤ k → (ATSPCore.Meter.image k d = fun y => s' (Sum.inr (Sum.inr y))) → d = c
ATSPCore.Build.Assembled.cells {I O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O]
  [ATSPCore.Emit.Enum I] [ATSPCore.Emit.Enum O] (c : ATSPCore.Circuit.Net I O) (k : ℕ)
  {Q : ATSPCore.Build.AsmRoom I O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k) → Prop}
  (hn : ∀ (p : I × Fin (Nat.clog 2 (Fintype.card I))), Q (Sum.inl p))
  (hb : ∀ (x : ATSPCore.Build.Bp O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)), Q (Sum.inr (Sum.inl x)))
  (hc : ∀ (y : ATSPCore.Build.Code I O k), Q (Sum.inr (Sum.inr y)))
  (z : ATSPCore.Build.AsmRoom I O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k))
  (hz : z ∈ (ATSPCore.Build.assembler ATSPCore.Build.index c k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)).cells) :
  Q z
ATSPCore.Build.assembled_cand {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b k a : ℕ) :
  ATSPCore.Build.Assembled (ATSPCore.Circuit.candNet V I b k a) (ATSPCore.Circuit.candCost (Fintype.card V) k a b)
ATSPCore.Build.assembled_typed {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {T : Type} [DecidableEq T] (r : V → T) (b : ℕ) :
  ATSPCore.Build.Assembled (ATSPCore.Circuit.typedNet V I r b)
    (ATSPCore.Circuit.gOracleCost (Fintype.card V) (ATSPCore.Circuit.typedCost (Fintype.card V) b))
ATSPCore.Build.assembled_oracle {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b L : ℕ) :
  ATSPCore.Build.Assembled (ATSPCore.Circuit.oracleNet V I b L)
    (ATSPCore.Circuit.obstructionGates (Fintype.card V) (Fintype.card I) b L)
ATSPCore.Build.assembled_detect {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b : ℕ) :
  ATSPCore.Build.Assembled (ATSPCore.Meter.detectNet V I b)
    (Fintype.card (V × V) * ATSPCore.Circuit.testCost (Fintype.card I) b)
ATSPCore.Build.assembled_wiring {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b : ℕ) :
  ATSPCore.Build.Assembled (ATSPCore.Emit.wiring V I b) (Fintype.card (ATSPCore.Emit.Outlet V I b) * 6)
ATSPCore.Build.assembled_match {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b : ℕ) :
  ATSPCore.Build.Assembled (ATSPCore.Chip.matchNet V I b) (ATSPCore.Chip.matchGates (Fintype.card V) (Fintype.card I) b)
ATSPCore.Build.assembled_guard {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (L : ℕ) :
  ATSPCore.Build.Assembled (ATSPCore.Guard.guardNet V I L) (ATSPCore.Guard.guardProgram V I L).net.ops.length
ATSPCore.Build.assembled_plus (b : ℕ) : ATSPCore.Build.Assembled (ATSPCore.Circuit.plusNet b) (ATSPCore.Build.sumSize b)
ATSPCore.Build.assembled_least (b : ℕ) :
  ATSPCore.Build.Assembled (ATSPCore.Circuit.leastNet b) (ATSPCore.Build.minSize b)
ATSPCore.Build.assembled_arithmetic (b : ℕ) (c : ATSPCore.Circuit.Arithmetic b) :
  ATSPCore.Build.Assembled c.plus (ATSPCore.Circuit.scalarGates b) ∧
    ATSPCore.Build.Assembled c.least (ATSPCore.Circuit.scalarGates b)
ATSPCore.Build.assembled_step {V : Type} [Fintype V] [ATSPCore.Emit.Enum V] [DecidableEq V] :
  ATSPCore.Build.Assembled (ATSPCore.Meter.Pick.stepProgram V).net (ATSPCore.Build.stepSize (Fintype.card V))
ATSPCore.Build.assembled_guess {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b a : ℕ) :
  ATSPCore.Build.Assembled (ATSPCore.Circuit.guessNet V I b a)
    (ATSPCore.Circuit.gOracleCost (Fintype.card V) (ATSPCore.Circuit.guessCost (Fintype.card V) a b))
ATSPCore.Build.exists_of_map_inl {α β γ : Type} {o : Option (α × β)} {d : α × β ⊕ γ}
  (h : Option.map Sum.inl o = some d) : ∃ p, o = some p ∧ d = Sum.inl p
ATSPCore.Build.nodeCell {A C : Type} {q v : ℕ} (num : A → Fin q → Option C) (n : ATSPCore.Build.Node A) :
  ATSPCore.Build.NodeCells q v → ATSPCore.Cells.Sources C
ATSPCore.Build.freeCell {C : Type} {q v : ℕ} : ATSPCore.Build.NodeCells q v → ATSPCore.Cells.Sources C
ATSPCore.Build.treeCell {A C : Type} (k q v : ℕ) (num : A → Fin q → Option C) (p : ATSPCore.Cells.Cmd A) :
  ATSPCore.Build.TBp k q v → ATSPCore.Cells.Sources C
ATSPCore.Build.nodeCell_number {A C : Type} {q v : ℕ} (num : A → Fin q → Option C) (n : ATSPCore.Build.Node A)
  (i : ATSPCore.Build.Pos) (a : A) (b : Fin q) (h : n.cellAt i = some a) :
  ATSPCore.Build.nodeCell num n (Sum.inr (Sum.inr (Sum.inl (i, b)))) = Sum.inr (num a b).toList
ATSPCore.Build.nodeCell_none {A C : Type} {q v : ℕ} (num : A → Fin q → Option C) (n : ATSPCore.Build.Node A)
  (i : ATSPCore.Build.Pos) (b : Fin q) (h : n.cellAt i = none) :
  ATSPCore.Build.nodeCell num n (Sum.inr (Sum.inr (Sum.inl (i, b)))) = Sum.inl false
ATSPCore.Build.nodeCell_time {A C : Type} {q v : ℕ} (num : A → Fin q → Option C) (n : ATSPCore.Build.Node A)
  (x : ATSPCore.Build.NodeCells q v) : ATSPCore.Cells.sourceTime (ATSPCore.Build.nodeCell num n x) = 1
ATSPCore.Build.nodeCell_cells {A C : Type} {q v : ℕ} {num : A → Fin q → Option C} {n : ATSPCore.Build.Node A}
  {x : ATSPCore.Build.NodeCells q v} {d : C} (h : d ∈ ATSPCore.Cells.sourceCells (ATSPCore.Build.nodeCell num n x)) :
  ∃ i a b, n.cellAt i = some a ∧ num a b = some d
ATSPCore.Build.nodeCell_bits {A C : Type} (n : ATSPCore.Build.Node A) (q v : ℕ) (idx : A → ℕ)
  (num : A → Fin q → Option C) (s : ATSPCore.Cells.Store C)
  (hnum :
    ∀ (i : ATSPCore.Build.Pos) (a : A),
      n.cellAt i = some a → ∀ (b : Fin q), Option.map s (num a b) = some (ATSPCore.Build.bit (↑b) (idx a)))
  (x : ATSPCore.Build.NodeCells q v) :
  ATSPCore.Cells.sourceValue s (ATSPCore.Build.nodeCell num n x) = ATSPCore.Build.nodeCells q v idx n x
ATSPCore.Build.treeCell_slot {A C : Type} {k q v : ℕ} {num : A → Fin q → Option C} {p : ATSPCore.Cells.Cmd A}
  {j : Fin k} {n : ATSPCore.Build.Node A} (e : (ATSPCore.Build.nodes p)[↑j]? = some n)
  (y : ATSPCore.Build.NodeCells q v) : ATSPCore.Build.treeCell k q v num p (j, y) = ATSPCore.Build.nodeCell num n y
ATSPCore.Build.treeCell_free {A C : Type} {k q v : ℕ} {num : A → Fin q → Option C} {p : ATSPCore.Cells.Cmd A}
  {j : Fin k} (e : (ATSPCore.Build.nodes p)[↑j]? = none) (y : ATSPCore.Build.NodeCells q v) :
  ATSPCore.Build.treeCell k q v num p (j, y) = ATSPCore.Build.freeCell y
ATSPCore.Build.treeCell_time {A C : Type} (k q v : ℕ) (num : A → Fin q → Option C) (p : ATSPCore.Cells.Cmd A)
  (x : ATSPCore.Build.TBp k q v) : ATSPCore.Cells.sourceTime (ATSPCore.Build.treeCell k q v num p x) = 1
ATSPCore.Build.treeCell_cells {A C : Type} {k q v : ℕ} {num : A → Fin q → Option C} {p : ATSPCore.Cells.Cmd A}
  {x : ATSPCore.Build.TBp k q v} {d : C} (h : d ∈ ATSPCore.Cells.sourceCells (ATSPCore.Build.treeCell k q v num p x)) :
  ∃ n ∈ ATSPCore.Build.nodes p, ∃ i a b, n.cellAt i = some a ∧ num a b = some d
ATSPCore.Build.treeCell_bits {A C : Type} (k q v : ℕ) (p : ATSPCore.Cells.Cmd A) (idx : A → ℕ)
  (num : A → Fin q → Option C) (s : ATSPCore.Cells.Store C)
  (hnum :
    ∀ n ∈ ATSPCore.Build.nodes p,
      ∀ (i : ATSPCore.Build.Pos) (a : A),
        n.cellAt i = some a → ∀ (b : Fin q), Option.map s (num a b) = some (ATSPCore.Build.bit (↑b) (idx a)))
  (x : ATSPCore.Build.TBp k q v) :
  ATSPCore.Cells.sourceValue s (ATSPCore.Build.treeCell k q v num p x) = ATSPCore.Build.treeBlueprint k q v idx p x
ATSPCore.Build.count_tbp (k q v : ℕ) :
  (ATSPCore.Emit.Enum.items (ATSPCore.Build.TBp k q v)).length = k * (9 + 3 * q + v)
ATSPCore.Build.writeTree {A C : Type} (k q v : ℕ) (num : A → Fin q → Option C) (p : ATSPCore.Cells.Cmd A)
  (bpc : ATSPCore.Build.TBp k q v → C) : ATSPCore.Cells.Cmd C
ATSPCore.Build.writeTree_uses {A C : Type} [DecidableEq C] (k q v : ℕ) (num : A → Fin q → Option C)
  (p : ATSPCore.Cells.Cmd A) (bpc : ATSPCore.Build.TBp k q v → C) {Q : C → Prop}
  (hb : ∀ (x : ATSPCore.Build.TBp k q v), Q (bpc x)) (hn : ∀ (a : A) (b : Fin q) (d : C), num a b = some d → Q d) :
  ATSPCore.Cells.Cmd.Uses Q (ATSPCore.Build.writeTree k q v num p bpc)
ATSPCore.Build.writeTree_size {A C : Type} [DecidableEq C] (k q v : ℕ) (num : A → Fin q → Option C)
  (p : ATSPCore.Cells.Cmd A) (bpc : ATSPCore.Build.TBp k q v → C) :
  (ATSPCore.Build.writeTree k q v num p bpc).size ≤ k * (9 + 3 * q + v) * 4 + 1
ATSPCore.Build.writeTree_run {A C : Type} [DecidableEq C] (k q v : ℕ) (p : ATSPCore.Cells.Cmd A) (idx : A → ℕ)
  (num : A → Fin q → Option C) (bpc : ATSPCore.Build.TBp k q v → C)
  (inj : ∀ (x y : ATSPCore.Build.TBp k q v), bpc x = bpc y → x = y)
  (far : ∀ (a : A) (b : Fin q) (d : C), num a b = some d → ∀ (x : ATSPCore.Build.TBp k q v), d ≠ bpc x)
  (s : ATSPCore.Cells.Store C)
  (hnum :
    ∀ n ∈ ATSPCore.Build.nodes p,
      ∀ (i : ATSPCore.Build.Pos) (a : A),
        n.cellAt i = some a → ∀ (b : Fin q), Option.map s (num a b) = some (ATSPCore.Build.bit (↑b) (idx a))) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Build.writeTree k q v num p bpc) s s' t ∧
      t ≤ k * (9 + 3 * q + v) ∧
        (∀ (x : ATSPCore.Build.TBp k q v), s' (bpc x) = ATSPCore.Build.treeBlueprint k q v idx p x) ∧
          ∀ (z : C), (∀ (x : ATSPCore.Build.TBp k q v), bpc x ≠ z) → s' z = s z
ATSPCore.Build.lineNumbersCmd {C : Type} {q r : ℕ} (numOf : Fin r → ℕ) (nc : Fin r × Fin q → C) : ATSPCore.Cells.Cmd C
ATSPCore.Build.count_lineNumbers {q r : ℕ} : (ATSPCore.Emit.Enum.items (Fin r × Fin q)).length = r * q
ATSPCore.Build.lineNumbersCmd_run {C : Type} {q r : ℕ} [DecidableEq C] (numOf : Fin r → ℕ) (nc : Fin r × Fin q → C)
  (inj : ∀ (x y : Fin r × Fin q), nc x = nc y → x = y) (s : ATSPCore.Cells.Store C) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Build.lineNumbersCmd numOf nc) s s' t ∧
      t ≤ r * q ∧
        (∀ (e : Fin r) (b : Fin q), s' (nc (e, b)) = ATSPCore.Build.bit (↑b) (numOf e)) ∧
          ∀ (z : C), (∀ (x : Fin r × Fin q), nc x ≠ z) → s' z = s z
ATSPCore.Build.lineNumbersCmd_size {C : Type} {q r : ℕ} (numOf : Fin r → ℕ) (nc : Fin r × Fin q → C) :
  (ATSPCore.Build.lineNumbersCmd numOf nc).size ≤ r * q * 4 + 1
ATSPCore.Build.treeAssembleCmd {A C : Type} {r : ℕ} (numOf : Fin r → ℕ) (k q v : ℕ) (num : A → Fin q → Option C)
  (p : ATSPCore.Cells.Cmd A) (nc : Fin r × Fin q → C) (bpc : ATSPCore.Build.TBp k q v → C)
  (clc : ATSPCore.Build.TCode k v r → C) : ATSPCore.Cells.Cmd C
ATSPCore.Build.treeBuildTime (r k q v : ℕ) : ℕ
ATSPCore.Build.treeBuildTime_le (r k v : ℕ) :
  ATSPCore.Build.treeBuildTime r k (Nat.clog 2 (r + 1)) v ≤ (max r (max k (v + 1)) + 2) ^ 6
ATSPCore.Build.treeAssembleCmd_run {A C : Type} [DecidableEq A] [DecidableEq C] {k q v r : ℕ} (p : ATSPCore.Cells.Cmd A)
  (lay : Fin r → A) (idx : A → ℕ) (hsep : ∀ (e e' : Fin r), idx (lay e) = idx (lay e') → lay e = lay e')
  (hpos : ∀ (e : Fin r), 0 < idx (lay e)) (hlt : ∀ (e : Fin r), idx (lay e) < 2 ^ q)
  (hat : ∀ n ∈ ATSPCore.Build.nodes p, ∀ (i : ATSPCore.Build.Pos) (a : A), n.cellAt i = some a → ∃ e, lay e = a)
  (num : A → Fin q → Option C) (nc : Fin r × Fin q → C) (bpc : ATSPCore.Build.TBp k q v → C)
  (clc : ATSPCore.Build.TCode k v r → C) (hnc : ∀ (x y : Fin r × Fin q), nc x = nc y → x = y)
  (hbpc : ∀ (x y : ATSPCore.Build.TBp k q v), bpc x = bpc y → x = y)
  (hclc : ∀ (x y : ATSPCore.Build.TCode k v r), clc x = clc y → x = y)
  (nb : ∀ (e : Fin r) (b : Fin q) (x : ATSPCore.Build.TBp k q v), nc (e, b) ≠ bpc x)
  (nl : ∀ (e : Fin r) (b : Fin q) (y : ATSPCore.Build.TCode k v r), nc (e, b) ≠ clc y)
  (bl : ∀ (x : ATSPCore.Build.TBp k q v) (y : ATSPCore.Build.TCode k v r), bpc x ≠ clc y)
  (hnum : ∀ (e : Fin r) (a : A), lay e = a → ∀ (b : Fin q), num a b = some (nc (e, b)))
  (far : ∀ (a : A) (b : Fin q) (d : C), num a b = some d → ∀ (x : ATSPCore.Build.TBp k q v), d ≠ bpc x)
  (s : ATSPCore.Cells.Store C) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Build.treeAssembleCmd (fun e => idx (lay e)) k q v num p nc bpc clc) s s' t ∧
      t ≤ ATSPCore.Build.treeBuildTime r k q v ∧
        (∀ (e : Fin r) (b : Fin q), s' (nc (e, b)) = ATSPCore.Build.bit (↑b) (idx (lay e))) ∧
          (∀ (x : ATSPCore.Build.TBp k q v), s' (bpc x) = ATSPCore.Build.treeBlueprint k q v idx p x) ∧
            (∀ (y : ATSPCore.Build.TCode k v r), s' (clc y) = ATSPCore.Build.treeImage k v lay p y) ∧
              ∀ (z : C),
                (∀ (e : Fin r × Fin q), z ≠ nc e) →
                  (∀ (x : ATSPCore.Build.TBp k q v), z ≠ bpc x) →
                    (∀ (y : ATSPCore.Build.TCode k v r), z ≠ clc y) → s' z = s z
ATSPCore.Build.treeAssembler {A : Type} (k q v r : ℕ) (numOf : Fin r → ℕ) (num : A → Fin q → Option (Fin r × Fin q))
  (p : ATSPCore.Cells.Cmd A) : ATSPCore.Cells.Cmd (ATSPCore.Build.AsmTreeRoom k q v r)
ATSPCore.Build.cell_treeAssemble {A : Type} [DecidableEq A] {k q v r : ℕ} (p : ATSPCore.Cells.Cmd A) (lay : Fin r → A)
  (idx : A → ℕ) (hsep : ∀ (e e' : Fin r), idx (lay e) = idx (lay e') → lay e = lay e')
  (hpos : ∀ (e : Fin r), 0 < idx (lay e)) (hlt : ∀ (e : Fin r), idx (lay e) < 2 ^ q)
  (hat : ∀ n ∈ ATSPCore.Build.nodes p, ∀ (i : ATSPCore.Build.Pos) (a : A), n.cellAt i = some a → ∃ e, lay e = a)
  (num : A → Fin q → Option (Fin r × Fin q))
  (hnum : ∀ (e : Fin r) (a : A), lay e = a → ∀ (b : Fin q), num a b = some (e, b))
  (s : ATSPCore.Cells.Store (ATSPCore.Build.AsmTreeRoom k q v r)) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Build.treeAssembler k q v r (fun e => idx (lay e)) num p) s s' t ∧
      t ≤ ATSPCore.Build.treeBuildTime r k q v ∧
        (∀ (e : Fin r) (b : Fin q), s' (Sum.inl (e, b)) = ATSPCore.Build.bit (↑b) (idx (lay e))) ∧
          (∀ (x : ATSPCore.Build.TBp k q v), s' (Sum.inr (Sum.inl x)) = ATSPCore.Build.treeBlueprint k q v idx p x) ∧
            (∀ (y : ATSPCore.Build.TCode k v r), s' (Sum.inr (Sum.inr y)) = ATSPCore.Build.treeImage k v lay p y) ∧
              ∀ (z : Fin r × Fin q ⊕ ATSPCore.Build.TBp k q v ⊕ ATSPCore.Build.TCode k v r),
                (∀ (e : Fin r × Fin q), z ≠ Sum.inl e) →
                  (∀ (x : ATSPCore.Build.TBp k q v), z ≠ Sum.inr (Sum.inl x)) →
                    (∀ (y : ATSPCore.Build.TCode k v r), z ≠ Sum.inr (Sum.inr y)) → s' z = s z
ATSPCore.Build.treeAssembler_cells {A : Type} (k q v r : ℕ) (numOf : Fin r → ℕ)
  (num : A → Fin q → Option (Fin r × Fin q)) (p : ATSPCore.Cells.Cmd A) {Q : ATSPCore.Build.AsmTreeRoom k q v r → Prop}
  (hn : ∀ (e : Fin r × Fin q), Q (Sum.inl e)) (hb : ∀ (x : ATSPCore.Build.TBp k q v), Q (Sum.inr (Sum.inl x)))
  (hc : ∀ (y : ATSPCore.Build.TCode k v r), Q (Sum.inr (Sum.inr y))) (z : ATSPCore.Build.AsmTreeRoom k q v r)
  (hz : z ∈ (ATSPCore.Build.treeAssembler k q v r numOf num p).cells) : Q z
ATSPCore.Build.treeAssembler_size {A : Type} (k q v r : ℕ) (numOf : Fin r → ℕ)
  (num : A → Fin q → Option (Fin r × Fin q)) (p : ATSPCore.Cells.Cmd A) :
  (ATSPCore.Build.treeAssembler k q v r numOf num p).size ≤
    (r * q + k * (9 + 3 * q + v)) * 4 + (ATSPCore.Build.treeCount r k v * (2 * q + 4) + 1) + 4
ATSPCore.Build.roomNumber.{u_1} {A : Type u_1} [DecidableEq A] (S : Finset A) (q : ℕ) (a : A) (b : Fin q) :
  Option (Fin S.card × Fin q)
ATSPCore.Build.roomNumber_line {A : Type} [DecidableEq A] (S : Finset A) (q : ℕ) (e : Fin S.card) (b : Fin q) :
  ATSPCore.Build.roomNumber S q (ATSPCore.Build.lineCell S e) b = some (e, b)
ATSPCore.Build.TreeAssembled {A : Type} [DecidableEq A] (p : ATSPCore.Cells.Cmd A) (S : Finset A) (k v : ℕ) : Prop
ATSPCore.Build.treeAssembled_of_size {A : Type} [DecidableEq A] (p : ATSPCore.Cells.Cmd A) (S : Finset A)
  (hsub : p.cells ⊆ S) (k v : ℕ) : ATSPCore.Build.TreeAssembled p S k v
ATSPCore.Build.TreeAssembled.sixth {A : Type} [DecidableEq A] {p : ATSPCore.Cells.Cmd A} {S : Finset A} {k v : ℕ}
  (h : ATSPCore.Build.TreeAssembled p S k v)
  (s : ATSPCore.Cells.Store (ATSPCore.Build.AsmTreeRoom k (Nat.clog 2 (S.card + 1)) v S.card)) :
  ∃ s' t,
    ATSPCore.Cells.Runs
        (ATSPCore.Build.treeAssembler k (Nat.clog 2 (S.card + 1)) v S.card
          (fun e => ATSPCore.Build.cellIndex S (ATSPCore.Build.lineCell S e))
          (ATSPCore.Build.roomNumber S (Nat.clog 2 (S.card + 1))) p)
        s s' t ∧
      t ≤ (max S.card (max k (v + 1)) + 2) ^ 6 ∧
        (∀ (y : ATSPCore.Build.TCode k v S.card),
            s' (Sum.inr (Sum.inr y)) = ATSPCore.Build.treeImage k v (ATSPCore.Build.lineCell S) p y) ∧
          ∀
            (z :
              Fin S.card × Fin (Nat.clog 2 (S.card + 1)) ⊕
                ATSPCore.Build.TBp k (Nat.clog 2 (S.card + 1)) v ⊕ ATSPCore.Build.TCode k v S.card),
            (∀ (e : Fin S.card × Fin (Nat.clog 2 (S.card + 1))), z ≠ Sum.inl e) →
              (∀ (x : ATSPCore.Build.TBp k (Nat.clog 2 (S.card + 1)) v), z ≠ Sum.inr (Sum.inl x)) →
                (∀ (y : ATSPCore.Build.TCode k v S.card), z ≠ Sum.inr (Sum.inr y)) → s' z = s z
ATSPCore.Build.TreeAssembled.unique {A : Type} [DecidableEq A] {p : ATSPCore.Cells.Cmd A} {S : Finset A} {k v : ℕ}
  (h : ATSPCore.Build.TreeAssembled p S k v) (hk : p.size ≤ k) (hv : p.top ≤ 2 ^ v)
  (s : ATSPCore.Cells.Store (ATSPCore.Build.AsmTreeRoom k (Nat.clog 2 (S.card + 1)) v S.card)) :
  ∃ s',
    (∀ (y : ATSPCore.Build.TCode k v S.card),
        s' (Sum.inr (Sum.inr y)) = ATSPCore.Build.treeImage k v (ATSPCore.Build.lineCell S) p y) ∧
      ∀ (p'' : ATSPCore.Cells.Cmd A),
        p''.cells ⊆ S →
          p''.size ≤ k →
            p''.top ≤ 2 ^ v →
              (ATSPCore.Build.treeImage k v (ATSPCore.Build.lineCell S) p'' = fun y => s' (Sum.inr (Sum.inr y))) →
                p'' = p
ATSPCore.Build.Assembles {A : Type} [DecidableEq A] (p : ATSPCore.Cells.Cmd A) (R K v : ℕ) : Prop
ATSPCore.Build.LaidOut.assemble {A : Type} [DecidableEq A] {p : ATSPCore.Cells.Cmd A} {R K v : ℕ}
  (h : ATSPCore.Build.LaidOut p R K v) :
  ∃ S,
    S.card ≤ R ∧
      ∀ (s : ATSPCore.Cells.Store (ATSPCore.Build.AsmTreeRoom K (Nat.clog 2 (S.card + 1)) v S.card)),
        ∃ s' t,
          ATSPCore.Cells.Runs
              (ATSPCore.Build.treeAssembler K (Nat.clog 2 (S.card + 1)) v S.card
                (fun e => ATSPCore.Build.cellIndex S (ATSPCore.Build.lineCell S e))
                (ATSPCore.Build.roomNumber S (Nat.clog 2 (S.card + 1))) p)
              s s' t ∧
            t ≤ (max R (max K (v + 1)) + 2) ^ 6 ∧
              (∀ (y : ATSPCore.Build.TCode K v S.card),
                  s' (Sum.inr (Sum.inr y)) = ATSPCore.Build.treeImage K v (ATSPCore.Build.lineCell S) p y) ∧
                ∀
                  (z :
                    Fin S.card × Fin (Nat.clog 2 (S.card + 1)) ⊕
                      ATSPCore.Build.TBp K (Nat.clog 2 (S.card + 1)) v ⊕ ATSPCore.Build.TCode K v S.card),
                  (∀ (e : Fin S.card × Fin (Nat.clog 2 (S.card + 1))), z ≠ Sum.inl e) →
                    (∀ (x : ATSPCore.Build.TBp K (Nat.clog 2 (S.card + 1)) v), z ≠ Sum.inr (Sum.inl x)) →
                      (∀ (y : ATSPCore.Build.TCode K v S.card), z ≠ Sum.inr (Sum.inr y)) → s' z = s z
ATSPCore.Build.LaidOut.assembles {A : Type} [DecidableEq A] {p : ATSPCore.Cells.Cmd A} {R K v : ℕ}
  (h : ATSPCore.Build.LaidOut p R K v) : ATSPCore.Build.Assembles p R K v
ATSPCore.Build.Assembles.run {A : Type} [DecidableEq A] {p : ATSPCore.Cells.Cmd A} {R K v : ℕ}
  (h : ATSPCore.Build.Assembles p R K v) :
  ∃ S,
    S.card ≤ R ∧
      ∀ (s : ATSPCore.Cells.Store (ATSPCore.Build.AsmTreeRoom K (Nat.clog 2 (S.card + 1)) v S.card)),
        ∃ s' t,
          ATSPCore.Cells.Runs
              (ATSPCore.Build.treeAssembler K (Nat.clog 2 (S.card + 1)) v S.card
                (fun e => ATSPCore.Build.cellIndex S (ATSPCore.Build.lineCell S e))
                (ATSPCore.Build.roomNumber S (Nat.clog 2 (S.card + 1))) p)
              s s' t ∧
            t ≤ (max R (max K (v + 1)) + 2) ^ 6 ∧
              (∀ (y : ATSPCore.Build.TCode K v S.card),
                  s' (Sum.inr (Sum.inr y)) = ATSPCore.Build.treeImage K v (ATSPCore.Build.lineCell S) p y) ∧
                ∀
                  (z :
                    Fin S.card × Fin (Nat.clog 2 (S.card + 1)) ⊕
                      ATSPCore.Build.TBp K (Nat.clog 2 (S.card + 1)) v ⊕ ATSPCore.Build.TCode K v S.card),
                  (∀ (e : Fin S.card × Fin (Nat.clog 2 (S.card + 1))), z ≠ Sum.inl e) →
                    (∀ (x : ATSPCore.Build.TBp K (Nat.clog 2 (S.card + 1)) v), z ≠ Sum.inr (Sum.inl x)) →
                      (∀ (y : ATSPCore.Build.TCode K v S.card), z ≠ Sum.inr (Sum.inr y)) → s' z = s z
ATSPCore.Build.inputIs {I : Type} [DecidableEq I] (p : ATSPCore.Circuit.Pin I) (i : I) : Bool
ATSPCore.Build.pinDesc {I : Type} [DecidableEq I] (w : ℕ) (p : ATSPCore.Circuit.Pin I) :
  ATSPCore.Build.PinDesc I w → Bool
ATSPCore.Build.slotDesc {I : Type} [DecidableEq I] (w : ℕ) (r : Option (ATSPCore.Circuit.Instruction I)) :
  ATSPCore.Build.SlotDesc I w → Bool
ATSPCore.Build.description {I O : Type} [DecidableEq I] (c : ATSPCore.Circuit.Net I O) (k w : ℕ) :
  ATSPCore.Build.Desc O I k w → Bool
ATSPCore.Build.descCell {C I : Type} {q w : ℕ} [Fintype I] [ATSPCore.Emit.Enum I] (enc : I → ℕ)
  (dc : ATSPCore.Build.PinDesc I w → C) : ATSPCore.Build.PinCells q w → ATSPCore.Cells.Sources C
ATSPCore.Build.descCell_time {C I : Type} {q w : ℕ} [Fintype I] [ATSPCore.Emit.Enum I] (enc : I → ℕ)
  (dc : ATSPCore.Build.PinDesc I w → C) (x : ATSPCore.Build.PinCells q w) :
  ATSPCore.Cells.sourceTime (ATSPCore.Build.descCell enc dc x) ≤ Fintype.card I + 3
ATSPCore.Build.descCell_cells {C I : Type} {q w : ℕ} [Fintype I] [ATSPCore.Emit.Enum I] {enc : I → ℕ}
  {dc : ATSPCore.Build.PinDesc I w → C} {x : ATSPCore.Build.PinCells q w} {d : C}
  (h : d ∈ ATSPCore.Cells.sourceCells (ATSPCore.Build.descCell enc dc x)) : ∃ y, d = dc y
ATSPCore.Build.descCell_bits {C I : Type} [DecidableEq I] [Fintype I] [ATSPCore.Emit.Enum I] (q w : ℕ) (enc : I → ℕ)
  (dc : ATSPCore.Build.PinDesc I w → C) (s : ATSPCore.Cells.Store C) (p : ATSPCore.Circuit.Pin I)
  (hs : ∀ (x : ATSPCore.Build.PinDesc I w), s (dc x) = ATSPCore.Build.pinDesc w p x) (x : ATSPCore.Build.PinCells q w) :
  ATSPCore.Cells.sourceValue s (ATSPCore.Build.descCell enc dc x) = ATSPCore.Build.pinBits q w enc p x
ATSPCore.Build.slotDescCell {C I : Type} {q w : ℕ} [Fintype I] [ATSPCore.Emit.Enum I] (enc : I → ℕ)
  (dc : ATSPCore.Build.SlotDesc I w → C) : ATSPCore.Build.SlotCells q w → ATSPCore.Cells.Sources C
ATSPCore.Build.slotDescCell_time {C I : Type} {q w : ℕ} [Fintype I] [ATSPCore.Emit.Enum I] (enc : I → ℕ)
  (dc : ATSPCore.Build.SlotDesc I w → C) (x : ATSPCore.Build.SlotCells q w) :
  ATSPCore.Cells.sourceTime (ATSPCore.Build.slotDescCell enc dc x) ≤ Fintype.card I + 3
ATSPCore.Build.slotDescCell_cells {C I : Type} {q w : ℕ} [Fintype I] [ATSPCore.Emit.Enum I] {enc : I → ℕ}
  {dc : ATSPCore.Build.SlotDesc I w → C} {x : ATSPCore.Build.SlotCells q w} {d : C}
  (h : d ∈ ATSPCore.Cells.sourceCells (ATSPCore.Build.slotDescCell enc dc x)) : ∃ y, d = dc y
ATSPCore.Build.slotDescCell_bits {C I : Type} [DecidableEq I] [Fintype I] [ATSPCore.Emit.Enum I] (q w : ℕ) (enc : I → ℕ)
  (dc : ATSPCore.Build.SlotDesc I w → C) (s : ATSPCore.Cells.Store C) (r : Option (ATSPCore.Circuit.Instruction I))
  (hs : ∀ (x : ATSPCore.Build.SlotDesc I w), s (dc x) = ATSPCore.Build.slotDesc w r x)
  (x : ATSPCore.Build.SlotCells q w) :
  ATSPCore.Cells.sourceValue s (ATSPCore.Build.slotDescCell enc dc x) = ATSPCore.Build.slotBits q w enc r x
ATSPCore.Build.descSource {C I O : Type} [Fintype I] [ATSPCore.Emit.Enum I] (enc : I → ℕ) (k q w : ℕ)
  (dc : ATSPCore.Build.Desc O I k w → C) : ATSPCore.Build.Bp O k q w → ATSPCore.Cells.Sources C
ATSPCore.Build.descSource_time {C I O : Type} [Fintype I] [ATSPCore.Emit.Enum I] (enc : I → ℕ) (k q w : ℕ)
  (dc : ATSPCore.Build.Desc O I k w → C) (x : ATSPCore.Build.Bp O k q w) :
  ATSPCore.Cells.sourceTime (ATSPCore.Build.descSource enc k q w dc x) ≤ Fintype.card I + 3
ATSPCore.Build.descSource_cells {C I O : Type} [Fintype I] [ATSPCore.Emit.Enum I] {enc : I → ℕ} {k q w : ℕ}
  {dc : ATSPCore.Build.Desc O I k w → C} {x : ATSPCore.Build.Bp O k q w} {d : C}
  (h : d ∈ ATSPCore.Cells.sourceCells (ATSPCore.Build.descSource enc k q w dc x)) : ∃ y, d = dc y
ATSPCore.Build.descSource_bits {C I O : Type} [DecidableEq I] [Fintype I] [ATSPCore.Emit.Enum I]
  (c : ATSPCore.Circuit.Net I O) (k q w : ℕ) (enc : I → ℕ) (dc : ATSPCore.Build.Desc O I k w → C)
  (s : ATSPCore.Cells.Store C) (hs : ∀ (x : ATSPCore.Build.Desc O I k w), s (dc x) = ATSPCore.Build.description c k w x)
  (x : ATSPCore.Build.Bp O k q w) :
  ATSPCore.Cells.sourceValue s (ATSPCore.Build.descSource enc k q w dc x) = ATSPCore.Build.blueprint enc c k q w x
ATSPCore.Build.writeDesc {C I O : Type} [Fintype I] [ATSPCore.Emit.Enum I] [Fintype O] [ATSPCore.Emit.Enum O]
  (enc : I → ℕ) (k q w : ℕ) (dc : ATSPCore.Build.Desc O I k w → C) (bpc : ATSPCore.Build.Bp O k q w → C) :
  ATSPCore.Cells.Cmd C
ATSPCore.Build.writeDesc_uses {C I O : Type} [Fintype I] [ATSPCore.Emit.Enum I] [Fintype O] [ATSPCore.Emit.Enum O]
  [DecidableEq C] (enc : I → ℕ) (k q w : ℕ) (dc : ATSPCore.Build.Desc O I k w → C) (bpc : ATSPCore.Build.Bp O k q w → C)
  {Q : C → Prop} (hb : ∀ (x : ATSPCore.Build.Bp O k q w), Q (bpc x))
  (hd : ∀ (y : ATSPCore.Build.Desc O I k w), Q (dc y)) :
  ATSPCore.Cells.Cmd.Uses Q (ATSPCore.Build.writeDesc enc k q w dc bpc)
ATSPCore.Build.writeDesc_size {C I O : Type} [Fintype I] [ATSPCore.Emit.Enum I] [Fintype O] [ATSPCore.Emit.Enum O]
  [DecidableEq C] (enc : I → ℕ) (k q w : ℕ) (dc : ATSPCore.Build.Desc O I k w → C)
  (bpc : ATSPCore.Build.Bp O k q w → C) :
  (ATSPCore.Build.writeDesc enc k q w dc bpc).size ≤
    (k * (9 + 2 * q + 2 * w) + Fintype.card O * (2 + q + w)) * (2 * (Fintype.card I + 3) + 2) + 1
ATSPCore.Build.writeDesc_run {C I O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [ATSPCore.Emit.Enum I]
  [Fintype O] [ATSPCore.Emit.Enum O] [DecidableEq C] (c : ATSPCore.Circuit.Net I O) (k q w : ℕ) (enc : I → ℕ)
  (dc : ATSPCore.Build.Desc O I k w → C) (bpc : ATSPCore.Build.Bp O k q w → C)
  (inj : ∀ (x y : ATSPCore.Build.Bp O k q w), bpc x = bpc y → x = y)
  (far :
    ∀ (x : ATSPCore.Build.Bp O k q w),
      ∀ d ∈ ATSPCore.Cells.sourceCells (ATSPCore.Build.descSource enc k q w dc x),
        ∀ (y : ATSPCore.Build.Bp O k q w), d ≠ bpc y)
  (s : ATSPCore.Cells.Store C)
  (hs : ∀ (x : ATSPCore.Build.Desc O I k w), s (dc x) = ATSPCore.Build.description c k w x) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Build.writeDesc enc k q w dc bpc) s s' t ∧
      t ≤ (k * (9 + 2 * q + 2 * w) + Fintype.card O * (2 + q + w)) * (Fintype.card I + 3) ∧
        (∀ (x : ATSPCore.Build.Bp O k q w), s' (bpc x) = ATSPCore.Build.blueprint enc c k q w x) ∧
          ∀ (z : C), (∀ (x : ATSPCore.Build.Bp O k q w), bpc x ≠ z) → s' z = s z
ATSPCore.Build.descAssembler {I O : Type} [Fintype I] [ATSPCore.Emit.Enum I] [Fintype O] [ATSPCore.Emit.Enum O]
  (enc : I → ℕ) (k q w : ℕ) : ATSPCore.Cells.Cmd (ATSPCore.Build.DescRoom O I k q w)
ATSPCore.Build.descTime (i o k q w : ℕ) : ℕ
ATSPCore.Build.cell_descAssemble {I O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [ATSPCore.Emit.Enum I]
  [Fintype O] [ATSPCore.Emit.Enum O] (c : ATSPCore.Circuit.Net I O) (k q w : ℕ) (enc : I → ℕ)
  (henc : ∀ (i : I), enc i < 2 ^ q) (hinj : Function.Injective enc) (hk : c.ops.length ≤ k) (hw : k ≤ 2 ^ w)
  (s : ATSPCore.Cells.Store (ATSPCore.Build.DescRoom O I k q w))
  (hs : ∀ (x : ATSPCore.Build.Desc O I k w), s (Sum.inl x) = ATSPCore.Build.description c k w x) :
  ∃ s' t,
    ATSPCore.Cells.Runs (ATSPCore.Build.descAssembler enc k q w) s s' t ∧
      t ≤ ATSPCore.Build.descTime (Fintype.card I) (Fintype.card O) k q w ∧
        (∀ (x : ATSPCore.Build.Bp O k q w), s' (Sum.inr (Sum.inl x)) = ATSPCore.Build.blueprint enc c k q w x) ∧
          (∀ (y : ATSPCore.Build.Code I O k), s' (Sum.inr (Sum.inr y)) = ATSPCore.Meter.image k c y) ∧
            ∀ (z : ATSPCore.Build.Desc O I k w ⊕ ATSPCore.Build.Bp O k q w ⊕ ATSPCore.Build.Code I O k),
              (∀ (x : ATSPCore.Build.Desc O I k w), z ≠ Sum.inl x) →
                (∀ (x : ATSPCore.Build.Bp O k q w), z ≠ Sum.inr (Sum.inl x)) →
                  (∀ (y : ATSPCore.Build.Code I O k), z ≠ Sum.inr (Sum.inr y)) → s' z = s z
ATSPCore.Build.descAssembler_cells {I O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [ATSPCore.Emit.Enum I]
  [Fintype O] [ATSPCore.Emit.Enum O] (enc : I → ℕ) (k q w : ℕ) {Q : ATSPCore.Build.DescRoom O I k q w → Prop}
  (hd : ∀ (x : ATSPCore.Build.Desc O I k w), Q (Sum.inl x))
  (hb : ∀ (x : ATSPCore.Build.Bp O k q w), Q (Sum.inr (Sum.inl x)))
  (hc : ∀ (y : ATSPCore.Build.Code I O k), Q (Sum.inr (Sum.inr y))) (z : ATSPCore.Build.DescRoom O I k q w)
  (hz : z ∈ (ATSPCore.Build.descAssembler enc k q w).cells) : Q z
ATSPCore.Build.Described {I O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O] [ATSPCore.Emit.Enum I]
  [ATSPCore.Emit.Enum O] (c : ATSPCore.Circuit.Net I O) (k : ℕ) : Prop
ATSPCore.Build.described_of_size {I O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O]
  [ATSPCore.Emit.Enum I] [ATSPCore.Emit.Enum O] (c : ATSPCore.Circuit.Net I O) (k : ℕ) (hk : c.ops.length ≤ k) :
  ATSPCore.Build.Described c k
ATSPCore.Build.cube_le_pow5 (M : ℕ) : 6 * M ^ 3 + 29 * M ^ 2 + 33 * M ≤ (M + 1) * (M + 2) ^ 5
ATSPCore.Build.descTime_le (i o k : ℕ) :
  ATSPCore.Build.descTime i o k (Nat.clog 2 i) (Nat.clog 2 k) ≤ (max i (max o k) + 2) ^ 6
ATSPCore.Build.Described.sixth {I O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [ATSPCore.Emit.Enum I]
  [Fintype O] [ATSPCore.Emit.Enum O] {c : ATSPCore.Circuit.Net I O} {k : ℕ} (h : ATSPCore.Build.Described c k)
  (s : ATSPCore.Cells.Store (ATSPCore.Build.DescRoom O I k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)))
  (hs :
    ∀ (x : ATSPCore.Build.Desc O I k (Nat.clog 2 k)), s (Sum.inl x) = ATSPCore.Build.description c k (Nat.clog 2 k) x) :
  ∃ s' t,
    ATSPCore.Cells.Runs
        (ATSPCore.Build.descAssembler ATSPCore.Build.index k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)) s s' t ∧
      t ≤ (max (Fintype.card I) (max (Fintype.card O) k) + 2) ^ 6 ∧
        (∀ (y : ATSPCore.Build.Code I O k), s' (Sum.inr (Sum.inr y)) = ATSPCore.Meter.image k c y) ∧
          ∀
            (z :
              ATSPCore.Build.Desc O I k (Nat.clog 2 k) ⊕
                ATSPCore.Build.Bp O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k) ⊕ ATSPCore.Build.Code I O k),
            (∀ (x : ATSPCore.Build.Desc O I k (Nat.clog 2 k)), z ≠ Sum.inl x) →
              (∀ (x : ATSPCore.Build.Bp O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)), z ≠ Sum.inr (Sum.inl x)) →
                (∀ (y : ATSPCore.Build.Code I O k), z ≠ Sum.inr (Sum.inr y)) → s' z = s z
ATSPCore.Build.Described.unique {I O : Type} [DecidableEq I] [DecidableEq O] [Fintype I] [ATSPCore.Emit.Enum I]
  [Fintype O] [ATSPCore.Emit.Enum O] {c : ATSPCore.Circuit.Net I O} {k : ℕ} (hk : c.ops.length ≤ k)
  (s : ATSPCore.Cells.Store (ATSPCore.Build.DescRoom O I k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)))
  (hs :
    ∀ (x : ATSPCore.Build.Desc O I k (Nat.clog 2 k)), s (Sum.inl x) = ATSPCore.Build.description c k (Nat.clog 2 k) x) :
  ∃ s',
    (∀ (y : ATSPCore.Build.Code I O k), s' (Sum.inr (Sum.inr y)) = ATSPCore.Meter.image k c y) ∧
      ∀ (d : ATSPCore.Circuit.Net I O),
        d.ops.length ≤ k → (ATSPCore.Meter.image k d = fun y => s' (Sum.inr (Sum.inr y))) → d = c
ATSPCore.Build.assembled_search {X V : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
  {c : ATSPCore.Circuit.Net (X ⊕ V) V} {d g : ℕ} (o : ATSPCore.Emit.Order V) (hg : c.ops.length ≤ g) :
  ATSPCore.Build.Assembles (ATSPCore.Cells.searchCmd o c d)
    (ATSPCore.Build.searchRoomBound (Fintype.card X) (Fintype.card V) g d)
    (ATSPCore.Build.searchCode (Fintype.card V) g d) (Fintype.card V)
ATSPCore.Build.assembled_front (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b : ℕ) (o : ATSPCore.Emit.Order V) (J K : ℕ) :
  ATSPCore.Build.Assembles (ATSPCore.Cells.frontCmd V I b o J K)
    (ATSPCore.Build.frontRoomBound (Fintype.card V) (Fintype.card I) b J K)
    (ATSPCore.Cells.frontCode (Fintype.card V) (Fintype.card I) b J K) (Fintype.card V)
ATSPCore.Build.assembled_eval {V Q : Type} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q] {b : ℕ}
  (ov : ATSPCore.Emit.Order V) (oq : ATSPCore.Emit.Order Q) (c : ATSPCore.Circuit.Arithmetic b) (n j : ℕ) :
  ATSPCore.Build.Assembles (ATSPCore.Cells.evalCmd ov oq c n j)
    (ATSPCore.Build.evalRoomBound ov.items.length oq.items.length b n j)
    (ATSPCore.Build.evalCode ov.items.length oq.items.length b n j) (ATSPCore.Build.evalWidth oq.items.length n)
ATSPCore.Build.assembled_fall {V : Type} [Fintype V] [DecidableEq V] {b e : ℕ} (ov : ATSPCore.Emit.Order V)
  (c : ATSPCore.Circuit.Arithmetic e) (n j : ℕ) (a : V) :
  ATSPCore.Build.Assembles (ATSPCore.Cells.fallCmd ov c n j a) (ATSPCore.Build.fallRoomBound (Fintype.card V) b e n j)
    (ATSPCore.Cells.fallCode (Fintype.card V) e n j) (ATSPCore.Build.evalWidth ov.items.length n)
ATSPCore.Build.assembled_recover (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b e : ℕ) (o : ATSPCore.Emit.Order V) (J K : ℕ) (c : ATSPCore.Circuit.Arithmetic e)
  (j : ℕ) (opt : ℕ → ATSPCore.Cells.Cmd (ATSPCore.Cells.RunCell V I b e)) {C v W : ℕ}
  (Ω : Finset (ATSPCore.Cells.RunCell V I b e)) (hC : ∀ (t : ℕ), (opt t).size ≤ C) (hT : ∀ (t : ℕ), (opt t).top ≤ 2 ^ v)
  (hΩ : ∀ (t : ℕ), (opt t).cells ⊆ Ω) (hW : Ω.card ≤ W) :
  ATSPCore.Build.Assembles (ATSPCore.Cells.recoverCmd o J K c j opt)
    (ATSPCore.Build.recoverRoomBound (Fintype.card V) (Fintype.card I) b J K e j W)
    (ATSPCore.Cells.recoverCode (Fintype.card V) (Fintype.card I) b J K e j C)
    (ATSPCore.Build.recoverWidth (Fintype.card V) o.items.length v)
ATSPCore.Build.assembled_guessSearch (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b a : ℕ) (o : ATSPCore.Emit.Order V) (m : ℕ) :
  ATSPCore.Build.Assembles (ATSPCore.Cells.guessSearchCmd V I b a o m)
    (ATSPCore.Build.guessRoomBound (Fintype.card V) (Fintype.card I) a b
      (ATSPCore.Cells.guessGates (Fintype.card V) a b) (min m (Fintype.card V)))
    (ATSPCore.Cells.guessCmdCode (Fintype.card V) (ATSPCore.Cells.guessGates (Fintype.card V) a b) a)
    (Fintype.card V * Fintype.card V + 1)
ATSPCore.Build.assembled_smallSearch (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b k a : ℕ) :
  ATSPCore.Build.Assembles (ATSPCore.Cells.smallSearchCmd V I b k a)
    (ATSPCore.Build.smallRoomBound (Fintype.card V) (Fintype.card I) k a b)
    (ATSPCore.Cells.smallCode (Fintype.card V) k a b) (max (Fintype.card V) a)
'ATSPCore.Cells.Cmd.top_each' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.top_each_gate' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.top_tape' does not depend on any axioms
'ATSPCore.Cells.Cmd.top_net' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.top_rename' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.top_andLits' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.top_orInto' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.top_each_flat' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.Flat.top' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.Flat.put' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.copy' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.each' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.orInto' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.andLits' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.tape' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.net' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.Flat.rename' does not depend on any axioms
'ATSPCore.Cells.Level.run_top' depends on axioms: [propext]
'ATSPCore.Build.Node.cellAt_nop' does not depend on any axioms
'ATSPCore.Build.Node.cellAt_seqN' does not depend on any axioms
'ATSPCore.Build.Node.cellAt_gate_first' does not depend on any axioms
'ATSPCore.Build.Node.cellAt_gate_second' does not depend on any axioms
'ATSPCore.Build.Node.cellAt_gate_third' does not depend on any axioms
'ATSPCore.Build.Node.cellAt_testN_first' does not depend on any axioms
'ATSPCore.Build.Node.cellAt_testN_other' does not depend on any axioms
'ATSPCore.Build.Node.cellAt_loopN_first' does not depend on any axioms
'ATSPCore.Build.Node.cellAt_loopN_other' does not depend on any axioms
'ATSPCore.Build.nodes_length' depends on axioms: [propext]
'ATSPCore.Build.nodes_top' depends on axioms: [propext]
'ATSPCore.Build.nodes_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.rebuild_nodes' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.nodes_inj' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.nodeBits_code' depends on axioms: [propext]
'ATSPCore.Build.line_set' depends on axioms: [propext]
'ATSPCore.Build.line_eq' depends on axioms: [propext]
'ATSPCore.Build.nodeBits_inj' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.treeImage_slot' depends on axioms: [propext]
'ATSPCore.Build.treeBlueprint_slot' depends on axioms: [propext]
'ATSPCore.Build.treeImage_free' depends on axioms: [propext]
'ATSPCore.Build.treeBlueprint_free' depends on axioms: [propext]
'ATSPCore.Build.image_unique' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.cellNumber_some' does not depend on any axioms
'ATSPCore.Build.cellNumber_none' does not depend on any axioms
'ATSPCore.Build.idxValue_bits' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.idxValue_congr' depends on axioms: [propext]
'ATSPCore.Build.idxLine_run' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.treeAtomValue_congr' depends on axioms: [propext]
'ATSPCore.Build.treeAtom_run' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.treeAtom_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.size_treeAtomCmd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.uses_treeAtomCmd' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.treeAtomValue_node' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.treeAtomValue_free' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.treeEmitCmd_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.cell_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.treeEmitter_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.tree_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.treeEmitter_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.treeTime_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.lineCell_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.lineCell_surj' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.lineCell_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.cellIndex_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.cellIndex_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.cellIndex_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.tree_constructed_of_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.tree_constructed_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.TreeConstructed.fifth' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Cmd.Flat.clearRow' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.shift' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.shiftDown' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.binaryCmd' does not depend on any axioms
'ATSPCore.Cells.Cmd.top_pickCmd' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.Flat.orPairs' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.unitCmd' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.Flat.copyScalar' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.clearScalar' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.tickStep' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.tickCmd' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.bump' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.bumpDown' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.countCmd' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.halfCmd' does not depend on any axioms
'ATSPCore.Build.top_le_pow' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.guess_top_bound' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.eval_top_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.search_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.eval_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.fireAt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.reportAt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.goAt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.pickAt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.stepAt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.scanAt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.nodeAt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.levelAt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.search_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.searchAt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.selectCmd_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.detectCmd_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.wireCmd_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.front_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.fetch_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.min_top' depends on axioms: [propext]
'ATSPCore.Build.leaf_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.first_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.left_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.right_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.midStep_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.midLoop_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.subsetStep_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.node_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.eval_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.table_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.close_top' depends on axioms: [propext]
'ATSPCore.Build.args_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.fallUnit_top' depends on axioms: [propext]
'ATSPCore.Build.guess_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.fall_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.tally_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.flag_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.fallFirst_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.continue_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.recover_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.guessSearchAt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.typeLevels_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.secondRun_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.guessSearchCmd_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.smallBody_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.smallLevels_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.smallSearchCmd_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.laidOut_search' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.laidOut_front' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.laidOut_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.laidOut_fall' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.laidOut_recover' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.laidOut_guessSearch' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.laidOut_smallSearch' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.LaidOut.time' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.listTime_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.sourceTime_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.listBlock_run' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.sourceBlock_run' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.writeFrom_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.uses_listBlock' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.uses_sourceBlock' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.writeFrom_uses' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.size_listBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.size_sourceBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.writeFrom_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.pinCell_time' depends on axioms: [propext]
'ATSPCore.Build.pinCell_cells' depends on axioms: [propext]
'ATSPCore.Build.pinCell_bits' depends on axioms: [propext]
'ATSPCore.Build.count_pinCells' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.putPin_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.slotCell_time' depends on axioms: [propext]
'ATSPCore.Build.slotCell_cells' depends on axioms: [propext]
'ATSPCore.Build.slotCell_bits' depends on axioms: [propext]
'ATSPCore.Build.count_slotCells' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.putSlot_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.netCell_time' depends on axioms: [propext]
'ATSPCore.Build.netCell_cells' depends on axioms: [propext]
'ATSPCore.Build.netCell_bits' depends on axioms: [propext]
'ATSPCore.Build.count_bp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.emitCmd_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.writeNet_uses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.writeNet_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.writeNet_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.count_numbers' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.numbersCmd_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembleCmd_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.cell_assemble' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembler_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembler_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.linear_le_pow5' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.buildTime_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembled_of_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.Assembled.sixth' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.Assembled.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.Assembled.cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembled_cand' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembled_typed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembled_oracle' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembled_detect' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembled_wiring' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembled_match' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembled_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembled_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembled_least' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembled_arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembled_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembled_guess' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.exists_of_map_inl' depends on axioms: [propext]
'ATSPCore.Build.nodeCell_number' depends on axioms: [propext]
'ATSPCore.Build.nodeCell_none' depends on axioms: [propext]
'ATSPCore.Build.nodeCell_time' depends on axioms: [propext]
'ATSPCore.Build.nodeCell_cells' depends on axioms: [propext]
'ATSPCore.Build.nodeCell_bits' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.treeCell_slot' depends on axioms: [propext]
'ATSPCore.Build.treeCell_free' depends on axioms: [propext]
'ATSPCore.Build.treeCell_time' depends on axioms: [propext]
'ATSPCore.Build.treeCell_cells' depends on axioms: [propext]
'ATSPCore.Build.treeCell_bits' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.count_tbp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.writeTree_uses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.writeTree_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.writeTree_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.count_lineNumbers' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.lineNumbersCmd_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.lineNumbersCmd_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.treeBuildTime_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.treeAssembleCmd_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.cell_treeAssemble' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.treeAssembler_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.treeAssembler_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.roomNumber_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.treeAssembled_of_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.TreeAssembled.sixth' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.TreeAssembled.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.LaidOut.assemble' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.LaidOut.assembles' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.Assembles.run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.descCell_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.descCell_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.descCell_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.slotDescCell_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.slotDescCell_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.slotDescCell_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.descSource_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.descSource_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.descSource_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.writeDesc_uses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.writeDesc_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.writeDesc_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.cell_descAssemble' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.descAssembler_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.described_of_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.cube_le_pow5' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.descTime_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.Described.sixth' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.Described.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembled_search' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembled_front' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembled_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembled_fall' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembled_recover' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembled_guessSearch' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.assembled_smallSearch' depends on axioms: [propext, Classical.choice, Quot.sound]
ATSPCore.Cells.smallOuts_length {V : Type} [Fintype V] [ATSPCore.Emit.Enum V] :
  (ATSPCore.Cells.smallOuts V).length = Fintype.card V + 2
ATSPCore.Cells.smallBody_size {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a : ℕ} :
  (ATSPCore.Cells.smallBody V I b k a).size ≤ ATSPCore.Cells.smallBodyCode (Fintype.card V) k a b
ATSPCore.Cells.smallLevels_size {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a : ℕ} (j : ℕ) (hj : j ≤ k) :
  (ATSPCore.Cells.smallLevels V I b k a j hj).size ≤ ATSPCore.Cells.smallLevelsCode (Fintype.card V) k a b j
ATSPCore.Cells.smallSearchCmd_size {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a : ℕ} :
  (ATSPCore.Cells.smallSearchCmd V I b k a).size ≤ ATSPCore.Cells.smallCode (Fintype.card V) k a b
ATSPCore.Cells.smallIn_allowed {V I : Type} {b k a g : ℕ} (i : ATSPCore.Circuit.CandPin V I b k a) :
  ATSPCore.Cells.SmallAllowed V I b k a g (ATSPCore.Cells.smallIn V I b k a i)
ATSPCore.Cells.smallOutCell_allowed {V I : Type} {b k a g : ℕ} (o : ATSPCore.Circuit.CandOut V) :
  ATSPCore.Cells.SmallAllowed V I b k a g (ATSPCore.Cells.smallOutCell V I b k a o)
ATSPCore.Cells.smallPosLevel_allowed {V I : Type} {b k a : ℕ} {i : Fin k} {l : List V} {g : ℕ}
  {z : ATSPCore.Cells.SCell V I b k a} (h : z ∈ (ATSPCore.Cells.smallPosLevel V I b k a i).cells l) :
  ATSPCore.Cells.SmallAllowed V I b k a g z
ATSPCore.Cells.smallTyLevel_allowed {V I : Type} {b k a : ℕ} {i : Fin k} {l : List (Fin a)} {g : ℕ}
  {z : ATSPCore.Cells.SCell V I b k a} (h : z ∈ (ATSPCore.Cells.smallTyLevel V I b k a i).cells l) :
  ATSPCore.Cells.SmallAllowed V I b k a g z
ATSPCore.Cells.smallBody_uses {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a g : ℕ} (hg : (ATSPCore.Circuit.candNet V I b k a).ops.length ≤ g) :
  ATSPCore.Cells.Cmd.Uses (ATSPCore.Cells.SmallAllowed V I b k a g) (ATSPCore.Cells.smallBody V I b k a)
ATSPCore.Cells.smallLevels_uses {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a g : ℕ} (hg : (ATSPCore.Circuit.candNet V I b k a).ops.length ≤ g) (j : ℕ)
  (hj : j ≤ k) :
  ATSPCore.Cells.Cmd.Uses (ATSPCore.Cells.SmallAllowed V I b k a g) (ATSPCore.Cells.smallLevels V I b k a j hj)
ATSPCore.Cells.smallSearchCmd_uses {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a g : ℕ} (hg : (ATSPCore.Circuit.candNet V I b k a).ops.length ≤ g) :
  ATSPCore.Cells.Cmd.Uses (ATSPCore.Cells.SmallAllowed V I b k a g) (ATSPCore.Cells.smallSearchCmd V I b k a)
ATSPCore.Cells.mem_smallRoom {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a g : ℕ} {z : ATSPCore.Cells.SCell V I b k a}
  (h : ATSPCore.Cells.SmallAllowed V I b k a g z)
  (hz : ∀ (i : ATSPCore.Circuit.CandPin V I b k a), z ≠ ATSPCore.Cells.smallIn V I b k a i) :
  z ∈ ATSPCore.Cells.smallRoom V I b k a g
ATSPCore.Cells.card_smallRoom {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a g : ℕ} (hg : g ≤ ATSPCore.Circuit.candCost (Fintype.card V) k a b) :
  (ATSPCore.Cells.smallRoom V I b k a g).card ≤ ATSPCore.Cells.smallCells (Fintype.card V) k a b
ATSPCore.Cells.smallSearchCmd_room {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a : ℕ} :
  (ATSPCore.Cells.smallWork (ATSPCore.Cells.smallSearchCmd V I b k a)).card ≤
    ATSPCore.Cells.smallCells (Fintype.card V) k a b
ATSPCore.Cells.cell_smallSearch {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {b k a : ℕ} :
  have n := Fintype.card V;
  (ATSPCore.Circuit.candNet V I b k a).ops.length ≤ ATSPCore.Circuit.candCost n k a b ∧
    (ATSPCore.Cells.smallSearchCmd V I b k a).size ≤ ATSPCore.Cells.smallCode n k a b ∧
      (ATSPCore.Cells.smallWork (ATSPCore.Cells.smallSearchCmd V I b k a)).card ≤ ATSPCore.Cells.smallCells n k a b ∧
        ∀ (A : ATSPCore.Circuit.Instance V I b) (s : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a)),
          s (Sum.inl ATSPCore.Cells.Slot.zero) = false →
            (∀ (i : ATSPCore.Circuit.Address V I b),
                s (Sum.inl (ATSPCore.Cells.Slot.input (Sum.inl i))) = ATSPCore.Circuit.fields A i) →
              s (ATSPCore.Cells.smallHit V I b k a) = false →
                ∃ s' u,
                  ATSPCore.Cells.Runs (ATSPCore.Cells.smallSearchCmd V I b k a) s s' u ∧
                    (s' (ATSPCore.Cells.smallHit V I b k a) = false ↔ ATSPCore.Typed.smallSearch A.w a k = none) ∧
                      (s' (ATSPCore.Cells.smallHit V I b k a) = true →
                          ∃ S,
                            s' (ATSPCore.Cells.smallHit V I b k a) = true ∧
                              (∀ (v : V), s' (Sum.inl (ATSPCore.Cells.Slot.result v)) = ATSPCore.Circuit.vector S v) ∧
                                ATSPCore.Typed.Core A.w a S ∧ S.card = k) ∧
                        u ≤ ATSPCore.Cells.smallTime n k a b
ATSPCore.Cells.cell_smallSearch_decides (V I : Type) [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V]
  [ATSPCore.Emit.Enum I] [DecidableEq V] [DecidableEq I] (b a m : ℕ) (hnm : Fintype.card V ≤ 2 * a + m) :
  have n := Fintype.card V;
  have k := n - m;
  ∀ (A : ATSPCore.Circuit.Instance V I b) (s : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a)),
    s (Sum.inl ATSPCore.Cells.Slot.zero) = false →
      (∀ (i : ATSPCore.Circuit.Address V I b),
          s (Sum.inl (ATSPCore.Cells.Slot.input (Sum.inl i))) = ATSPCore.Circuit.fields A i) →
        s (ATSPCore.Cells.smallHit V I b k a) = false →
          ∃ s' u,
            ATSPCore.Cells.Runs (ATSPCore.Cells.smallSearchCmd V I b k a) s s' u ∧
              (s' (ATSPCore.Cells.smallHit V I b k a) = false ↔ ATSPCore.Typed.recognizeCore A.w a m = none) ∧
                (s' (ATSPCore.Cells.smallHit V I b k a) = true →
                    ∃ S,
                      s' (ATSPCore.Cells.smallHit V I b k a) = true ∧
                        (∀ (v : V), s' (Sum.inl (ATSPCore.Cells.Slot.result v)) = ATSPCore.Circuit.vector S v) ∧
                          ATSPCore.Typed.Core A.w a S ∧ S.card = n - m) ∧
                  u ≤ ATSPCore.Cells.smallTime n (n - m) a b
ATSPCore.Cells.smallLevelsTime_le (n k a b j : ℕ) :
  ATSPCore.Cells.smallLevelsTime n k a b j ≤
    (n + 1) ^ j * (a + 1) ^ j * (ATSPCore.Cells.smallBodyTime n k a b + j * (7 * n + 7 * a + 16))
ATSPCore.Cells.smallTime_le (n k a b : ℕ) :
  ATSPCore.Cells.smallTime n k a b ≤
    (n + 1) ^ k * (a + 1) ^ k * (ATSPCore.Cells.smallBodyTime n k a b + k * (7 * n + 7 * a + 16))
ATSPCore.Cells.smallTime_closed (n k a b : ℕ) (hk : k ≤ 2 * a) :
  ATSPCore.Cells.smallTime n k a b ≤
    (n + 1) ^ (2 * a) * (a + 1) ^ (2 * a) * (ATSPCore.Cells.smallBodyTime n k a b + k * (7 * n + 7 * a + 16))
ATSPCore.Cells.Level.not_cells_of {A α : Type} [DecidableEq A] {L : ATSPCore.Cells.Level A α} {l : List α}
  {P : A → Prop} {z : A} (hc : ∀ z ∈ L.cells l, ¬P z) (hz : P z) : z ∉ L.cells l
ATSPCore.Cells.Level.not_rest_of {A α : Type} [DecidableEq A] {L : ATSPCore.Cells.Level A α} {l : List α} {z : A}
  (h : z ∉ L.cells l) : z ∉ L.rest l
ATSPCore.Cells.nest_mono (r c : ℕ) {k t t' : ℕ} : t ≤ t' → ATSPCore.Cells.nest r c k t ≤ ATSPCore.Cells.nest r c k t'
ATSPCore.Cells.nest_le (r c k t : ℕ) : ATSPCore.Cells.nest r c k t ≤ (r + 1) ^ k * (t + k * c)
ATSPCore.Cells.levelTime_nest (r t : ℕ) : ATSPCore.Cells.levelTime r t ≤ ATSPCore.Cells.nest r (7 * r + 8) 1 t
ATSPCore.Cells.levelTime_le (r t : ℕ) : ATSPCore.Cells.levelTime r t ≤ (r + 1) * (t + (7 * r + 8))
ATSPCore.Cells.bits_true {p : Prop} {inst : Decidable p} (h : p) : decide p = true
ATSPCore.Cells.bits_of_true {p : Prop} {inst : Decidable p} (h : decide p = true) : p
ATSPCore.Cells.decide_iff {p q : Prop} {ip : Decidable p} {iq : Decidable q} (h : p ↔ q) : decide p = decide q
ATSPCore.Cells.decide_of_eq {p q : Prop} {ip : Decidable p} {iq : Decidable q} (h : decide p = decide q) (hp : p) : q
def ATSPCore.Typed.RectS : {V : Type} → (V → V → ℤ) → (V → V → Prop) → V → V → V → V → Prop :=
fun {V} w S u u' v v' =>
  S u u' ∧ u ≠ u' ∧ u ≠ v ∧ u ≠ v' ∧ u' ≠ v ∧ u' ≠ v' ∧ v ≠ v' ∧ w u v + w u' v' ≠ w u v' + w u' v
def ATSPCore.Typed.TriS : {V : Type} → (V → V → ℤ) → (V → V → Prop) → V → V → V → Prop :=
fun {V} w S x y z => S x y ∧ S x z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ w x y + w y z + w z x ≠ w x z + w z y + w y x
def ATSPCore.Typed.ClearS : {V : Type} → (V → V → ℤ) → (V → V → Prop) → Finset V → Prop :=
fun {V} w S U =>
  (∀ u ∈ U, ∀ u' ∈ U, ∀ v ∈ U, ∀ v' ∈ U, ¬ATSPCore.Typed.RectS w S u u' v v') ∧
    ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ¬ATSPCore.Typed.TriS w S x y z
def ATSPCore.Typed.candMap : {V : Type} → {k a : ℕ} → (Fin k → V) → (Fin k → Fin a) → ℕ → V → ℕ :=
fun {V} {k a} pos ty a_1 => Function.extend pos (fun i => ↑(ty i)) ↑a_1
def ATSPCore.Typed.candSet : {V : Type} → {k : ℕ} → [DecidableEq V] → (Fin k → V) → Finset V :=
fun {V} {k} [DecidableEq V] pos => Finset.image pos Finset.univ
def ATSPCore.Typed.SameType : {V : Type} → {k a : ℕ} → (Fin k → V) → (Fin k → Fin a) → V → V → Prop :=
fun {V} {k a} pos ty u u' => ∃ i j, pos i = u ∧ pos j = u' ∧ ty i = ty j
def ATSPCore.Typed.sameOf : {V : Type} → {a : ℕ} → (V → Fin a → Prop) → V → V → Prop :=
fun {V} {a} tw u u' => ∃ t, tw u t ∧ tw u' t
def ATSPCore.Circuit.noRectS : {X V : Type} →
  (X → V → V → Prop) → (X → V → V → ℤ) → V → V → V → V → ATSPCore.Circuit.Wire X :=
fun {X V} σ w u u' v v' x =>
  ¬σ x u u' ∨ u = u' ∨ u = v ∨ u = v' ∨ u' = v ∨ u' = v' ∨ v = v' ∨ w x u v + w x u' v' = w x u v' + w x u' v
def ATSPCore.Circuit.noTriS : {X V : Type} →
  (X → V → V → Prop) → (X → V → V → ℤ) → V → V → V → ATSPCore.Circuit.Wire X :=
fun {X V} σ w x y z a =>
  ¬σ a x y ∨ ¬σ a x z ∨ x = y ∨ x = z ∨ y = z ∨ w a x y + w a y z + w a z x = w a x z + w a z y + w a y x
def ATSPCore.Circuit.rectSCost : ℕ → ℕ → ℕ :=
fun c b => c + ATSPCore.Circuit.pairEqCost b + 4
def ATSPCore.Circuit.triSCost : ℕ → ℕ → ℕ :=
fun c b => 2 * c + ATSPCore.Circuit.tripleEqCost b + 6
def ATSPCore.Circuit.sameCost : ℕ → ℕ → ℕ → ℕ :=
fun n c b =>
  ATSPCore.Circuit.allCost n
        (ATSPCore.Circuit.allCost n
          (ATSPCore.Circuit.allCost n (ATSPCore.Circuit.allCost n (ATSPCore.Circuit.rectSCost c b)))) +
      ATSPCore.Circuit.allCost n
        (ATSPCore.Circuit.allCost n (ATSPCore.Circuit.allCost n (ATSPCore.Circuit.triSCost c b))) +
    1
def ATSPCore.Circuit.sameClean : {X : Type} →
  {G : ATSPCore.Circuit.Bank X} →
    {b c : ℕ} →
      {V : Type} →
        [DecidableEq V] →
          [inst : Fintype V] →
            [ATSPCore.Emit.Enum V] →
              (σ : X → V → V → Prop) →
                ((u u' : V) → ATSPCore.Circuit.Has G c fun x => σ x u u') →
                  (w : X → V → V → ℤ) →
                    ((u v : V) → ATSPCore.Circuit.TableBits G b fun x => w x u v) →
                      {M : V → ATSPCore.Circuit.Wire X} →
                        ATSPCore.Circuit.Into (ATSPCore.Circuit.Bank.of M) G →
                          ATSPCore.Circuit.Has G (ATSPCore.Circuit.sameCost (Fintype.card V) c b) fun x =>
                            ATSPCore.Typed.ClearS (w x) (σ x) (ATSPCore.Circuit.members M x) :=
fun {X} {G} {b c} {V} [DecidableEq V] [Fintype V] [ATSPCore.Emit.Enum V] σ same w j {M} h =>
  have rectangle := fun q =>
    have ne := (same q.1 q.2.1).neg;
    have lab :=
      ATSPCore.Circuit.Has.lit G
        (q.1 = q.2.1 ∨ q.1 = q.2.2.1 ∨ q.1 = q.2.2.2 ∨ q.2.1 = q.2.2.1 ∨ q.2.1 = q.2.2.2 ∨ q.2.2.1 = q.2.2.2);
    have eq := ATSPCore.Circuit.rectEq w j q;
    (((ne.bin lab Or).bin eq Or).convert ⋯).mono ⋯;
  have triangle := fun q =>
    have ne1 := (same q.1 q.2.1).neg;
    have ne2 := (same q.1 q.2.2).neg;
    have lab := ATSPCore.Circuit.Has.lit G (q.1 = q.2.1 ∨ q.1 = q.2.2 ∨ q.2.1 = q.2.2);
    have eq := ATSPCore.Circuit.triEq w j q;
    ((((ne1.bin ne2 Or).bin lab Or).bin eq Or).convert ⋯).mono ⋯;
  have first :=
    ATSPCore.Circuit.allMembers h
      (fun u a =>
        ∀ u' ∈ ATSPCore.Circuit.members M a,
          ∀ v ∈ ATSPCore.Circuit.members M a,
            ∀ v' ∈ ATSPCore.Circuit.members M a, ATSPCore.Circuit.noRectS σ w u u' v v' a)
      fun u =>
      ATSPCore.Circuit.allMembers h
        (fun u' a =>
          ∀ v ∈ ATSPCore.Circuit.members M a,
            ∀ v' ∈ ATSPCore.Circuit.members M a, ATSPCore.Circuit.noRectS σ w u u' v v' a)
        fun u' =>
        ATSPCore.Circuit.allMembers h
          (fun v a => ∀ v' ∈ ATSPCore.Circuit.members M a, ATSPCore.Circuit.noRectS σ w u u' v v' a) fun v =>
          ATSPCore.Circuit.allMembers h (ATSPCore.Circuit.noRectS σ w u u' v) fun v' => rectangle (u, u', v, v');
  have second :=
    ATSPCore.Circuit.allMembers h
      (fun x a =>
        ∀ y ∈ ATSPCore.Circuit.members M a, ∀ z ∈ ATSPCore.Circuit.members M a, ATSPCore.Circuit.noTriS σ w x y z a)
      fun x =>
      ATSPCore.Circuit.allMembers h (fun y a => ∀ z ∈ ATSPCore.Circuit.members M a, ATSPCore.Circuit.noTriS σ w x y z a)
        fun y => ATSPCore.Circuit.allMembers h (ATSPCore.Circuit.noTriS σ w x y) fun z => triangle (x, y, z);
  have cost := ⋯;
  have both := (first.bin second And).convert ⋯;
  both.mono cost
def ATSPCore.Circuit.sameCleanTest : {X : Type} →
  {G : ATSPCore.Circuit.Bank X} →
    {b c : ℕ} →
      {V : Type} →
        [DecidableEq V] →
          [inst : Fintype V] →
            [ATSPCore.Emit.Enum V] →
              (σ : X → V → V → Prop) →
                ((u u' : V) → ATSPCore.Circuit.Has G c fun x => σ x u u') →
                  (w : X → V → V → ℤ) →
                    ((u v : V) → ATSPCore.Circuit.TableBits G b fun x => w x u v) →
                      ATSPCore.Circuit.CleanTest G (ATSPCore.Circuit.sameCost (Fintype.card V) c b) fun x =>
                        ATSPCore.Typed.ClearS (w x) (σ x) :=
fun {X} {G} {b c} {V} [DecidableEq V] [Fintype V] [ATSPCore.Emit.Enum V] σ same w j {D} {M'} i h =>
  ATSPCore.Circuit.sameClean σ (fun u u' => (same u u').weaken i) w (fun u v => (j u v).weaken i) h
@[reducible] def ATSPCore.Circuit.Cand : Type → Type → ℕ → ℕ → ℕ → Type :=
fun V I b k a => ATSPCore.Circuit.Instance V I b × (Fin k → V) × (Fin k → Fin a)
@[reducible] def ATSPCore.Circuit.CandPin : Type → Type → ℕ → ℕ → ℕ → Type :=
fun V I b k a => ATSPCore.Circuit.Address V I b ⊕ Fin k × V ⊕ Fin k × Fin a
@[reducible] def ATSPCore.Circuit.CandOut : Type → Type :=
fun V => V ⊕ Unit ⊕ Unit
def ATSPCore.Circuit.candLoad : {V I : Type} →
  {b k a : ℕ} → ATSPCore.Circuit.Cand V I b k a → ATSPCore.Circuit.CandPin V I b k a → Bool :=
fun {V I} {b k a} z =>
  Sum.elim (ATSPCore.Circuit.fields z.1)
    (Sum.elim
      (fun x =>
        match x with
        | (i, v) => decide (z.2.1 i = v))
      fun x =>
      match x with
      | (i, t) => decide (z.2.2 i = t))
def ATSPCore.Circuit.posGiven : (V I : Type) →
  (b k a : ℕ) → (i : Fin k) → (v : V) → (ATSPCore.Circuit.given ATSPCore.Circuit.candLoad).At fun z => z.2.1 i = v :=
fun V I b k a i v => ⟨Sum.inr (Sum.inl (i, v)), ⋯⟩
def ATSPCore.Circuit.tyGiven : (V I : Type) →
  (b k a : ℕ) →
    (i : Fin k) → (t : Fin a) → (ATSPCore.Circuit.given ATSPCore.Circuit.candLoad).At fun z => z.2.2 i = t :=
fun V I b k a i t => ⟨Sum.inr (Sum.inr (i, t)), ⋯⟩
def ATSPCore.Circuit.candPrices : (V I : Type) →
  (b k a : ℕ) →
    (u v : V) → ATSPCore.Circuit.TableBits (ATSPCore.Circuit.given ATSPCore.Circuit.candLoad) b fun z => z.1.w u v :=
fun V I b k a u v => { bound := ⋯, read := fun i hi => ⟨Sum.inl (Sum.inl (u, v, ⟨i, ⋯⟩)), ⋯⟩ }
def ATSPCore.Circuit.candSetWire : (V I : Type) →
  (b k a : ℕ) → [DecidableEq V] → V → ATSPCore.Circuit.Cand V I b k a → Prop :=
fun V I b k a [DecidableEq V] v z => v ∈ ATSPCore.Typed.candSet z.2.1
def ATSPCore.Circuit.candTypeWire : (V I : Type) → (b k a : ℕ) → V → Fin a → ATSPCore.Circuit.Cand V I b k a → Prop :=
fun V I b k a v t z => ∃ i, z.2.1 i = v ∧ z.2.2 i = t
def ATSPCore.Circuit.candSetCost : ℕ → ℕ → ℕ :=
fun n k => n * (k + 1)
def ATSPCore.Circuit.candSetWires : (V I : Type) →
  [inst : Fintype V] →
    [ATSPCore.Emit.Enum V] →
      [inst_2 : DecidableEq V] →
        (b k a : ℕ) →
          ATSPCore.Circuit.Makes (ATSPCore.Circuit.given ATSPCore.Circuit.candLoad)
            (ATSPCore.Circuit.candSetCost (Fintype.card V) k)
            (ATSPCore.Circuit.Bank.of (ATSPCore.Circuit.candSetWire V I b k a)) :=
fun V I [Fintype V] [ATSPCore.Emit.Enum V] [DecidableEq V] b k a =>
  (ATSPCore.Circuit.make (fun v z => v ∈ ATSPCore.Typed.candSet z.2.1) fun v =>
        (ATSPCore.Circuit.any (fun i z => z.2.1 i = v) fun i =>
              ATSPCore.Circuit.Has.input (ATSPCore.Circuit.posGiven V I b k a i v)).convert
          ⋯).mono
    ⋯
def ATSPCore.Circuit.candTypeCost : ℕ → ℕ → ℕ → ℕ :=
fun n k a => n * a * (2 * k + 1)
def ATSPCore.Circuit.candTypeWires : (V I : Type) →
  [inst : Fintype V] →
    [ATSPCore.Emit.Enum V] →
      [DecidableEq V] →
        (b k a : ℕ) →
          ATSPCore.Circuit.Makes (ATSPCore.Circuit.given ATSPCore.Circuit.candLoad)
            (ATSPCore.Circuit.candTypeCost (Fintype.card V) k a)
            (ATSPCore.Circuit.Bank.of fun p => ATSPCore.Circuit.candTypeWire V I b k a p.1 p.2) :=
fun V I [Fintype V] [ATSPCore.Emit.Enum V] [DecidableEq V] b k a =>
  (ATSPCore.Circuit.make (fun p x => ∃ i, x.2.1 i = p.1 ∧ x.2.2 i = p.2) fun p =>
        ATSPCore.Circuit.any (fun i z => z.2.1 i = p.1 ∧ z.2.2 i = p.2) fun i =>
          (ATSPCore.Circuit.Has.input (ATSPCore.Circuit.posGiven V I b k a i p.1)).bin
            (ATSPCore.Circuit.Has.input (ATSPCore.Circuit.tyGiven V I b k a i p.2)) And).mono
    ⋯
def ATSPCore.Circuit.candBaseCost : ℕ → ℕ → ℕ → ℕ :=
fun n k a => ATSPCore.Circuit.candSetCost n k + ATSPCore.Circuit.candTypeCost n k a
def ATSPCore.Circuit.candBase : (V I : Type) →
  [inst : Fintype V] →
    [ATSPCore.Emit.Enum V] →
      [inst_2 : DecidableEq V] →
        (b k a : ℕ) →
          ATSPCore.Circuit.Makes (ATSPCore.Circuit.given ATSPCore.Circuit.candLoad)
            (ATSPCore.Circuit.candBaseCost (Fintype.card V) k a)
            (ATSPCore.Circuit.Bank.of (ATSPCore.Circuit.candSetWire V I b k a) ∪
              ATSPCore.Circuit.Bank.of fun p => ATSPCore.Circuit.candTypeWire V I b k a p.1 p.2) :=
fun V I [Fintype V] [ATSPCore.Emit.Enum V] [DecidableEq V] b k a =>
  (ATSPCore.Circuit.candSetWires V I b k a).pair (ATSPCore.Circuit.candTypeWires V I b k a)
def ATSPCore.Circuit.candBank : (V I : Type) →
  (b k a : ℕ) → [DecidableEq V] → ATSPCore.Circuit.Bank (ATSPCore.Circuit.Cand V I b k a) :=
fun V I b k a [DecidableEq V] =>
  ATSPCore.Circuit.given ATSPCore.Circuit.candLoad ∪
    (ATSPCore.Circuit.Bank.of (ATSPCore.Circuit.candSetWire V I b k a) ∪
      ATSPCore.Circuit.Bank.of fun p => ATSPCore.Circuit.candTypeWire V I b k a p.1 p.2)
def ATSPCore.Circuit.candSetInto : (V I : Type) →
  (b k a : ℕ) →
    [inst : DecidableEq V] →
      ATSPCore.Circuit.Into (ATSPCore.Circuit.Bank.of (ATSPCore.Circuit.candSetWire V I b k a))
        (ATSPCore.Circuit.candBank V I b k a) :=
fun V I b k a [DecidableEq V] => ATSPCore.Circuit.Into.left.trans ATSPCore.Circuit.Into.right
def ATSPCore.Circuit.candSameRel : (V I : Type) → (b k a : ℕ) → ATSPCore.Circuit.Cand V I b k a → V → V → Prop :=
fun V I b k a z => ATSPCore.Typed.sameOf fun v t => ATSPCore.Circuit.candTypeWire V I b k a v t z
def ATSPCore.Circuit.distinctCost : ℕ → ℕ → ℕ :=
fun n k => k * k * (2 * n + 6) + 2
def ATSPCore.Circuit.candDistinct : (V I : Type) →
  [inst : Fintype V] →
    [ATSPCore.Emit.Enum V] →
      [DecidableEq V] →
        (b k a : ℕ) →
          ATSPCore.Circuit.Has (ATSPCore.Circuit.given ATSPCore.Circuit.candLoad)
            (ATSPCore.Circuit.distinctCost (Fintype.card V) k) fun z => Function.Injective z.2.1 :=
fun V I [Fintype V] [ATSPCore.Emit.Enum V] [DecidableEq V] b k a =>
  have same := fun p =>
    ATSPCore.Circuit.any (fun v z => z.2.1 p.1 = v ∧ z.2.1 p.2 = v) fun v =>
      (ATSPCore.Circuit.Has.input (ATSPCore.Circuit.posGiven V I b k a p.1 v)).bin
        (ATSPCore.Circuit.Has.input (ATSPCore.Circuit.posGiven V I b k a p.2 v)) And;
  have pair := fun p =>
    ((same p).neg.bin (ATSPCore.Circuit.Has.lit (ATSPCore.Circuit.given ATSPCore.Circuit.candLoad) (p.1 = p.2))
          Or).convert
      ⋯;
  have everyPair := ATSPCore.Circuit.every (fun p z => z.2.1 p.1 = z.2.1 p.2 → p.1 = p.2) pair;
  (everyPair.mono ⋯).convert ⋯
def ATSPCore.Circuit.typeGiven : (V I : Type) →
  (b k a : ℕ) →
    [inst : DecidableEq V] →
      (u : V) → (t : Fin a) → (ATSPCore.Circuit.candBank V I b k a).At (ATSPCore.Circuit.candTypeWire V I b k a u t) :=
fun V I b k a [DecidableEq V] u t => ⟨Sum.inr (Sum.inr (u, t)), ⋯⟩
def ATSPCore.Circuit.candSame : (V I : Type) →
  [inst : DecidableEq V] →
    (b k a : ℕ) →
      (u u' : V) →
        ATSPCore.Circuit.Has (ATSPCore.Circuit.candBank V I b k a) (2 * a + 1) fun z =>
          ATSPCore.Circuit.candSameRel V I b k a z u u' :=
fun V I [DecidableEq V] b k a u u' =>
  (ATSPCore.Circuit.any
        (fun t z => ATSPCore.Circuit.candTypeWire V I b k a u t z ∧ ATSPCore.Circuit.candTypeWire V I b k a u' t z)
        fun t =>
        (ATSPCore.Circuit.Has.input (ATSPCore.Circuit.typeGiven V I b k a u t)).bin
          (ATSPCore.Circuit.Has.input (ATSPCore.Circuit.typeGiven V I b k a u' t)) And).mono
    ⋯
def ATSPCore.Circuit.candClear : (V I : Type) →
  [inst : Fintype V] →
    [ATSPCore.Emit.Enum V] →
      [inst_2 : DecidableEq V] →
        (b k a : ℕ) →
          ATSPCore.Circuit.Has (ATSPCore.Circuit.candBank V I b k a)
            (ATSPCore.Circuit.sameCost (Fintype.card V) (2 * a + 1) b) fun z =>
            ATSPCore.Typed.ClearS z.1.w (ATSPCore.Circuit.candSameRel V I b k a z) (ATSPCore.Typed.candSet z.2.1) :=
fun V I [Fintype V] [ATSPCore.Emit.Enum V] [DecidableEq V] b k a =>
  (ATSPCore.Circuit.sameClean (ATSPCore.Circuit.candSameRel V I b k a) (ATSPCore.Circuit.candSame V I b k a)
        (fun z => z.1.w) (fun u v => (ATSPCore.Circuit.candPrices V I b k a u v).weaken ATSPCore.Circuit.Into.left)
        (ATSPCore.Circuit.candSetInto V I b k a)).convert
    ⋯
def ATSPCore.Circuit.candOutWire : (V I : Type) →
  (b k a : ℕ) → [DecidableEq V] → ATSPCore.Circuit.CandOut V → ATSPCore.Circuit.Cand V I b k a → Prop :=
fun V I b k a [DecidableEq V] o z =>
  match o with
  | Sum.inl v => ATSPCore.Circuit.candSetWire V I b k a v z
  | Sum.inr (Sum.inl val) => Function.Injective z.2.1
  | Sum.inr (Sum.inr val) =>
    ATSPCore.Typed.ClearS z.1.w (ATSPCore.Circuit.candSameRel V I b k a z) (ATSPCore.Typed.candSet z.2.1)
def ATSPCore.Circuit.candRawBank : (V I : Type) →
  (b k a : ℕ) → [DecidableEq V] → ATSPCore.Circuit.Bank (ATSPCore.Circuit.Cand V I b k a) :=
fun V I b k a [DecidableEq V] =>
  ATSPCore.Circuit.candBank V I b k a ∪
    ({fun z => Function.Injective z.2.1} ∪
      {fun z => ATSPCore.Typed.ClearS z.1.w (ATSPCore.Circuit.candSameRel V I b k a z) (ATSPCore.Typed.candSet z.2.1)})
def ATSPCore.Circuit.candOutInto : (V I : Type) →
  (b k a : ℕ) →
    [inst : DecidableEq V] →
      ATSPCore.Circuit.Into (ATSPCore.Circuit.Bank.of (ATSPCore.Circuit.candOutWire V I b k a))
        (ATSPCore.Circuit.candRawBank V I b k a) :=
fun V I b k a [DecidableEq V] ⦃p⦄ h =>
  Subtype.casesOn h fun o property =>
    property ▸
      Sum.casesOn (motive := fun t =>
        o = t →
          (ATSPCore.Circuit.candRawBank V I b k a).At
            ((ATSPCore.Circuit.Bank.of (ATSPCore.Circuit.candOutWire V I b k a)).wire o))
        o (fun v h => ⋯ ▸ ⟨Sum.inl (Sum.inr (Sum.inl v)), ⋯⟩)
        (fun o' h =>
          ⋯ ▸
            Sum.casesOn (motive := fun t =>
              o' = t →
                (ATSPCore.Circuit.candRawBank V I b k a).At
                  ((ATSPCore.Circuit.Bank.of (ATSPCore.Circuit.candOutWire V I b k a)).wire (Sum.inr o')))
              o' (fun val h => ⋯ ▸ ⟨Sum.inr (Sum.inl ()), ⋯⟩) (fun val h => ⋯ ▸ ⟨Sum.inr (Sum.inr ()), ⋯⟩) ⋯)
        ⋯
def ATSPCore.Circuit.candCost : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun n k a b =>
  ATSPCore.Circuit.candBaseCost n k a + ATSPCore.Circuit.distinctCost n k + ATSPCore.Circuit.sameCost n (2 * a + 1) b
def ATSPCore.Circuit.candProgram : (V I : Type) →
  [inst : Fintype V] →
    [ATSPCore.Emit.Enum V] →
      [inst_2 : DecidableEq V] →
        (b k a : ℕ) →
          ATSPCore.Circuit.Makes (ATSPCore.Circuit.given ATSPCore.Circuit.candLoad)
            (ATSPCore.Circuit.candCost (Fintype.card V) k a b)
            (ATSPCore.Circuit.Bank.of (ATSPCore.Circuit.candOutWire V I b k a)) :=
fun V I [Fintype V] [ATSPCore.Emit.Enum V] [DecidableEq V] b k a =>
  (((ATSPCore.Circuit.candBase V I b k a).chain
            (ATSPCore.Circuit.Makes.pair ((ATSPCore.Circuit.candDistinct V I b k a).weaken ATSPCore.Circuit.Into.left)
                (ATSPCore.Circuit.candClear V I b k a)).both).out
        (ATSPCore.Circuit.candOutInto V I b k a)).mono
    ⋯
def ATSPCore.Circuit.candNet : (V I : Type) →
  [inst : Fintype V] →
    [Fintype I] →
      [ATSPCore.Emit.Enum V] →
        [DecidableEq V] →
          (b k a : ℕ) → ATSPCore.Circuit.Net (ATSPCore.Circuit.CandPin V I b k a) (ATSPCore.Circuit.CandOut V) :=
fun V I [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [DecidableEq V] b k a =>
  (ATSPCore.Circuit.candProgram V I b k a).net
inductive ATSPCore.Cells.SmallAux : Type → ℕ → ℕ → Type
number of parameters: 3
constructors:
ATSPCore.Cells.SmallAux.waitPos : {V : Type} → {k a : ℕ} → Fin k → V → ATSPCore.Cells.SmallAux V k a
ATSPCore.Cells.SmallAux.seenPos : {V : Type} → {k a : ℕ} → Fin k → ATSPCore.Cells.SmallAux V k a
ATSPCore.Cells.SmallAux.goPos : {V : Type} → {k a : ℕ} → Fin k → ATSPCore.Cells.SmallAux V k a
ATSPCore.Cells.SmallAux.waitTy : {V : Type} → {k a : ℕ} → Fin k → Fin a → ATSPCore.Cells.SmallAux V k a
ATSPCore.Cells.SmallAux.seenTy : {V : Type} → {k a : ℕ} → Fin k → ATSPCore.Cells.SmallAux V k a
ATSPCore.Cells.SmallAux.goTy : {V : Type} → {k a : ℕ} → Fin k → ATSPCore.Cells.SmallAux V k a
ATSPCore.Cells.SmallAux.distinct : {V : Type} → {k a : ℕ} → ATSPCore.Cells.SmallAux V k a
ATSPCore.Cells.SmallAux.clear : {V : Type} → {k a : ℕ} → ATSPCore.Cells.SmallAux V k a
ATSPCore.Cells.SmallAux.hit : {V : Type} → {k a : ℕ} → ATSPCore.Cells.SmallAux V k a
@[reducible] def ATSPCore.Cells.SCell : Type → Type → ℕ → ℕ → ℕ → Type :=
fun V I b k a => ATSPCore.Cells.Slot (ATSPCore.Circuit.CandPin V I b k a) V ⊕ ATSPCore.Cells.SmallAux V k a
def ATSPCore.Cells.smallPosCell : (V I : Type) → (b k a : ℕ) → Fin k → V → ATSPCore.Cells.SCell V I b k a :=
fun V I b k a i v => Sum.inl (ATSPCore.Cells.Slot.input (Sum.inr (Sum.inl (i, v))))
def ATSPCore.Cells.smallTyCell : (V I : Type) → (b k a : ℕ) → Fin k → Fin a → ATSPCore.Cells.SCell V I b k a :=
fun V I b k a i t => Sum.inl (ATSPCore.Cells.Slot.input (Sum.inr (Sum.inr (i, t))))
def ATSPCore.Cells.smallHit : (V I : Type) → (b k a : ℕ) → ATSPCore.Cells.SCell V I b k a :=
fun V I b k a => Sum.inr ATSPCore.Cells.SmallAux.hit
def ATSPCore.Cells.smallDistinct : (V I : Type) → (b k a : ℕ) → ATSPCore.Cells.SCell V I b k a :=
fun V I b k a => Sum.inr ATSPCore.Cells.SmallAux.distinct
def ATSPCore.Cells.smallClear : (V I : Type) → (b k a : ℕ) → ATSPCore.Cells.SCell V I b k a :=
fun V I b k a => Sum.inr ATSPCore.Cells.SmallAux.clear
def ATSPCore.Cells.smallPosLevel : (V I : Type) →
  (b k a : ℕ) → Fin k → ATSPCore.Cells.Level (ATSPCore.Cells.SCell V I b k a) V :=
fun V I b k a i =>
  { wait := fun v => Sum.inr (ATSPCore.Cells.SmallAux.waitPos i v), cur := ATSPCore.Cells.smallPosCell V I b k a i,
    seen := Sum.inr (ATSPCore.Cells.SmallAux.seenPos i), go := Sum.inr (ATSPCore.Cells.SmallAux.goPos i) }
def ATSPCore.Cells.smallTyLevel : (V I : Type) →
  (b k a : ℕ) → Fin k → ATSPCore.Cells.Level (ATSPCore.Cells.SCell V I b k a) (Fin a) :=
fun V I b k a i =>
  { wait := fun t => Sum.inr (ATSPCore.Cells.SmallAux.waitTy i t), cur := ATSPCore.Cells.smallTyCell V I b k a i,
    seen := Sum.inr (ATSPCore.Cells.SmallAux.seenTy i), go := Sum.inr (ATSPCore.Cells.SmallAux.goTy i) }
def ATSPCore.Cells.smallIn : (V I : Type) →
  (b k a : ℕ) → ATSPCore.Circuit.CandPin V I b k a → ATSPCore.Cells.SCell V I b k a :=
fun V I b k a x =>
  match x with
  | Sum.inl i => Sum.inl (ATSPCore.Cells.Slot.input (Sum.inl i))
  | Sum.inr (Sum.inl (i, v)) => ATSPCore.Cells.smallPosCell V I b k a i v
  | Sum.inr (Sum.inr (i, t)) => ATSPCore.Cells.smallTyCell V I b k a i t
def ATSPCore.Cells.smallOuts : (V : Type) →
  [inst : Fintype V] → [ATSPCore.Emit.Enum V] → List (ATSPCore.Circuit.CandOut V) :=
fun V [Fintype V] [ATSPCore.Emit.Enum V] =>
  List.map Sum.inl (ATSPCore.Emit.Enum.items V) ++ [Sum.inr (Sum.inl ()), Sum.inr (Sum.inr ())]
def ATSPCore.Cells.smallOutCell : (V I : Type) →
  (b k a : ℕ) → ATSPCore.Circuit.CandOut V → ATSPCore.Cells.SCell V I b k a :=
fun V I b k a x =>
  match x with
  | Sum.inl v => Sum.inl (ATSPCore.Cells.Slot.result v)
  | Sum.inr (Sum.inl val) => Sum.inr ATSPCore.Cells.SmallAux.distinct
  | Sum.inr (Sum.inr val) => Sum.inr ATSPCore.Cells.SmallAux.clear
def ATSPCore.Cells.smallBody : (V I : Type) →
  [inst : Fintype V] →
    [inst_1 : Fintype I] →
      [ATSPCore.Emit.Enum V] →
        [ATSPCore.Emit.Enum I] →
          [DecidableEq V] → [DecidableEq I] → (b k a : ℕ) → ATSPCore.Cells.Cmd (ATSPCore.Cells.SCell V I b k a) :=
fun V I [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I] [DecidableEq V] [DecidableEq I] b k a =>
  (ATSPCore.Cells.netCmd (Sum.inl ATSPCore.Cells.Slot.zero) (ATSPCore.Cells.smallIn V I b k a)
        (fun t => Sum.inl (ATSPCore.Cells.Slot.tape t)) (ATSPCore.Circuit.candNet V I b k a)
        (ATSPCore.Cells.smallOuts V) (ATSPCore.Cells.smallOutCell V I b k a)).seq
    (ATSPCore.Cells.Cmd.test (ATSPCore.Cells.smallDistinct V I b k a)
      (ATSPCore.Cells.Cmd.test (ATSPCore.Cells.smallClear V I b k a)
        (ATSPCore.Cells.put true (ATSPCore.Cells.smallHit V I b k a)) ATSPCore.Cells.Cmd.nop)
      ATSPCore.Cells.Cmd.nop)
def ATSPCore.Cells.smallTyRun : (V I : Type) →
  [inst : Fintype V] →
    [inst_1 : Fintype I] →
      [ATSPCore.Emit.Enum V] →
        [ATSPCore.Emit.Enum I] →
          [DecidableEq V] →
            [DecidableEq I] →
              (b k a : ℕ) →
                Fin k →
                  ATSPCore.Cells.Cmd (ATSPCore.Cells.SCell V I b k a) →
                    ATSPCore.Cells.Cmd (ATSPCore.Cells.SCell V I b k a) :=
fun V I [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I] [DecidableEq V] [DecidableEq I] b k a i
    body =>
  (ATSPCore.Cells.smallTyLevel V I b k a i).run (Fintype.card (Fin a)) (ATSPCore.Emit.Enum.items (Fin a))
    (ATSPCore.Cells.smallHit V I b k a) body
def ATSPCore.Cells.smallLevels : (V I : Type) →
  [inst : Fintype V] →
    [inst_1 : Fintype I] →
      [ATSPCore.Emit.Enum V] →
        [ATSPCore.Emit.Enum I] →
          [DecidableEq V] →
            [DecidableEq I] → (b k a j : ℕ) → j ≤ k → ATSPCore.Cells.Cmd (ATSPCore.Cells.SCell V I b k a) :=
fun V I [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I] [DecidableEq V] [DecidableEq I] b k a x
    x_1 =>
  Nat.brecOn (motive := fun x => x ≤ k → ATSPCore.Cells.Cmd (ATSPCore.Cells.SCell V I b k a)) x
    (ATSPCore.Cells.smallLevels._f V I b k a) x_1
def ATSPCore.Cells.smallSearchCmd : (V I : Type) →
  [inst : Fintype V] →
    [inst_1 : Fintype I] →
      [ATSPCore.Emit.Enum V] →
        [ATSPCore.Emit.Enum I] →
          [DecidableEq V] → [DecidableEq I] → (b k a : ℕ) → ATSPCore.Cells.Cmd (ATSPCore.Cells.SCell V I b k a) :=
fun V I [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I] [DecidableEq V] [DecidableEq I] b k a =>
  ATSPCore.Cells.smallLevels V I b k a k ⋯
def ATSPCore.Cells.smallBodyTime : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun n k a b => ATSPCore.Circuit.candCost n k a b + n + 5
def ATSPCore.Cells.smallLevelsTime : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
fun x x_1 x_2 x_3 x_4 =>
  Nat.brecOn (motive := fun x => ℕ → ℕ → ℕ → ℕ → ℕ) x_4 ATSPCore.Cells.smallLevelsTime._f x x_1 x_2 x_3
def ATSPCore.Cells.smallTime : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun n k a b => ATSPCore.Cells.smallLevelsTime n k a b k
def ATSPCore.Cells.smallBodyCode : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun n k a b => 2 * ATSPCore.Circuit.candCost n k a b + 2 * n + 13
def ATSPCore.Cells.smallLevelsCode : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
fun x x_1 x_2 x_3 x_4 =>
  Nat.brecOn (motive := fun x => ℕ → ℕ → ℕ → ℕ → ℕ) x_4 ATSPCore.Cells.smallLevelsCode._f x x_1 x_2 x_3
def ATSPCore.Cells.smallCode : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun n k a b => ATSPCore.Cells.smallLevelsCode n k a b k
def ATSPCore.Cells.smallCells : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun n k a b => ATSPCore.Circuit.candCost n k a b + n + 4 + k * (n + a + 4)
structure ATSPCore.Cells.SmallLoaded (V I : Type) (b k a : ℕ) (A : ATSPCore.Circuit.Instance V I b)
  (s : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a)) : Prop
number of parameters: 7
fields:
  ATSPCore.Cells.SmallLoaded.zero : s (Sum.inl ATSPCore.Cells.Slot.zero) = false
  ATSPCore.Cells.SmallLoaded.input : ∀ (i : ATSPCore.Circuit.Address V I b),
      s (Sum.inl (ATSPCore.Cells.Slot.input (Sum.inl i))) = ATSPCore.Circuit.fields A i
constructor:
  ATSPCore.Cells.SmallLoaded.mk {V I : Type} {b k a : ℕ} {A : ATSPCore.Circuit.Instance V I b}
    {s : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a)} (zero : s (Sum.inl ATSPCore.Cells.Slot.zero) = false)
    (input :
      ∀ (i : ATSPCore.Circuit.Address V I b),
        s (Sum.inl (ATSPCore.Cells.Slot.input (Sum.inl i))) = ATSPCore.Circuit.fields A i) :
    ATSPCore.Cells.SmallLoaded V I b k a A s
def ATSPCore.Cells.SmallData : (V I : Type) → (b k a : ℕ) → ATSPCore.Cells.SCell V I b k a → Prop :=
fun V I b k a x =>
  match x with
  | Sum.inl ATSPCore.Cells.Slot.zero => True
  | Sum.inl (ATSPCore.Cells.Slot.input (Sum.inl val)) => True
  | x => False
def ATSPCore.Cells.SmallAnswer : (V I : Type) → (b k a : ℕ) → ATSPCore.Cells.SCell V I b k a → Prop :=
fun V I b k a x =>
  match x with
  | Sum.inr ATSPCore.Cells.SmallAux.hit => True
  | Sum.inl (ATSPCore.Cells.Slot.result v) => True
  | x => False
def ATSPCore.Cells.smallIndex : (V I : Type) → (b k a : ℕ) → ATSPCore.Cells.SCell V I b k a → Option (Fin k) :=
fun V I b k a x =>
  match x with
  | Sum.inl (ATSPCore.Cells.Slot.input (Sum.inr (Sum.inl (i, snd)))) => some i
  | Sum.inl (ATSPCore.Cells.Slot.input (Sum.inr (Sum.inr (i, snd)))) => some i
  | Sum.inr (ATSPCore.Cells.SmallAux.waitPos i v) => some i
  | Sum.inr (ATSPCore.Cells.SmallAux.seenPos i) => some i
  | Sum.inr (ATSPCore.Cells.SmallAux.goPos i) => some i
  | Sum.inr (ATSPCore.Cells.SmallAux.waitTy i t) => some i
  | Sum.inr (ATSPCore.Cells.SmallAux.seenTy i) => some i
  | Sum.inr (ATSPCore.Cells.SmallAux.goTy i) => some i
  | x => none
def ATSPCore.Cells.SmallPlain : (V I : Type) → (b k a : ℕ) → ATSPCore.Cells.SCell V I b k a → Prop :=
fun V I b k a x =>
  match x with
  | Sum.inl ATSPCore.Cells.Slot.zero => False
  | Sum.inl (ATSPCore.Cells.Slot.input (Sum.inl val)) => False
  | x => True
def ATSPCore.Cells.SmallWritten : (V I : Type) → (b k a : ℕ) → ℕ → ATSPCore.Cells.SCell V I b k a → Prop :=
fun V I b k a j z =>
  (ATSPCore.Cells.smallIndex V I b k a z = none → ATSPCore.Cells.SmallPlain V I b k a z) ∧
    ∀ (i : Fin k), ATSPCore.Cells.smallIndex V I b k a z = some i → ↑i < j
inductive ATSPCore.Cells.SmallFixed : (V I : Type) → (b k a : ℕ) → ℕ → ATSPCore.Cells.SCell V I b k a → Prop
number of parameters: 6
constructors:
ATSPCore.Cells.SmallFixed.pos : ∀ {V I : Type} {b k a j : ℕ} (i : Fin k) (v : V),
  j ≤ ↑i → ATSPCore.Cells.SmallFixed V I b k a j (ATSPCore.Cells.smallPosCell V I b k a i v)
ATSPCore.Cells.SmallFixed.ty : ∀ {V I : Type} {b k a j : ℕ} (i : Fin k) (t : Fin a),
  j ≤ ↑i → ATSPCore.Cells.SmallFixed V I b k a j (ATSPCore.Cells.smallTyCell V I b k a i t)
inductive ATSPCore.Cells.SmallKeep : (V I : Type) → (b k a : ℕ) → ℕ → ATSPCore.Cells.SCell V I b k a → Prop
number of parameters: 6
constructors:
ATSPCore.Cells.SmallKeep.pos : ∀ {V I : Type} {b k a j : ℕ} (i : Fin k) (v : V),
  j ≤ ↑i → ATSPCore.Cells.SmallKeep V I b k a j (ATSPCore.Cells.smallPosCell V I b k a i v)
ATSPCore.Cells.SmallKeep.ty : ∀ {V I : Type} {b k a j : ℕ} (i : Fin k) (t : Fin a),
  j + 1 ≤ ↑i → ATSPCore.Cells.SmallKeep V I b k a j (ATSPCore.Cells.smallTyCell V I b k a i t)
def ATSPCore.Cells.SmallRejected : {V I : Type} →
  [DecidableEq V] → {b k a : ℕ} → ATSPCore.Circuit.Instance V I b → (Fin k → V) → (Fin k → Fin a) → Prop :=
fun {V I} [DecidableEq V] {b k a} A pos ty =>
  ¬(Function.Injective pos ∧ ATSPCore.Typed.ClearS A.w (ATSPCore.Typed.SameType pos ty) (ATSPCore.Typed.candSet pos))
structure ATSPCore.Cells.SmallFound (V I : Type) [Fintype V] (b k a : ℕ) (A : ATSPCore.Circuit.Instance V I b)
  (S : Finset V) (s : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a)) : Prop
number of parameters: 9
fields:
  ATSPCore.Cells.SmallFound.hit : s (ATSPCore.Cells.smallHit V I b k a) = true
  ATSPCore.Cells.SmallFound.result : ∀ (v : V), s (Sum.inl (ATSPCore.Cells.Slot.result v)) = ATSPCore.Circuit.vector S v
  ATSPCore.Cells.SmallFound.core : ATSPCore.Typed.Core A.w a S
  ATSPCore.Cells.SmallFound.card : S.card = k
constructor:
  ATSPCore.Cells.SmallFound.mk {V I : Type} [Fintype V] {b k a : ℕ} {A : ATSPCore.Circuit.Instance V I b} {S : Finset V}
    {s : ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a)} (hit : s (ATSPCore.Cells.smallHit V I b k a) = true)
    (result : ∀ (v : V), s (Sum.inl (ATSPCore.Cells.Slot.result v)) = ATSPCore.Circuit.vector S v)
    (core : ATSPCore.Typed.Core A.w a S) (card : S.card = k) : ATSPCore.Cells.SmallFound V I b k a A S s
def ATSPCore.Cells.CandMatch : {V I : Type} →
  [DecidableEq V] →
    {b k a : ℕ} → ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a) → ℕ → (Fin k → V) → (Fin k → Fin a) → Prop :=
fun {V I} [DecidableEq V] {b k a} s j pos ty =>
  ∀ (i : Fin k),
    j ≤ ↑i →
      (∀ (v : V), s (ATSPCore.Cells.smallPosCell V I b k a i v) = decide (pos i = v)) ∧
        ∀ (t : Fin a), s (ATSPCore.Cells.smallTyCell V I b k a i t) = decide (ty i = t)
def ATSPCore.Cells.CandMarked : {V I : Type} →
  [DecidableEq V] → {b k a : ℕ} → ATSPCore.Cells.Store (ATSPCore.Cells.SCell V I b k a) → ℕ → Prop :=
fun {V I} [DecidableEq V] {b k a} s j =>
  ∀ (i : Fin k),
    j ≤ ↑i →
      (∃ x, ∀ (v : V), s (ATSPCore.Cells.smallPosCell V I b k a i v) = decide (v = x)) ∧
        ∃ t, ∀ (t' : Fin a), s (ATSPCore.Cells.smallTyCell V I b k a i t') = decide (t' = t)
def ATSPCore.Cells.withPos : {V : Type} → {k : ℕ} → (Fin k → V) → Fin k → V → Fin k → V :=
fun {V} {k} pos i x j => if j = i then x else pos j
def ATSPCore.Cells.withTy : {k a : ℕ} → (Fin k → Fin a) → Fin k → Fin a → Fin k → Fin a :=
fun {k a} ty i x j => if j = i then x else ty j
def ATSPCore.Cells.SmallAllowed : (V I : Type) → (b k a : ℕ) → ℕ → ATSPCore.Cells.SCell V I b k a → Prop :=
fun V I b k a g x =>
  match x with
  | Sum.inl (ATSPCore.Cells.Slot.tape t) => t < g
  | Sum.inl ATSPCore.Cells.Slot.zero => True
  | Sum.inl (ATSPCore.Cells.Slot.input x) => True
  | Sum.inl (ATSPCore.Cells.Slot.result v) => True
  | Sum.inr val => True
  | x => False
def ATSPCore.Cells.smallWork : {V I : Type} →
  [Fintype V] →
    [Fintype I] →
      {b k a : ℕ} → ATSPCore.Cells.Cmd (ATSPCore.Cells.SCell V I b k a) → Finset (ATSPCore.Cells.SCell V I b k a) :=
fun {V I} [Fintype V] [Fintype I] {b k a} p =>
  {z ∈ p.cells | ∀ (i : ATSPCore.Circuit.CandPin V I b k a), z ≠ ATSPCore.Cells.smallIn V I b k a i}
def ATSPCore.Cells.smallPlace : (V I : Type) →
  (b k a g : ℕ) →
    (Fin g ⊕ Option V) ⊕ Fin k × (V ⊕ Fin 2) ⊕ Fin k × (Fin a ⊕ Fin 2) ⊕ Fin 3 → ATSPCore.Cells.SCell V I b k a :=
fun V I b k a g x =>
  match x with
  | Sum.inl (Sum.inl t) => Sum.inl (ATSPCore.Cells.Slot.tape ↑t)
  | Sum.inl (Sum.inr none) => Sum.inl ATSPCore.Cells.Slot.zero
  | Sum.inl (Sum.inr (some v)) => Sum.inl (ATSPCore.Cells.Slot.result v)
  | Sum.inr (Sum.inl (i, Sum.inl v)) => Sum.inr (ATSPCore.Cells.SmallAux.waitPos i v)
  | Sum.inr (Sum.inl (i, Sum.inr 0)) => Sum.inr (ATSPCore.Cells.SmallAux.seenPos i)
  | Sum.inr (Sum.inl (i, Sum.inr val)) => Sum.inr (ATSPCore.Cells.SmallAux.goPos i)
  | Sum.inr (Sum.inr (Sum.inl (i, Sum.inl t))) => Sum.inr (ATSPCore.Cells.SmallAux.waitTy i t)
  | Sum.inr (Sum.inr (Sum.inl (i, Sum.inr 0))) => Sum.inr (ATSPCore.Cells.SmallAux.seenTy i)
  | Sum.inr (Sum.inr (Sum.inl (i, Sum.inr val))) => Sum.inr (ATSPCore.Cells.SmallAux.goTy i)
  | Sum.inr (Sum.inr (Sum.inr 0)) => Sum.inr ATSPCore.Cells.SmallAux.distinct
  | Sum.inr (Sum.inr (Sum.inr 1)) => Sum.inr ATSPCore.Cells.SmallAux.clear
  | Sum.inr (Sum.inr (Sum.inr val)) => Sum.inr ATSPCore.Cells.SmallAux.hit
def ATSPCore.Cells.smallRoom : (V I : Type) →
  [inst : Fintype V] →
    [inst_1 : Fintype I] →
      [ATSPCore.Emit.Enum V] →
        [ATSPCore.Emit.Enum I] →
          [DecidableEq V] → [DecidableEq I] → (b k a : ℕ) → ℕ → Finset (ATSPCore.Cells.SCell V I b k a) :=
fun V I [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I] [DecidableEq V] [DecidableEq I] b k a g =>
  Finset.image (ATSPCore.Cells.smallPlace V I b k a g) Finset.univ
def ATSPCore.Cells.levelTime : ℕ → ℕ → ℕ :=
fun r t => (r + 1) * (t + 5 * r + 5) + 2 * r + 3
def ATSPCore.Cells.nest : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun r c x x_1 => Nat.brecOn (motive := fun x => ℕ → ℕ) x (ATSPCore.Cells.nest._f r c) x_1
def ATSPCore.Circuit.rectEq : {X : Type} →
  {G : ATSPCore.Circuit.Bank X} →
    {b : ℕ} →
      {V : Type} →
        (w : X → V → V → ℤ) →
          ((u v : V) → ATSPCore.Circuit.TableBits G b fun x => w x u v) →
            (q : V × V × V × V) →
              ATSPCore.Circuit.Has G (ATSPCore.Circuit.pairEqCost b) fun x =>
                w x q.1 q.2.2.1 + w x q.2.1 q.2.2.2 = w x q.1 q.2.2.2 + w x q.2.1 q.2.2.1 :=
fun {X} {G} {b} {V} w j q =>
  have f := fun m a => ATSPCore.Circuit.read_signed ⋯ (j a.1 a.2).read;
  ATSPCore.Circuit.WordBits.equal (b + 2) ((f (b + 3) (q.1, q.2.2.1)).add (f (b + 3) (q.2.1, q.2.2.2)))
    ((f (b + 3) (q.1, q.2.2.2)).add (f (b + 3) (q.2.1, q.2.2.1))) ⋯
def ATSPCore.Circuit.triEq : {X : Type} →
  {G : ATSPCore.Circuit.Bank X} →
    {b : ℕ} →
      {V : Type} →
        (w : X → V → V → ℤ) →
          ((u v : V) → ATSPCore.Circuit.TableBits G b fun x => w x u v) →
            (q : V × V × V) →
              ATSPCore.Circuit.Has G (ATSPCore.Circuit.tripleEqCost b) fun x =>
                w x q.1 q.2.1 + w x q.2.1 q.2.2 + w x q.2.2 q.1 = w x q.1 q.2.2 + w x q.2.2 q.2.1 + w x q.2.1 q.1 :=
fun {X} {G} {b} {V} w j q =>
  have f := fun m a => ATSPCore.Circuit.read_signed ⋯ (j a.1 a.2).read;
  ATSPCore.Circuit.WordBits.equal (b + 3)
    (((f (b + 4) (q.1, q.2.1)).add (f (b + 4) (q.2.1, q.2.2))).add (f (b + 4) (q.2.2, q.1)))
    (((f (b + 4) (q.1, q.2.2)).add (f (b + 4) (q.2.2, q.2.1))).add (f (b + 4) (q.2.1, q.1))) ⋯
'ATSPCore.Cells.Written.mono' depends on axioms: [propext]
'ATSPCore.Cells.written_not_data' depends on axioms: [propext]
'ATSPCore.Cells.hit_not' depends on axioms: [propext]
'ATSPCore.Cells.GuessFixed.not_hit' depends on axioms: [propext]
'ATSPCore.Cells.GuessFixed.not_written' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.Anchored.not_written' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.anchor_quiet' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.second_quiet' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.reps_quiet' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.GuessLoaded.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.searchInto' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.search_written' depends on axioms: [propext]
'ATSPCore.Cells.guessSearchAt_writes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.typeLevels_writes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.secondRun_writes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.guessSearchCmd_writes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.typeLevels_dataFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.secondRun_dataFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.guessSearchCmd_dataFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.repsLevel_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.secondLevel_anchored' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.repsLevel_body' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.secondLevel_body' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.anchorLevel_body' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.repsLevel_apart' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.secondLevel_apart' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.anchorLevel_apart' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.answer_not_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.GuessFound.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.answer_of_found' depends on axioms: [propext]
'ATSPCore.Cells.answer_of_clear' depends on axioms: [propext]
'ATSPCore.Cells.bits_true' does not depend on any axioms
'ATSPCore.Cells.bits_of_true' does not depend on any axioms
'ATSPCore.Cells.decide_of_eq' does not depend on any axioms
'ATSPCore.Cells.withRep_self' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.withSecond_self' depends on axioms: [propext]
'ATSPCore.Cells.withRep_ne' does not depend on any axioms
'ATSPCore.Cells.reps_withRep' does not depend on any axioms
'ATSPCore.Cells.guessBits_anchor_withRep' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.guessBits_second_withRep' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.guessBits_anchor_withSecond' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.guessBits_withRep_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.decide_repBits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.decide_anchorBits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.decide_secondBits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.anchor_of_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.second_of_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.reps_of_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Matches.ext' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Matches.put' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Matches.second' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Matches.anchored' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.guessSearchAt_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.typeLevels_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.secondRun_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.guessSearchCmd_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.guessSearchCmd_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.guessSearchCmd_decides' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.reps_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.guessSearchAt_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.typeLevels_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.secondRun_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.guessSearchCmd_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.anchor_allowed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.second_allowed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.reps_allowed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Allowed.mono' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.guessSearchAt_uses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.typeLevels_uses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.secondRun_uses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.guessSearchCmd_uses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.mem_gRoom' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.card_auxIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.card_gRoom' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.guessSearchCmd_room' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.cell_guessSearch' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.nest_mono' does not depend on any axioms
'ATSPCore.Cells.nest_le' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.levelTime_nest' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.typesTime_nest' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.guessTime_le' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.count_le' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.guessTime_closed' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.searchTime_le'' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.guessTime_nodes' depends on axioms: [propext, Quot.sound]
'ATSPCore.Typed.clearS_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.clearS_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.candMap_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.mem_candSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.sameOf_cand' does not depend on any axioms
'ATSPCore.Typed.clearS_sameOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.card_candSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.core_of_cand' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.exists_candSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.extend_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.cand_of_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.cand_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.smallSearch_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.smallSearch_none_iff_cand' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.noRectS_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.noTriS_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.members_candSetWire' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.cand_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.cand_compiled_set' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.cand_compiled_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.cand_compiled_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.cand_compiled_clear'' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.cand_run_set' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.Poly.same' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.cand' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.cand_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallWritten_plain' depends on axioms: [propext]
'ATSPCore.Cells.smallWritten_indexed' depends on axioms: [propext]
'ATSPCore.Cells.SmallWritten.mono' depends on axioms: [propext]
'ATSPCore.Cells.small_written_not_data' depends on axioms: [propext]
'ATSPCore.Cells.small_hit_not' depends on axioms: [propext]
'ATSPCore.Cells.small_flags_not_answer' depends on axioms: [propext]
'ATSPCore.Cells.SmallFixed.not_hit' does not depend on any axioms
'ATSPCore.Cells.SmallFixed.not_written' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.SmallKeep.not_hit' does not depend on any axioms
'ATSPCore.Cells.SmallKeep.not_written' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.smallPosLevel_quiet' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallTyLevel_quiet' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.SmallFixed.not_posLevel' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.SmallKeep.not_tyLevel' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.SmallFixed.not_tyLevel' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.SmallLoaded.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallBody_writes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallTyRun_writes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallLevels_writes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallLevels_dataFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallTyRun_dataFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallTyLevel_body' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallTyRun_body' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallTyLevel_apart' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallPosLevel_apart' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.SmallFound.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.withPos_self' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.withPos_ne' does not depend on any axioms
'ATSPCore.Cells.withTy_ne' does not depend on any axioms
'ATSPCore.Cells.withTy_self' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.small_decide_comm' depends on axioms: [propext]
'ATSPCore.Cells.CandMatch.ext' depends on axioms: [Quot.sound]
'ATSPCore.Cells.CandMatch.mono' does not depend on any axioms
'ATSPCore.Cells.CandMatch.transfer' does not depend on any axioms
'ATSPCore.Cells.CandMarked.transfer' does not depend on any axioms
'ATSPCore.Cells.CandMarked.any' depends on axioms: [propext]
'ATSPCore.Cells.CandMarked.cand' depends on axioms: [propext, Classical.choice]
'ATSPCore.Cells.CandMatch.pos_eq' does not depend on any axioms
'ATSPCore.Cells.CandMatch.putTy' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.smallWiring' depends on axioms: [propext]
'ATSPCore.Cells.smallOutCell_inj' depends on axioms: [propext]
'ATSPCore.Cells.smallBody_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallLevels_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallSearchCmd_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallSearchCmd_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallSearchCmd_decides' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallOuts_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallBody_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallLevels_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallSearchCmd_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallIn_allowed' depends on axioms: [propext]
'ATSPCore.Cells.smallOutCell_allowed' depends on axioms: [propext]
'ATSPCore.Cells.smallPosLevel_allowed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallTyLevel_allowed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallBody_uses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallLevels_uses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallSearchCmd_uses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.mem_smallRoom' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.card_smallRoom' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallSearchCmd_room' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.cell_smallSearch' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.cell_smallSearch_decides' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.smallLevelsTime_le' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.smallTime_le' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.smallTime_closed' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.Level.not_cells_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Level.not_rest_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.nest_mono' does not depend on any axioms
'ATSPCore.Cells.nest_le' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.levelTime_nest' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.levelTime_le' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.bits_true' does not depend on any axioms
'ATSPCore.Cells.bits_of_true' does not depend on any axioms
'ATSPCore.Cells.decide_iff' depends on axioms: [propext]
'ATSPCore.Cells.decide_of_eq' does not depend on any axioms
ATSPCore.Circuit.cell_guess {V I : Type} [Fintype V] [Fintype I] [ATSPCore.Emit.Enum V] [ATSPCore.Emit.Enum I]
  [DecidableEq V] (b a : ℕ) :
  have n := Fintype.card V;
  have h := ATSPCore.Circuit.gOracleCost n (ATSPCore.Circuit.guessCost n a b);
  have c := ATSPCore.Circuit.guessNet V I b a;
  c.ops.length ≤ h ∧
    ∀ (o : ATSPCore.Emit.Order V) (m : ℕ),
      have d := min m n;
      (ATSPCore.Cells.searchCmd o c d).size ≤ (d + 1) * (2 * h + 24 * n + 43) + 2 * n + 4 ∧
        (ATSPCore.Cells.work (ATSPCore.Cells.searchCmd o c d)).card ≤ h + n + 2 + (d + 1) * (5 * n + 4) ∧
          ∀ (A : ATSPCore.Circuit.Instance V I b) (g : ATSPCore.Typed.Guess V a)
            (s :
              ATSPCore.Cells.Store
                (ATSPCore.Cells.Slot (ATSPCore.Circuit.Address V I b ⊕ ATSPCore.Circuit.GuessSlot V a) V)),
            s ATSPCore.Cells.Slot.zero = false →
              (∀ (i : ATSPCore.Circuit.Address V I b ⊕ ATSPCore.Circuit.GuessSlot V a),
                  s (ATSPCore.Cells.Slot.input i) = ATSPCore.Circuit.guessFields A g i) →
                ∃ s' u,
                  ATSPCore.Cells.Runs (ATSPCore.Cells.searchCmd o c d) s s' u ∧
                    (ATSPCore.Cells.answer s' = none ↔
                        ATSPCore.search (ATSPCore.Typed.conflict A.w g) m Finset.univ = none) ∧
                      (∀ (v : ATSPCore.Circuit.Mask V),
                          ATSPCore.Cells.answer s' = some v →
                            ∃ S,
                              v = ATSPCore.Circuit.vector S ∧
                                ATSPCore.Typed.Core A.w a S ∧ Fintype.card V ≤ S.card + m) ∧
                        u ≤ (7 * n + 7) * ATSPCore.Circuit.time n h (a - 1) d + n + 1
'ATSPCore.Stable.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.splice_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.splice_decreases' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.splice' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.tour_iff_reaches' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tour.no_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.shifts' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Network.valid_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Network.total_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.lift_tour' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.realize' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.exact_relaxation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Origin.unique' depends on axioms: [propext, Quot.sound]
'ATSPCore.Origin.source' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tour.covered' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.crosses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.small_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.pinned_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.node_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.found' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.starts_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.trace_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.obstruct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.clean_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.search_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Network.canonical_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Network.admits_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Network.recognition_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Network.failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Network.success' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.starts_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.count_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.factor_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.matching_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.certified_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.recognized_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Word.le_better' depends on axioms: [propext, Quot.sound]
'ATSPCore.Word.le_combine' depends on axioms: [propext, Quot.sound]
'ATSPCore.Word.le_best' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Word.run_append' depends on axioms: [propext, Quot.sound]
'ATSPCore.Word.order_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Word.split' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Word.single' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Word.correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Word.half' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Word.calls_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.choose_mono_left' depends on axioms: [propext, Quot.sound]
'ATSPCore.binom_term' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.tilt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.branch_tilt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.plain' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.depth_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.last_tilt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.proportion' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.plain90' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.plain75' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.plain747' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.overlay85' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.overlay94' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Parts.alphabet_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Parts.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Prefix.inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.suffix_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.physical_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Route.trans' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Route.change' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Route.compare' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Route.stop' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Route.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Signal.inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Signal.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.mem_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.mem_letters' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Matching.column' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.cover_of_tour' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Arrives.along' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.forced_link' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.account' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.pin_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.pin_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.signal_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.join_bijections' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Matching.replace' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.origin_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.matching_covered' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.joined_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.combine_components' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.split_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.Board.start' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.Board.rest' depends on axioms: [propext, Quot.sound]
'ATSPCore.Packing.Board.shrink' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.Bij_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.extend' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.drop_route' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.pop_route' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.grow_route' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.Paths.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.peel' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.restore' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.finish' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.order_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.encode' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.decode' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.initial_board' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.paths_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.packed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.state_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.state_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.advance_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.run_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Packing.solve_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Signal.copy' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Locks.apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.lock_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.edge_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.matching_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.matching_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.hybrid_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.hybrid_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.recognized_hybrid' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.image_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.size_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.sum_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.exact_cost' does not depend on any axioms
'ATSPCore.Hungarian.optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.seed_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.on_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.stuck' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.pick_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.raise_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.raise_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.patch_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.switch' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.grow_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.augment_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.base_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.build_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.raise_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.augment_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.build_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.union_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.cuts_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.cuts_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Parts.square' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.sequence_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.sequence_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.small_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.settings_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.guard_iff' depends on axioms: [propext, Quot.sound]
'ATSPCore.change_locks' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.branch_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.cut_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.solver_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.solver_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.solver_recognized' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Factors.represents' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.tour_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.minimum_of_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.solver_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.plain_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.sum_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.small_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.small_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.candidate_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.cut_sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.visits_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.layer_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.ext_cost' depends on axioms: [propext]
'ATSPCore.Stream.choose_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.choose_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.nodes_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.subset_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.subsets_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.choices_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.flood_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.flood_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.reach_start' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.reach_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.reach_induction' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.visible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.joins_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.best_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.best_union' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.word_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.visit_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.link_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.tree_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.assign_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.small_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.price_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.optimize_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.overlay_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.plain_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.tally_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.repeat_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.batch_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.layer_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.extras_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.log_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.total_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.plain_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.overlay_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.best_attains' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.charge_bound' depends on axioms: [propext, Quot.sound]
'ATSPCore.edge_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.run_bound' depends on axioms: [propext, Quot.sound]
'ATSPCore.word_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.packing_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.assignment_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.tour_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.choose_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.word_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.events_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.traversal_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.overhead_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.cube_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.eventual_room' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.fixed_room' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.inflate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.power_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.absorb' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.call_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Stream.reported_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.starts_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.starts_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.clamp_walks' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.clamp_admits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.clamped_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.clamped_nodes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.exits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.from_tour' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.close' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.path_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.visit_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.calls' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Answer.attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.dispatch_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.factor_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.recover_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.scans_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.history_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.Within.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.scans_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.history_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.exp_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.scan_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Hungarian.edge_scans' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Makes.trans' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Makes.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Makes.weaken' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Makes.pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Makes.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Makes.out' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Has.input' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Has.lit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Has.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Has.convert' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Has.weaken' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Has.bin' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Has.neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Makes.thenBit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.make' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.any' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.every' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Bank.bits_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Bank.bits_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Bank.union_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Makes.spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Has.spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.stack_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.stack_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.given_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.starts_subdomain' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Clean.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.shrinking' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.shrink_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.witnessIn_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.witness_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.witnessOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.witnessOf_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.clean_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.obstruction_obstructions' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.obstruction_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.tail_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.complement' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.carry_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.carry_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.sum_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.read_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.WordBits.inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.carry_gates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.WordBits.add' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.WordBits.negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.TableBits.compare' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Inputs.high' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Inputs.low' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.unit_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.unit_performs' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.mem_members' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.members_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.members_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.member' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Makes.keep' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.erase_mask' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Edges.weaken' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.walk_gates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.clean_gates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.prune_gates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.shrink_gates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.oracle_gates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.registers' depends on axioms: [propext]
'ATSPCore.Circuit.loaded' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.mask_loaded' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.fields_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.issue_exact' depends on axioms: [propext]
'ATSPCore.Circuit.fire_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.marked_exact' depends on axioms: [propext, Quot.sound]
'ATSPCore.Circuit.scan_some' does not depend on any axioms
'ATSPCore.Circuit.scan_none' depends on axioms: [propext, Quot.sound]
'ATSPCore.Circuit.scan_bill' depends on axioms: [propext, Quot.sound]
'ATSPCore.Circuit.drop_vector' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.population_vector' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.check_vector' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.node_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.implements_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.node_bill' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.traversal_bill' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.ImplementsIn.serves' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.traversal_bill_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.emitted_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.emitted_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.traverse_found' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.traverse_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.capped_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.fits_univ_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.start_mask' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.search_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.search_answer_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.generated_recognition' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.recognition_resources' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.unpack' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.after_search' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.safe_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.digit_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.signed_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.packed_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Encoded.bits' depends on axioms: [propext, Quot.sound]
'ATSPCore.Circuit.less' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.prefer_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.min_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.sum_output' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.scalar_bill' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Models.mono' depends on axioms: [propext]
'ATSPCore.Circuit.Models.pre' depends on axioms: [propext]
'ATSPCore.Circuit.literal_ok' depends on axioms: [propext]
'ATSPCore.Circuit.missing_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Models.join' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Models.best' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.fold_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.select_bill' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.select_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.event_pos' depends on axioms: [propext, Quot.sound]
'ATSPCore.Circuit.frame_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.frame_space' depends on axioms: [propext, Quot.sound]
'ATSPCore.Circuit.safe_of_abs' depends on axioms: [propext]
'ATSPCore.Circuit.child_sum_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.evaluation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.headroom' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.state_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.path_bill' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.path_decision' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.winner' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Wins.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.elected' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.vacant' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.dispatch_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.election' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.frozen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.finish' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.process_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.reduce_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.layout' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Ready.get' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Ready.active' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Ready.row' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Ready.col' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Ready.left' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Ready.right' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Ready.result' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Ready.alt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Ready.p' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Ready.q' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Data.keep' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Data.read' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Small.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Small.next' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Small.slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Small.diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.subtract' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.slackBits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.compareBits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.pivotBits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.holderBits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.mux' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.inserted' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Writes.save' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.Writes.select' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.reset' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.dualP' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.dualQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.patched' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.changeState' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.rolls_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.ownerNet' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.stepNet' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.layers' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.rowNet' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.processNet' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.finalNet' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.digits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.recordBits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.collect' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.gather' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.gatherAll' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.readout' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.tableSolve' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.output_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.fit_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.rates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.rowPort' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.colPort' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.port_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.enabled' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.priceBits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.cheaper' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.oneEntry' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.quoteBit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.entry' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.pricedAll' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.compose_search' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.roadValue' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.roadCheck' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.transitionBit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.table_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.build_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.path_resources' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.extended' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.safe_larger' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Models.widened' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.total_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.combined' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.price_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.saturated' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.reachBits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.setting_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.row' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.col' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.active' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.link' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.pin' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.opt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.target' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.seedBit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.sight' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.port' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.tree' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.paid' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.forced' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.links' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.FitsRun.lift' depends on axioms: [propext]
'ATSPCore.Meter.FitsRun.pay' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.miss' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.unit_le' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.scanFloor' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.scan_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.positive_mul' does not depend on any axioms
'ATSPCore.Meter.next_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.sequence_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.seqCap.mono' does not depend on any axioms
'ATSPCore.Meter.all_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.pick_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Emit.relocated' depends on axioms: [propext]
'ATSPCore.Emit.older' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Emit.suffix' depends on axioms: [propext]
'ATSPCore.Emit.keep' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Emit.Pin.widen' depends on axioms: [propext]
'ATSPCore.Emit.Pin.front' depends on axioms: [propext]
'ATSPCore.Emit.ordered_append' depends on axioms: [propext]
'ATSPCore.Emit.execute_append' depends on axioms: [propext]
'ATSPCore.Emit.Order.nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Emit.Enum.full' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Emit.Enum.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Emit.Enum.nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Emit.Enum.toFinset' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Emit.Enum.sum_items' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.relocate_length' depends on axioms: [propext]
'ATSPCore.Circuit.movePin_valid' depends on axioms: [propext]
'ATSPCore.Circuit.movePin_get' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.relocate_ordered' depends on axioms: [propext]
'ATSPCore.Circuit.relocate_exec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Net.chain_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Net.chain_length' depends on axioms: [propext]
'ATSPCore.Circuit.renamePin_valid' depends on axioms: [propext]
'ATSPCore.Circuit.renamePin_get' depends on axioms: [propext]
'ATSPCore.Circuit.rename_ordered' depends on axioms: [propext]
'ATSPCore.Circuit.rename_exec' depends on axioms: [propext]
'ATSPCore.Circuit.Net.rename_run' depends on axioms: [propext, Quot.sound]
'ATSPCore.Circuit.Net.rename_length' depends on axioms: [propext]
'ATSPCore.Circuit.Net.pick_run' depends on axioms: [propext]
'ATSPCore.Circuit.Net.blank_length' depends on axioms: [propext]
'ATSPCore.Circuit.Net.pass_run' depends on axioms: [propext]
'ATSPCore.Circuit.Net.pair_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Net.pair_length' depends on axioms: [propext]
'ATSPCore.Circuit.Net.gate_run' depends on axioms: [propext]
'ATSPCore.Circuit.Net.gate_length' depends on axioms: [propext]
'ATSPCore.Circuit.Net.const_run' depends on axioms: [propext]
'ATSPCore.Circuit.Net.const_length' depends on axioms: [propext]
'ATSPCore.Circuit.Net.extend_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Net.extend_length' depends on axioms: [propext]
'ATSPCore.Meter.toolkit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.filtered_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.packet_roads' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.shape_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.skipped' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.trial_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.assign_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.Checks.more' does not depend on any axioms
'ATSPCore.Meter.Checks.congr' does not depend on any axioms
'ATSPCore.Meter.Checks.both' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.allBits_ok' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.same_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.key_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.fetch_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.keyLength' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.permit_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.permit_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.table_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.read_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.slot_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.slot_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.last_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.slots' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.state_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.indexCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.indices_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.indices_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.layout_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.route_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.plus_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.rows_pos' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.start_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.pricePins_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.small_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.price_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.leading_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.extra_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.load_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.enough' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.visit_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.Leads.pos' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.max_leading' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.layer_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.optimize_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.resources' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.Poly.mono' depends on axioms: [propext]
'ATSPCore.Meter.Poly.input' depends on axioms: [propext]
'ATSPCore.Meter.Poly.c' depends on axioms: [propext]
'ATSPCore.Meter.Poly.mul' depends on axioms: [propext]
'ATSPCore.Meter.Poly.power' depends on axioms: [propext]
'ATSPCore.Meter.Poly.join' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.add' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.adder' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.minus' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.scalar' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.choose' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.width' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.edge' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.adjust' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.table' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.matching' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.guards' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.memory' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.sequence' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.assignment' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.roads' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.output' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.pins' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.prices' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.layers' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.optimum' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.address_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.line_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.longer' depends on axioms: [propext]
'ATSPCore.Meter.lookup' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.image_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.image_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.nets' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.EncodableIn.pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.EncodableIn.via' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.arithmetic_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.test_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.program_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.fall_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.direct_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.fallback_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.Poly.net' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.arithmetic' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.program' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.log' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.Poly.backup' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.input_majorizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.budget_large' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.allowance_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.priced' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.large_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.plain_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.overlay_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.structured_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.load_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.ticks_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.five_rates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.shift_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.binary_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.scan_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.decode_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.Pick.want' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.Pick.possible' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.Pick.grow' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.Pick.decrease' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.Pick.one_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.encoded_generated' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.encoded_search' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.scale_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.dispatch_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Emit.out_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Emit.in_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Emit.wired' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Emit.wiring_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.pad_digit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.magnitude' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.prepared_data' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.prepared_prices' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.prepare_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.dispatch_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.generated_detector' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.detector' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.revector' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.overlay_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.recover_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.EncodableIn.pad' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.EncodableIn.array' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.monotone_gates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.family_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.adapter_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.all_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.Poly.checks' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.engine' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.spare' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.recovery_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.peak_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.continuation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.full_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.Signed.fits_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.Signed.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.Signed.digit_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.Signed.correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.Signed.represent' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.field_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.payload_ok' depends on axioms: [propext, Quot.sound]
'ATSPCore.Tape.read_ok' depends on axioms: [propext, Quot.sound]
'ATSPCore.Tape.field_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.size_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.parse_ok' depends on axioms: [propext, Quot.sound]
'ATSPCore.Tape.parse_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.seek_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.project_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.scan_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.query_bound' depends on axioms: [propext, Quot.sound]
'ATSPCore.Tape.key_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.input_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.Table.exception_fit' depends on axioms: [propext]
'ATSPCore.Tape.stream_length' depends on axioms: [propext, Quot.sound]
'ATSPCore.Tape.field_size' depends on axioms: [propext, Quot.sound]
'ATSPCore.Tape.serial_length' depends on axioms: [propext, Quot.sound]
'ATSPCore.Tape.input_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.fill_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.project_port' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.collect_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.frontend_poly' depends on axioms: [propext, Quot.sound]
'ATSPCore.Tape.polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.tape_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.load_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.joined' depends on axioms: [propext, Quot.sound]
'ATSPCore.Tape.seq_result' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.use_job' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.plain_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.plain_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.overlay_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Tape.recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.Makes.compiled' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.vector_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.oracle_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.oracle_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.oracle_implements' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.match_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Chip.match_program' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Guard.guard_program' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Runs.det' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.Into.writes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Cmd.Into.mono' does not depend on any axioms
'ATSPCore.Cells.not_mem_of_into' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Runs.frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Runs.exit_of' does not depend on any axioms
'ATSPCore.Cells.each_nil' does not depend on any axioms
'ATSPCore.Cells.each_cons' does not depend on any axioms
'ATSPCore.Cells.into_each' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.into_put' does not depend on any axioms
'ATSPCore.Cells.into_copy' does not depend on any axioms
'ATSPCore.Cells.size_each' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.size_each_gate' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.size_each_pair' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.Cmd.Uses.mono' does not depend on any axioms
'ATSPCore.Cells.uses_each' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.Cmd.Uses.cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.uses_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.mem_writes_each' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.mem_cells_each' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.each_gates' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.any_eq_of' depends on axioms: [propext]
'ATSPCore.Cells.each_or' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.Runs.cast' does not depend on any axioms
'ATSPCore.Cells.run_put' does not depend on any axioms
'ATSPCore.Cells.run_copy' does not depend on any axioms
'ATSPCore.Cells.run_orInto' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.into_orInto' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.mem_writes_orInto' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.firstMark_seen' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.firstMark_head' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.each_first' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.size_tape' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.into_tape' does not depend on any axioms
'ATSPCore.Cells.into_net' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.uses_pin' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.uses_tape' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.uses_net' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.pin_cases' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.mem_writes_tape' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.mem_writes_net' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.tape_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.net_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.scratch_succ' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.level_into' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Reports.of_eq' does not depend on any axioms
'ATSPCore.Cells.answer_of' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.any_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.any_onehot' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.run_go' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.node_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.step_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.scan_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.node_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.level_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.search_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.level_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.search_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.allowed_succ' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.level_uses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.mem_room' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.card_room' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.search_room' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.cell_search_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.cell_recognition' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.size_rename' depends on axioms: [propext]
'ATSPCore.Cells.uses_rename' does not depend on any axioms
'ATSPCore.Cells.into_rename' does not depend on any axioms
'ATSPCore.Cells.cells_rename' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Runs.rename' does not depend on any axioms
'ATSPCore.Cells.size_shiftAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.size_shiftDown' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.size_binary' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.size_pick' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.uses_shiftAt' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.uses_shiftDown' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.uses_binary' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.uses_pick' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.shift_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.shiftAt_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.shiftDown_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.clear_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.binary_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.pick_run' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.inl_injective' does not depend on any axioms
'ATSPCore.Cells.depth_lane' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.budget_lane' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.search_into' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.select_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.handoff_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.front_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.size_net' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.allowed_mono' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.card_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.mem_frontRoom' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.card_frontRoom' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.searchAt_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.searchAt_uses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.front_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.front_room' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.cell_front' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.mem_lanes' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.lanes_nodup' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.lanes_length' depends on axioms: [propext]
'ATSPCore.Cells.packed_none' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.size_unit' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.size_copyScalar' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.size_clearScalar' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.uses_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.uses_copyScalar' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.uses_clearScalar' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.mem_writes_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.unit_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.copyScalar_run' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.clearScalar_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.loop_passes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.digits_congr' depends on axioms: [propext]
'ATSPCore.Cells.places_congr' depends on axioms: [propext]
'ATSPCore.Cells.digits_none' depends on axioms: [propext]
'ATSPCore.Cells.digits_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.digits_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.places_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.tick_out' depends on axioms: [propext]
'ATSPCore.Cells.tick_off' depends on axioms: [propext]
'ATSPCore.Cells.tick_spec' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.visit_sub' depends on axioms: [propext]
'ATSPCore.Cells.visit_digits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.visit_carry' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.visit_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.visit_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.pow_le_central' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.size_tick' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.size_bumpDown' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.size_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.size_half' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.uses_tick' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.uses_bumpDown' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.uses_count' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.uses_half' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.tickStep_run' does not depend on any axioms
'ATSPCore.Cells.ticks_run' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.tick_run' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.bump_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.bumpAt_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.bumpDown_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.bumps_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.count_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.all_eq_of' depends on axioms: [propext]
'ATSPCore.Cells.each_all' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.half_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.half_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.size_orPairs' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.uses_orPairs' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.any_pick' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.orPairs_run' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.each_set' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.copy_row' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.gate_row' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.put_row' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.low_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Tabled.keep' depends on axioms: [propext]
'ATSPCore.Cells.Tabled.keep'' depends on axioms: [propext]
'ATSPCore.Cells.Args.keep' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.fetch_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.better_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.price_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.solve_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.le_scan' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.packed_lit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.unit_wiring' depends on axioms: [propext]
'ATSPCore.Cells.min_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.leaf_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.leaf_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.midW_of_low' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.midW_of_arg' depends on axioms: [propext]
'ATSPCore.Cells.first_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.left_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.right_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.mid_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.le_fold' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.fold_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.mid_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.passW_of_mid' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.low_of_pass' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.mem_pick' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.pick_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.toFinset_items' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.places_mask' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.acc_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.le_acc' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.acc_solve' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.subset_pass' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.node_word' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.eval_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.size_fetch' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.size_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.size_midStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.size_node' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.size_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.cell_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.cell_time_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.uses_fetch' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.uses_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.uses_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.uses_node' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.uses_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.length_wordList' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.mem_wordList' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.eval_room' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.hop_some' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.hop_last' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.end_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.run_hop' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.cut_sinks' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.cut_letters' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.hop_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.erase_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.path_hop' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.hopSolve_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.hop_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Fallback.minimum_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.length_tableItems' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Priced.keep' depends on axioms: [propext]
'ATSPCore.Cells.Primed.keep' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.lane_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.table_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.close_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.args_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.erase_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.hop_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.closed_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.guess_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.guesses_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.fall_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.fall_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.fall_time_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.fall_width' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.size_close' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.size_guess' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.fall_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.uses_fall' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.mem_fallList' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.length_fallList' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.fall_room' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.fallAt_injective' depends on axioms: [propext]
'ATSPCore.Cells.packed_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.continue_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.recover_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.continue_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.recover_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.card_selection' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.continue_uses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.recover_room' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.cell_recover' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.clear_of_oneSided' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.single' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.oneSided_of_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.oneSided_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.oneSided_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.oneSided_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.clear_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.clear_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.witness_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.witness_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.clear_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.violation_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.violation_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.success' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.fixed_nodes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.Core.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.protoOf_some' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.conflict_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.miss_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.conflict_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.core_of_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.reps_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.pairSet_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.consistent_of_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.guess_found' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.guess_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.small_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.small_found' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.small_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.core_success' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.core_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.card_guess' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.guess_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.recognition_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.eight_types' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.portNet_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.fixedNet_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.coreNet_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.recoverFixed_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.recoverCore_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.core_composition' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.eight_type_rates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.specialSum_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.special_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.special_zero90' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.special_two90' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.special_eight90' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.special_rectangular' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.special_rectangular_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.profiles_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.restrictedOverhead_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.restricted_absorb' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.restricted_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.restricted_zero90_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.restricted_two90_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.restricted_eight90_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.fits_sub_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.fits_sub_triples' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.noRect_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.noTri_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.typed_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.typed_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.typed_serves' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.Poly.typed' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.typed_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.clear_obstructions' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.typed_obstructions' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.typed_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.typed_recognition' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.typed_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.cell_typed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.consistent_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Typed.consistent_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.protoAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.proto_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.shiftAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.agreesAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.proto_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.shift_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.agree_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.proto_first' depends on axioms: [propext]
'ATSPCore.Circuit.proto_second' depends on axioms: [propext]
'ATSPCore.Circuit.guess_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.guess_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.guess_serves' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Meter.Poly.sel' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.sub' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.mux' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.guess' depends on axioms: [propext, Quot.sound]
'ATSPCore.Meter.Poly.guess_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.guess_obstructions' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.guess_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.guess_recognition' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.guess_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.cell_guess' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.GuessSlot.card' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.Constructed.fifth' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.plus_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.least_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_least' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.card_port' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.card_out' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_guess' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.card_guessPin' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Circuit.GuessSlot.card' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.Constructed.fifth' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.plus_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.least_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_least' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.card_port' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.card_out' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.constructed_guess' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.card_guessPin' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Cmd.top_each' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.top_each_gate' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.top_tape' does not depend on any axioms
'ATSPCore.Cells.Cmd.top_net' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.top_rename' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.top_andLits' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.top_orInto' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.top_each_flat' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.Flat.top' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.Flat.put' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.copy' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.each' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.orInto' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.andLits' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.tape' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.net' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.Flat.rename' does not depend on any axioms
'ATSPCore.Cells.Level.run_top' depends on axioms: [propext]
'ATSPCore.Build.Node.cellAt_nop' does not depend on any axioms
'ATSPCore.Build.Node.cellAt_seqN' does not depend on any axioms
'ATSPCore.Build.Node.cellAt_gate_first' does not depend on any axioms
'ATSPCore.Build.Node.cellAt_gate_second' does not depend on any axioms
'ATSPCore.Build.Node.cellAt_gate_third' does not depend on any axioms
'ATSPCore.Build.Node.cellAt_testN_first' does not depend on any axioms
'ATSPCore.Build.Node.cellAt_testN_other' does not depend on any axioms
'ATSPCore.Build.Node.cellAt_loopN_first' does not depend on any axioms
'ATSPCore.Build.Node.cellAt_loopN_other' does not depend on any axioms
'ATSPCore.Build.nodes_length' depends on axioms: [propext]
'ATSPCore.Build.nodes_top' depends on axioms: [propext]
'ATSPCore.Build.nodes_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.rebuild_nodes' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.nodes_inj' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.nodeBits_code' depends on axioms: [propext]
'ATSPCore.Build.line_set' depends on axioms: [propext]
'ATSPCore.Build.line_eq' depends on axioms: [propext]
'ATSPCore.Build.nodeBits_inj' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.treeImage_slot' depends on axioms: [propext]
'ATSPCore.Build.treeBlueprint_slot' depends on axioms: [propext]
'ATSPCore.Build.treeImage_free' depends on axioms: [propext]
'ATSPCore.Build.treeBlueprint_free' depends on axioms: [propext]
'ATSPCore.Build.image_unique' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.cellNumber_some' does not depend on any axioms
'ATSPCore.Build.cellNumber_none' does not depend on any axioms
'ATSPCore.Build.idxValue_bits' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.idxValue_congr' depends on axioms: [propext]
'ATSPCore.Build.idxLine_run' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.treeAtomValue_congr' depends on axioms: [propext]
'ATSPCore.Build.treeAtom_run' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.treeAtom_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.size_treeAtomCmd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.uses_treeAtomCmd' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.treeAtomValue_node' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.treeAtomValue_free' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.treeEmitCmd_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.cell_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.treeEmitter_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.tree_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.treeEmitter_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.treeTime_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.lineCell_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.lineCell_surj' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.lineCell_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.cellIndex_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.cellIndex_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.cellIndex_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.tree_constructed_of_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.tree_constructed_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.TreeConstructed.fifth' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Cmd.Flat.clearRow' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.shift' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.shiftDown' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.binaryCmd' does not depend on any axioms
'ATSPCore.Cells.Cmd.top_pickCmd' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.Flat.orPairs' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.unitCmd' depends on axioms: [propext]
'ATSPCore.Cells.Cmd.Flat.copyScalar' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.clearScalar' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.tickStep' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.tickCmd' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.bump' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.bumpDown' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.countCmd' does not depend on any axioms
'ATSPCore.Cells.Cmd.Flat.halfCmd' does not depend on any axioms
'ATSPCore.Build.top_le_pow' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.guess_top_bound' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.eval_top_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.search_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.eval_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.fireAt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.reportAt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.goAt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.pickAt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.stepAt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.scanAt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.nodeAt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.levelAt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.search_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.searchAt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.selectCmd_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.detectCmd_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.wireCmd_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.front_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.fetch_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.min_top' depends on axioms: [propext]
'ATSPCore.Build.leaf_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.first_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.left_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.right_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.midStep_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.midLoop_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.subsetStep_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.node_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.eval_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.table_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.close_top' depends on axioms: [propext]
'ATSPCore.Build.args_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.fallUnit_top' depends on axioms: [propext]
'ATSPCore.Build.guess_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.fall_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.tally_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.flag_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.fallFirst_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.continue_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.recover_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.guessSearchAt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.typeLevels_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.secondRun_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.guessSearchCmd_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.smallBody_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.smallLevels_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.smallSearchCmd_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.laidOut_search' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.laidOut_front' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.laidOut_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.laidOut_fall' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.laidOut_recover' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.laidOut_guessSearch' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.laidOut_smallSearch' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.LaidOut.time' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.LaidOut.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.card_room_union' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.laidOut_room' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.card_searchInputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.card_frontInputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.card_evalInputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.card_fallInputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.card_recoverInputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.card_guessInputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.card_smallInputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.mem_cells_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.mem_biUnion_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.search_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.front_uses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.mem_frontInputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.found_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.front_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.eval_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.fall_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.mem_recoverInputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.price_recoverInput' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.recover_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.guess_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.small_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Cmd.rename_rename' depends on axioms: [propext]
'ATSPCore.Cells.rename_each' depends on axioms: [propext]
'ATSPCore.Cells.SCmd.Binds.mono' does not depend on any axioms
'ATSPCore.Cells.SCmd.binds_of_uses' does not depend on any axioms
'ATSPCore.Cells.SCmd.uses_of_inline' does not depend on any axioms
'ATSPCore.Cells.SCmd.rename_ofCmd' depends on axioms: [propext]
'ATSPCore.Cells.SCmd.inline_rename' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.SCmd.enc_rename' depends on axioms: [propext]
'ATSPCore.Cells.SCmd.calls_rename' depends on axioms: [propext]
'ATSPCore.Cells.SCmd.binds_rename' does not depend on any axioms
'ATSPCore.Cells.SCmd.binds_ofCmd' does not depend on any axioms
'ATSPCore.Cells.SCmd.inline_levelRun' depends on axioms: [propext]
'ATSPCore.Cells.SCmd.calls_levelRun' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.SCmd.binds_levelRun' does not depend on any axioms
'ATSPCore.Cells.SCmd.size_enc_levelRun' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.guessAt_share' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.typeLevels_share' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.share_guess' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.typeLevelsS_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.shareGuess_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.typeLevelsS_binds' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.shareGuess_binds' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.shareGuess_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.guessBody_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.sLaidOut_guess' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.share_guess_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.pickCmd_congr' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.SCmd.inline_reindex' depends on axioms: [propext]
'ATSPCore.Cells.SCmd.enc_reindex' depends on axioms: [propext]
'ATSPCore.Cells.SCmd.binds_reindex' does not depend on any axioms
'ATSPCore.Cells.SCmd.inline_pick' depends on axioms: [propext]
'ATSPCore.Cells.SCmd.enc_pick' depends on axioms: [propext]
'ATSPCore.Cells.SCmd.binds_pick' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.searchAt_share' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.select_share' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.share_front' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.searchAtS_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.shareFront_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.searchAtS_binds' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.shareFront_binds' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.shareFront_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.frontBody_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.sLaidOut_front' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Cmd.rename_self' depends on axioms: [propext]
'ATSPCore.Cells.compact_inline' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.compactCont_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.compact_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.layout_of_nodes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.sLaidOut_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.inline_unit' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.share_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.SCmd.bodyNodes_ofCmd' depends on axioms: [propext]
'ATSPCore.Cells.eval_sites' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.mem_unitParams' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.unitParams_length' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.shareEval_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.sLaidOut_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.inline_fallOp' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.share_fall' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.share_first' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Exec.sound' depends on axioms: [propext]
'ATSPCore.Cells.exec_iff' depends on axioms: [propext]
'ATSPCore.Cells.Exec.bound' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.leaf_implements' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.leaf_zero' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.Exec.det' depends on axioms: [propext]
'ATSPCore.Cells.leaf_unique' depends on axioms: [propext]
'ATSPCore.Cells.recovery_implements' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.direct_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.recovery_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.fold_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.fold_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.foldBit_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.family_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.family_uses' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.family_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.netBits_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.netBits_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.unitBits_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.unitWriter_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.unit_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.unitWriter_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.treeBits_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.treeBits_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.command_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.portBits_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.rank_injection' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.numbered_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.testBits_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.test_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.testWriter_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.testWriter_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.foldGen_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.foldGen_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.template_nodes' depends on axioms: [propext]
'ATSPCore.Build.templateSource_ok' depends on axioms: [propext]
'ATSPCore.Build.templateGen_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.templateGen_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.template_top' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.template_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.fetch_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.fetch_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.fetch_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.fetch_node' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.fetch_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.foldGen_uses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.fetch_uses' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.cell_direct_fallback' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.recovery_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.nested_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.SCmd.calls_le_inline' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.sLaidOut_first' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.fallFirst_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.fallback_optimizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.Cmd.card_cells_le_size_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.cell_recover_fallback' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.sLaidOut_recover_fallback' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.share_recover' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.shareRecover_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.shareRecover_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.recoverBody_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.sLaidOut_recover' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.SCmd.inline_ofCmd' depends on axioms: [propext]
'ATSPCore.Cells.SCmd.bodyNodes_const' depends on axioms: [propext]
'ATSPCore.Cells.SCmd.calls_ofCmd' depends on axioms: [propext]
'ATSPCore.Cells.SCmd.enc_ofCmd' depends on axioms: [propext]
'ATSPCore.Cells.SCmd.callCode_inj' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.SCmd.enc_inj' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.SCmd.size_callCode' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.SCmd.size_enc' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.SCmd.top_enc' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.SCmd.uses_ofCmd' does not depend on any axioms
'ATSPCore.Cells.SCmd.uses_enc' depends on axioms: [propext, Quot.sound]
'ATSPCore.Cells.rename_pinCell' does not depend on any axioms
'ATSPCore.Cells.rename_tapeCmd' does not depend on any axioms
'ATSPCore.Cells.rename_netCmd' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.SLaidOut.assemble' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.SLaidOut.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.fire_share' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.level_share' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.share_search' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.calls_levelS' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.calls_shareSearch' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.searchBody_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.shareSearch_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Cells.shareSearch_uses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.share_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.body_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.sLaidOut_search' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.share_search_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.ranks_length' depends on axioms: [propext]
'ATSPCore.Build.ranks_take' depends on axioms: [propext]
'ATSPCore.Build.portBits_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.cutAt_le' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.cutAt_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.prefixWriter_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.prefixWriter_uses' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.prefixWriter_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.shiftOut_inj' depends on axioms: [propext]
'ATSPCore.Build.packWriter_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.packWriter_uses' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.packWriter_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.packedTest_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.packedTest_uses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.packedTest_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.packedTest_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.slide_size' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.slide_uses' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.slide_run' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.barrel_size' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.barrel_uses' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.barrel_run' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.attach_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.attach_uses' depends on axioms: [propext, Quot.sound]
'ATSPCore.Build.attach_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.attach_net' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.test_records' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.test_room' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.slideTest_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.slideTest_uses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.slideTest_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.dimensions_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.dimensions_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.candidateWriter_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.candidateWriter_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATSPCore.Build.paired_run' depends on axioms: [propext, Classical.choice, Quot.sound]
MathProofs.ATSPCore.Splice 16
MathProofs.ATSPCore.Pins 24
MathProofs.ATSPCore.Search 34
MathProofs.ATSPCore.Walks 36
MathProofs.ATSPCore.Relaxation 42
MathProofs.ATSPCore.Recognition 13
MathProofs.ATSPCore.Certificates 12
MathProofs.ATSPCore.Physical 87
MathProofs.ATSPCore.Routing 53
MathProofs.ATSPCore.Witness 13
MathProofs.ATSPCore.Join 9
MathProofs.ATSPCore.Branches 18
MathProofs.ATSPCore.Locks 14
MathProofs.ATSPCore.Word 51
MathProofs.ATSPCore.Board 34
MathProofs.ATSPCore.Peel 4
MathProofs.ATSPCore.Packing 25
MathProofs.ATSPCore.Midpoint 37
MathProofs.ATSPCore.Machine 24
MathProofs.ATSPCore.Assignment 13
MathProofs.ATSPCore.Dual 98
MathProofs.ATSPCore.Slack 22
MathProofs.ATSPCore.Alternating 8
MathProofs.ATSPCore.Augment 38
MathProofs.ATSPCore.Guesses 47
MathProofs.ATSPCore.Streaming 69
MathProofs.ATSPCore.Flood 17
MathProofs.ATSPCore.Solver 23
MathProofs.ATSPCore.Optimum 9
MathProofs.ATSPCore.Evaluation 53
MathProofs.ATSPCore.Magnitude 13
MathProofs.ATSPCore.Enumeration 18
MathProofs.ATSPCore.Rates 20
MathProofs.ATSPCore.Work 18
MathProofs.ATSPCore.Accounting 30
MathProofs.ATSPCore.Totals 17
MathProofs.ATSPCore.Prices 16
MathProofs.ATSPCore.History 37
MathProofs.ATSPCore.Bits 9
MathProofs.ATSPCore.Boolean 79
MathProofs.ATSPCore.Schedule 69
MathProofs.ATSPCore.Relocation 24
MathProofs.ATSPCore.Chain 62
MathProofs.ATSPCore.OrderPorts 64
MathProofs.ATSPCore.Gates 145
MathProofs.ATSPCore.Clamp 12
MathProofs.ATSPCore.Shrink 26
MathProofs.ATSPCore.Decision 47
MathProofs.ATSPCore.Greedy 26
MathProofs.ATSPCore.Arithmetic 48
MathProofs.ATSPCore.Tests 56
MathProofs.ATSPCore.Ports 62
MathProofs.ATSPCore.Controller 47
MathProofs.ATSPCore.Fallback 18
MathProofs.ATSPCore.Frames 43
MathProofs.ATSPCore.CallRates 26
MathProofs.ATSPCore.Dispatch 11
MathProofs.ATSPCore.RecognizeBits 28
MathProofs.ATSPCore.RecoveryCost 7
MathProofs.ATSPCore.Scalar 70
MathProofs.ATSPCore.Pivot 24
MathProofs.ATSPCore.MatchState 55
MathProofs.ATSPCore.MatchResult 8
MathProofs.ATSPCore.Register 42
MathProofs.ATSPCore.MatchWidth 7
MathProofs.ATSPCore.MatchCompare 16
MathProofs.ATSPCore.Switch 13
MathProofs.ATSPCore.Adjustment 46
MathProofs.ATSPCore.Rounds 50
MathProofs.ATSPCore.Rows 30
MathProofs.ATSPCore.Collect 22
MathProofs.ATSPCore.Unit 46
MathProofs.ATSPCore.Combine 30
MathProofs.ATSPCore.Selection 27
MathProofs.ATSPCore.WordFees 16
MathProofs.ATSPCore.MeteredWord 27
MathProofs.ATSPCore.PathBill 10
MathProofs.ATSPCore.MatchOutput 18
MathProofs.ATSPCore.BranchInput 72
MathProofs.ATSPCore.EdgeTests 26
MathProofs.ATSPCore.EdgeNet 27
MathProofs.ATSPCore.MatchBill 19
MathProofs.ATSPCore.RouteTable 60
MathProofs.ATSPCore.Transitions 13
MathProofs.ATSPCore.PathSetup 5
MathProofs.ATSPCore.Widen 22
MathProofs.ATSPCore.PricePair 27
MathProofs.ATSPCore.ReachBits 28
MathProofs.ATSPCore.GuardInput 63
MathProofs.ATSPCore.GuardReach 25
MathProofs.ATSPCore.GuardTests 35
MathProofs.ATSPCore.Envelope 11
MathProofs.ATSPCore.Polynomial 10
MathProofs.ATSPCore.PolyArithmetic 4
MathProofs.ATSPCore.Enumerate 24
MathProofs.ATSPCore.Masks 19
MathProofs.ATSPCore.Tools 57
MathProofs.ATSPCore.RawPorts 23
MathProofs.ATSPCore.Prescribe 21
MathProofs.ATSPCore.PolyMatching 9
MathProofs.ATSPCore.RowsOfBits 55
MathProofs.ATSPCore.StepReader 24
MathProofs.ATSPCore.Tabulate 33
MathProofs.ATSPCore.StateSlots 15
MathProofs.ATSPCore.Routes 19
MathProofs.ATSPCore.PricePins 18
MathProofs.ATSPCore.PriceLinks 23
MathProofs.ATSPCore.CutShape 4
MathProofs.ATSPCore.VisitCuts 20
MathProofs.ATSPCore.LayerRun 18
MathProofs.ATSPCore.Optimization 14
MathProofs.ATSPCore.PolyOptimization 10
MathProofs.ATSPCore.CodeBits 27
MathProofs.ATSPCore.Programs 17
MathProofs.ATSPCore.FallbackBill 26
MathProofs.ATSPCore.PolyPrograms 5
MathProofs.ATSPCore.Budget 34
MathProofs.ATSPCore.CertifiedRun 14
MathProofs.ATSPCore.StructuredTime 12
MathProofs.ATSPCore.TickRates 11
MathProofs.ATSPCore.Binary 60
MathProofs.ATSPCore.SelectBits 57
MathProofs.ATSPCore.Rewire 42
MathProofs.ATSPCore.Prepared 34
MathProofs.ATSPCore.DispatchBill 15
MathProofs.ATSPCore.Adapter 12
MathProofs.ATSPCore.EncodedSearch 14
MathProofs.ATSPCore.OverlayBits 18
MathProofs.ATSPCore.RecoveryRun 11
MathProofs.ATSPCore.Family 21
MathProofs.ATSPCore.RecoverySpace 30
MathProofs.ATSPCore.Continuation 15
MathProofs.ATSPCore.FullRecovery 1
MathProofs.ATSPCore.SignedField 51
MathProofs.ATSPCore.FieldReader 61
MathProofs.ATSPCore.ReadSlot 48
MathProofs.ATSPCore.TapeLayout 46
MathProofs.ATSPCore.Gather 38
MathProofs.ATSPCore.TapeBudget 6
MathProofs.ATSPCore.TapeRun 20
MathProofs.ATSPCore.TapeBounds 16
MathProofs.ATSPCore.TapeRecovery 5
MathProofs.ATSPCore.TapeLength 17
MathProofs.ATSPCore.CellMachine 190
MathProofs.ATSPCore.CellNet 66
MathProofs.ATSPCore.CellSearch 252
MathProofs.ATSPCore.CellRename 22
MathProofs.ATSPCore.CellDecode 119
MathProofs.ATSPCore.CellFront 143
MathProofs.ATSPCore.CellScalar 24
MathProofs.ATSPCore.CellCounter 176
MathProofs.ATSPCore.CellWord 385
MathProofs.ATSPCore.CellWordSim 147
MathProofs.ATSPCore.CellWordEval 122
MathProofs.ATSPCore.CellFallback 216
MathProofs.ATSPCore.CellDispatch 141
MathProofs.ATSPCore.Typed 25
MathProofs.ATSPCore.TypedGuess 54
MathProofs.ATSPCore.TypedDispatch 17
MathProofs.ATSPCore.Restricted 49
MathProofs.ATSPCore.RestrictedRates 11
MathProofs.ATSPCore.TypedGates 72
MathProofs.ATSPCore.TypedRecognition 12
MathProofs.ATSPCore.TypedGuessGates 190
MathProofs.ATSPCore.TypedGuessRecognition 11
MathProofs.ATSPCore.CellEnumerate 127
MathProofs.ATSPCore.TypedGuessSearch 292
MathProofs.ATSPCore.TypedSmall 25
MathProofs.ATSPCore.TypedSmallGates 102
MathProofs.ATSPCore.TypedSmallSearch 282
MathProofs.ATSPCore.CellBlocks 21
MathProofs.ATSPCore.CellEmit 210
MathProofs.ATSPCore.CellEmitPrograms 59
MathProofs.ATSPCore.CellTree 350
MathProofs.ATSPCore.CellTreePrograms 383
MathProofs.ATSPCore.CellWrite 129
MathProofs.ATSPCore.CellWritePrograms 47
MathProofs.ATSPCore.CellWriteTree 107
MathProofs.ATSPCore.CellWriteDesc 125
MathProofs.ATSPCore.CellWriteTreePrograms 7
MathProofs.ATSPCore.CellShare 226
MathProofs.ATSPCore.CellShareSearch 48
MathProofs.ATSPCore.CellShareGuess 50
MathProofs.ATSPCore.CellShareFront 37
MathProofs.ATSPCore.CellShareRecover 18
MathProofs.ATSPCore.CellFallbackKit 16
MathProofs.ATSPCore.CellShareFallbackKit 1
MathProofs.ATSPCore.CellCompact 33
MathProofs.ATSPCore.CellShareWord 50
MathProofs.ATSPCore.CellShareFall 30
MathProofs.ATSPCore.CellCall 51
MathProofs.ATSPCore.CellCallRecovery 16
MathProofs.ATSPCore.CellFoldGen 58
MathProofs.ATSPCore.CellTemplate 87
MathProofs.ATSPCore.CellFetch 32
MathProofs.ATSPCore.CellFamily 67
MathProofs.ATSPCore.CellRanks 70
MathProofs.ATSPCore.CellSlide 67
MathProofs.ATSPCore.CellDimensions 68
MathProofs.ATSPCore 0
MODULES=200 DECLARATIONS=9950 THEOREMS=6097
COMPILED=65 [ATSPCore.Circuit.arithmetic, ATSPCore.Guard.guardNet, ATSPCore.Chip.matchNet, ATSPCore.Circuit.oracleNet, ATSPCore.Meter.generatedBank, ATSPCore.Meter.detectNet, ATSPCore.Emit.wiring, ATSPCore.Meter.Pick.stepProgram, ATSPCore.Meter.kit, ATSPCore.Cells.searchCmd, ATSPCore.Cells.frontCmd, ATSPCore.Cells.evalCmd, ATSPCore.Cells.fallCmd, ATSPCore.Cells.recoverCmd, ATSPCore.Circuit.typedNet, ATSPCore.Circuit.guessNet, ATSPCore.Cells.guessSearchCmd, ATSPCore.Circuit.candNet, ATSPCore.Cells.smallSearchCmd, ATSPCore.Build.emitter, ATSPCore.Build.treeEmitter, ATSPCore.Build.putPin, ATSPCore.Build.putSlot, ATSPCore.Build.writeNet, ATSPCore.Build.numbersCmd, ATSPCore.Build.assembler, ATSPCore.Build.writeTree, ATSPCore.Build.lineNumbersCmd, ATSPCore.Build.treeAssembler, ATSPCore.Build.writeDesc, ATSPCore.Build.descAssembler, ATSPCore.Cells.searchBody, ATSPCore.Cells.shareSearch, ATSPCore.Cells.guessBody, ATSPCore.Cells.shareGuess, ATSPCore.Cells.frontBody, ATSPCore.Cells.shareFront, ATSPCore.Cells.recoverBody, ATSPCore.Cells.shareRecover, ATSPCore.Cells.fallFirst, ATSPCore.Cells.compactBody, ATSPCore.Cells.compactRecover, ATSPCore.Cells.unitBody, ATSPCore.Cells.shareEval, ATSPCore.Cells.fallBody, ATSPCore.Cells.shareFall, ATSPCore.Cells.firstBody, ATSPCore.Cells.shareFirst, ATSPCore.Build.foldGen, ATSPCore.Build.templateGen, ATSPCore.Build.fetchAll, ATSPCore.Build.family, ATSPCore.Build.unitWriter, ATSPCore.Build.commandBits, ATSPCore.Build.testWriter, ATSPCore.Build.prefixWriter, ATSPCore.Build.packWriter, ATSPCore.Build.packedTest, ATSPCore.Build.slide, ATSPCore.Build.barrel, ATSPCore.Build.attach, ATSPCore.Build.slideTest, ATSPCore.Build.dimensions, ATSPCore.Build.candidateWriter, ATSPCore.Build.pairedTable]
AXIOMS=3 [Quot.sound, Classical.choice, propext] NONSTANDARD=0
```

## Original axiom output

```text
'AdditiveCoreTSP.diagonalBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'AdditiveCoreTSP.weightFactors' depends on axioms: [propext, Classical.choice, Quot.sound]
'AdditiveCoreTSP.exactBaseAtNinetyPercent' depends on axioms: [propext, Classical.choice, Quot.sound]
'AdditiveCoreTSP.explicitModerateCoreBase' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockAdditiveCoreTSP.tiltFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockAdditiveCoreTSP.balanceIffMargins' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockAdditiveCoreTSP.twoTypesAtThreeQuarters' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockAdditiveCoreTSP.twoTypesAtNinetyPercent' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockAdditiveCoreTSP.eightTypesAtNinetyPercent' depends on axioms: [propext, Classical.choice, Quot.sound]
'ColorCoreSeams.pairCost_append' depends on axioms: [propext, Classical.choice, Quot.sound]
'ColorCoreSeams.tripleCost_append' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoreOneSidedHybrid.factorCost_witness' depends on axioms: [propext]
'CoreOneSidedHybrid.factorCost_lowerBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoreOneSidedHybrid.diagonalProductBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoreOneSidedHybrid.ninetyPercentPreOverhead' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoreOneSidedHybrid.seventyFivePercentPreOverhead' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoreOneSidedHybrid.tiltedFactors' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinplusDagCore.fixedShiftCounts' depends on axioms: [propext, Quot.sound]
'MinplusDagCore.depthOneCoreEightyFive' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinplusDagCore.depthOneCoreNinetyFour' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinplusDagCore.depthOneTilt' depends on axioms: [propext, Classical.choice, Quot.sound]
'TypedCoreRecognition.directedTriangle' depends on axioms: [propext]
'TypedCoreRecognition.rectangle' depends on axioms: [propext]
'TypedCoreRecognition.incompatibleColumnForcesDeletion' depends on axioms: [propext, Classical.choice, Quot.sound]
'ColorCoreSeams.tailBoundary_cons' depends on axioms: [propext, Quot.sound]
'TypedCoreRecognition.branchesCover' depends on axioms: [propext, Classical.choice, Quot.sound]
AdditiveCoreTSP 11
BlockAdditiveCoreTSP 13
ColorCoreSeams 46
CoreOneSidedHybrid 6
MinplusDagCore 5
TypedCoreRecognition 4
MODULES=6 DECLARATIONS=85 THEOREMS=63
AXIOMS=3 [Quot.sound, Classical.choice, propext] NONSTANDARD=0
```

## Tranche 18 library kernel replay

```text
replaying MathProofs.ATSPCore.Splice
replaying MathProofs.ATSPCore.Pins
replaying MathProofs.ATSPCore.Search
replaying MathProofs.ATSPCore.Walks
replaying MathProofs.ATSPCore.Relaxation
replaying MathProofs.ATSPCore.Recognition
replaying MathProofs.ATSPCore.Certificates
replaying MathProofs.ATSPCore.Physical
replaying MathProofs.ATSPCore.Routing
replaying MathProofs.ATSPCore.Witness
replaying MathProofs.ATSPCore.Join
replaying MathProofs.ATSPCore.Branches
replaying MathProofs.ATSPCore.Locks
replaying MathProofs.ATSPCore.Word
replaying MathProofs.ATSPCore.Board
replaying MathProofs.ATSPCore.Peel
replaying MathProofs.ATSPCore.Packing
replaying MathProofs.ATSPCore.Midpoint
replaying MathProofs.ATSPCore.Machine
replaying MathProofs.ATSPCore.Assignment
replaying MathProofs.ATSPCore.Dual
replaying MathProofs.ATSPCore.Slack
replaying MathProofs.ATSPCore.Alternating
replaying MathProofs.ATSPCore.Augment
replaying MathProofs.ATSPCore.Guesses
replaying MathProofs.ATSPCore.Streaming
replaying MathProofs.ATSPCore.Flood
replaying MathProofs.ATSPCore.Solver
replaying MathProofs.ATSPCore.Optimum
replaying MathProofs.ATSPCore.Evaluation
replaying MathProofs.ATSPCore.Magnitude
replaying MathProofs.ATSPCore.Enumeration
replaying MathProofs.ATSPCore.Rates
replaying MathProofs.ATSPCore.Work
replaying MathProofs.ATSPCore.Accounting
replaying MathProofs.ATSPCore.Totals
replaying MathProofs.ATSPCore.Prices
replaying MathProofs.ATSPCore.History
replaying MathProofs.ATSPCore.Bits
replaying MathProofs.ATSPCore.Boolean
replaying MathProofs.ATSPCore.Schedule
replaying MathProofs.ATSPCore.Relocation
replaying MathProofs.ATSPCore.Chain
replaying MathProofs.ATSPCore.OrderPorts
replaying MathProofs.ATSPCore.Gates
replaying MathProofs.ATSPCore.Clamp
replaying MathProofs.ATSPCore.Shrink
replaying MathProofs.ATSPCore.Decision
replaying MathProofs.ATSPCore.Greedy
replaying MathProofs.ATSPCore.Arithmetic
replaying MathProofs.ATSPCore.Tests
replaying MathProofs.ATSPCore.Ports
replaying MathProofs.ATSPCore.Controller
replaying MathProofs.ATSPCore.Fallback
replaying MathProofs.ATSPCore.Frames
replaying MathProofs.ATSPCore.CallRates
replaying MathProofs.ATSPCore.Dispatch
replaying MathProofs.ATSPCore.RecognizeBits
replaying MathProofs.ATSPCore.RecoveryCost
replaying MathProofs.ATSPCore.Scalar
replaying MathProofs.ATSPCore.Pivot
replaying MathProofs.ATSPCore.MatchState
replaying MathProofs.ATSPCore.MatchResult
replaying MathProofs.ATSPCore.Register
replaying MathProofs.ATSPCore.MatchWidth
replaying MathProofs.ATSPCore.MatchCompare
replaying MathProofs.ATSPCore.Switch
replaying MathProofs.ATSPCore.Adjustment
replaying MathProofs.ATSPCore.Rounds
replaying MathProofs.ATSPCore.Rows
replaying MathProofs.ATSPCore.Collect
replaying MathProofs.ATSPCore.Unit
replaying MathProofs.ATSPCore.Combine
replaying MathProofs.ATSPCore.Selection
replaying MathProofs.ATSPCore.WordFees
replaying MathProofs.ATSPCore.MeteredWord
replaying MathProofs.ATSPCore.PathBill
replaying MathProofs.ATSPCore.MatchOutput
replaying MathProofs.ATSPCore.BranchInput
replaying MathProofs.ATSPCore.EdgeTests
replaying MathProofs.ATSPCore.EdgeNet
replaying MathProofs.ATSPCore.MatchBill
replaying MathProofs.ATSPCore.RouteTable
replaying MathProofs.ATSPCore.Transitions
replaying MathProofs.ATSPCore.PathSetup
replaying MathProofs.ATSPCore.Widen
replaying MathProofs.ATSPCore.PricePair
replaying MathProofs.ATSPCore.ReachBits
replaying MathProofs.ATSPCore.GuardInput
replaying MathProofs.ATSPCore.GuardReach
replaying MathProofs.ATSPCore.GuardTests
replaying MathProofs.ATSPCore.Envelope
replaying MathProofs.ATSPCore.Polynomial
replaying MathProofs.ATSPCore.PolyArithmetic
replaying MathProofs.ATSPCore.Enumerate
replaying MathProofs.ATSPCore.Masks
replaying MathProofs.ATSPCore.Tools
replaying MathProofs.ATSPCore.RawPorts
replaying MathProofs.ATSPCore.Prescribe
replaying MathProofs.ATSPCore.PolyMatching
replaying MathProofs.ATSPCore.RowsOfBits
replaying MathProofs.ATSPCore.StepReader
replaying MathProofs.ATSPCore.Tabulate
replaying MathProofs.ATSPCore.StateSlots
replaying MathProofs.ATSPCore.Routes
replaying MathProofs.ATSPCore.PricePins
replaying MathProofs.ATSPCore.PriceLinks
replaying MathProofs.ATSPCore.CutShape
replaying MathProofs.ATSPCore.VisitCuts
replaying MathProofs.ATSPCore.LayerRun
replaying MathProofs.ATSPCore.Optimization
replaying MathProofs.ATSPCore.PolyOptimization
replaying MathProofs.ATSPCore.CodeBits
replaying MathProofs.ATSPCore.Programs
replaying MathProofs.ATSPCore.FallbackBill
replaying MathProofs.ATSPCore.PolyPrograms
replaying MathProofs.ATSPCore.Budget
replaying MathProofs.ATSPCore.CertifiedRun
replaying MathProofs.ATSPCore.StructuredTime
replaying MathProofs.ATSPCore.TickRates
replaying MathProofs.ATSPCore.Binary
replaying MathProofs.ATSPCore.SelectBits
replaying MathProofs.ATSPCore.Rewire
replaying MathProofs.ATSPCore.Prepared
replaying MathProofs.ATSPCore.DispatchBill
replaying MathProofs.ATSPCore.Adapter
replaying MathProofs.ATSPCore.EncodedSearch
replaying MathProofs.ATSPCore.OverlayBits
replaying MathProofs.ATSPCore.RecoveryRun
replaying MathProofs.ATSPCore.Family
replaying MathProofs.ATSPCore.RecoverySpace
replaying MathProofs.ATSPCore.Continuation
replaying MathProofs.ATSPCore.FullRecovery
replaying MathProofs.ATSPCore.SignedField
replaying MathProofs.ATSPCore.FieldReader
replaying MathProofs.ATSPCore.ReadSlot
replaying MathProofs.ATSPCore.TapeLayout
replaying MathProofs.ATSPCore.Gather
replaying MathProofs.ATSPCore.TapeBudget
replaying MathProofs.ATSPCore.TapeRun
replaying MathProofs.ATSPCore.TapeBounds
replaying MathProofs.ATSPCore.TapeRecovery
replaying MathProofs.ATSPCore.TapeLength
replaying MathProofs.ATSPCore.CellMachine
replaying MathProofs.ATSPCore.CellNet
replaying MathProofs.ATSPCore.CellSearch
replaying MathProofs.ATSPCore.CellRename
replaying MathProofs.ATSPCore.CellDecode
replaying MathProofs.ATSPCore.CellFront
replaying MathProofs.ATSPCore.CellScalar
replaying MathProofs.ATSPCore.CellCounter
replaying MathProofs.ATSPCore.CellWord
replaying MathProofs.ATSPCore.CellWordSim
replaying MathProofs.ATSPCore.CellWordEval
replaying MathProofs.ATSPCore.CellFallback
replaying MathProofs.ATSPCore.CellDispatch
replaying MathProofs.ATSPCore.Typed
replaying MathProofs.ATSPCore.TypedGuess
replaying MathProofs.ATSPCore.TypedDispatch
replaying MathProofs.ATSPCore.Restricted
replaying MathProofs.ATSPCore.RestrictedRates
replaying MathProofs.ATSPCore.TypedGates
replaying MathProofs.ATSPCore.TypedRecognition
replaying MathProofs.ATSPCore.TypedGuessGates
replaying MathProofs.ATSPCore.TypedGuessRecognition
replaying MathProofs.ATSPCore.CellEnumerate
replaying MathProofs.ATSPCore.TypedGuessSearch
replaying MathProofs.ATSPCore.TypedSmall
replaying MathProofs.ATSPCore.TypedSmallGates
replaying MathProofs.ATSPCore.TypedSmallSearch
replaying MathProofs.ATSPCore.CellBlocks
replaying MathProofs.ATSPCore.CellEmit
replaying MathProofs.ATSPCore.CellEmitPrograms
replaying MathProofs.ATSPCore.CellTree
replaying MathProofs.ATSPCore.CellTreePrograms
replaying MathProofs.ATSPCore.CellWrite
replaying MathProofs.ATSPCore.CellWritePrograms
replaying MathProofs.ATSPCore.CellWriteTree
replaying MathProofs.ATSPCore.CellWriteDesc
replaying MathProofs.ATSPCore.CellWriteTreePrograms
replaying MathProofs.ATSPCore.CellShare
replaying MathProofs.ATSPCore.CellShareSearch
replaying MathProofs.ATSPCore.CellShareGuess
replaying MathProofs.ATSPCore.CellShareFront
replaying MathProofs.ATSPCore.CellShareRecover
replaying MathProofs.ATSPCore
REPLAYED=186
```

## Original kernel replay

```text
replaying AdditiveCoreTSP
replaying BlockAdditiveCoreTSP
replaying ColorCoreSeams
replaying CoreOneSidedHybrid
replaying MinplusDagCore
replaying TypedCoreRecognition
REPLAYED=6
```
