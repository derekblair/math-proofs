# Numbered URM solver and postorder resource bounds

[Paper](../../preprints/general-urm-treewidth/paper.pdf) · [Forest construction](../../research/reports/2026-11-29-general-urm-treewidth/README.md) · [Signed counting](../../research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md) · [Evidence by revision](../../VERIFY-197.md)

**PARTIAL.** This map concerns the numbered solver in draft PR #197.
The [canonical Kotzig development](urm-treewidth-kotzig.md) has
a separate proof map. The numbered modules are in the research
dossier outside the default Lake targets. The 30 December build
with Lean 4.35.0 through `URMPostorderTreewidth` covered 247 local
modules, including 235 from the dossier and 12 from the canonical development.
The [graph interpretation](#the-graph-interpretation) applies to the source and graph readers.
A separate 218-module build covers [packet decoding, numbered plans and trial execution](#direct-bit-algorithm-from-graph-input).

## What the program computes

| Step | Lean result | Scope |
|---|---|---|
| Enumeration | [Program.enumeration and enumerate_strict](../../research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean) | An injective padded list key orders the attached finite set. Even a surjective layout with repeated occurrences works. |
| Collection | [URMChoice.table_exact](../../research/reports/2026-11-29-general-urm-treewidth/URMRecurrence.lean) | Each continuation has the same evaluation on collected rows and on all histories. |
| Readout | [history_readout](../../research/reports/2026-11-29-general-urm-treewidth/URMReadout.lean) and [Program.solve_spec](../../research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean) | An accepting history attains the reported maximum. Its coefficient sums all accepting contributions at that weight, including cancellation to zero. Absence means no accepting history. |
| Matching witness | [solve_matching](../../research/reports/2026-11-29-general-urm-treewidth/URMHistory.lean) | Given a valid nice decomposition and required edges in the graph, a present answer gives a matching obeying both masks and attaining that weight. This step alone does not establish unique restriction or the graph count. |
| Row count | [table_good](../../research/reports/2026-11-29-general-urm-treewidth/URMReachable.lean) and [table_length](../../research/reports/2026-11-29-general-urm-treewidth/URMSize.lean) | At most $S=(4b+2)^{15b+2}$ collected keys for $b$ slots. |
| Work units | [visits_bound](../../research/reports/2026-11-29-general-urm-treewidth/URMVisits.lean) and [collection_bound](../../research/reports/2026-11-29-general-urm-treewidth/URMCollectionCost.lean) | Count candidate visits and key comparisons. A visit may itself require multiple operations. |

## How the stack preserves the answer

1. [fits_iff and rank_log](../../research/reports/2026-11-29-general-urm-treewidth/URMTableOrder.lean)
   characterize the minimum whole-frame capacity among depth-first
   orders that compute each child once.
2. [execute](../../research/reports/2026-11-29-general-urm-treewidth/URMTableRun.lean)
   runs the chosen script over an arbitrary saved stack. A join
   consumes the arguments in their original logical order.
3. [packing](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderRecords.lean)
   uses the size, score, degree and coefficient bounds to obtain
   a uniform injective encoding on valid files. [all_nodes](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderPeak.lean)
   checks the raw rows and each collected suffix with one set of
   bounds for the entire tree.
4. [Run.interpret](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderRead.lean)
   recovers the operand tables from their frames. [Run.replay](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTape.lean)
   counts pushes and pops one bit at a time on the same bounded stack.
5. [table_stack](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderPeak.lean)
   leaves the root stored. [scheduled_stack](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderSchedule.lean)
   also drains the root. On a supplied valid nice decomposition
   with $D$ nodes and $F$ bits per frame this gives $4DF$ transfer
   units and at most $(1+\lfloor\log_2 D\rfloor)F$ stack cells.

## Adding collection to the file bound

6. [scan and scratch](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderScratch.lean)
   feed the raw rows in reverse order and update one encoded table.
   With $P$ bits per row and $n$ emissions, both files return to empty
   after $4(nP+(n+1)F)$ transfer units. When $n=0$ the empty table
   is still written and read.
7. [replay_files and scheduled_files](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderFiles.lean)
   insert that scan between operand reads and the result push at
   each instruction. With $A=S^2(1+(7b+2)^{7b+1})$ raw positions
   the three files together need at most $AP+(2+\lfloor\log_2 D\rfloor)F$
   cells and $4D(AP+(A+2)F)$ transfer units, including the root read.

The rank comparison concerns the completed stack with equal-sized
frames even for empty tables. The file bounds exclude producing the
script, conversions, decoded operands, local computation and its
workspace.

## A shared library and fixed-width evaluation

This second evaluation uses padded arrays. Its transfer count is
independent of the three-file replay. Let $D$ be the node count,
$b=t+1$ the number of slots and $u=\lfloor\log_2m\rfloor+1+B$ for
$m$ introduced edges with weights of magnitude at most $2^B$.
The logarithm uses the natural-number convention at zero.

| Step | Lean result | What the proof checks |
|---|---|---|
| Word operations | [ripple_bits, stages_full and signed_read](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGates.lean) | Carry addition and masked shifts compute modular words. Bounded signed inputs decode exactly. |
| Values | [multiply_load, compete_load and read_load](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderValues.lean) | The degree-$D$ convolution and comparison reproduce the recurrence. Tied arrays add even when every coefficient cancels. |
| Keys and branches | [book_exists and banks_short](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderBank.lean) | The finite set of good keys admits addresses. Local branch lists fit the padded rows. |
| Selection | [select_gates and fetch_le](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderMux.lean) | Both halves of each address multiplexer enter the gate count. |
| Expansion | [sweep_size and sweep_live](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderExpand.lean), [issue_size and issue_live](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderIssue.lean) | After erasing vacancies the padded rows have the ordinary enumeration order, including both join orders. |
| Collection | [insert_eq and gather_eq](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderCollect.lean) | A full frame scan per raw position implements reverse insertion. A full suffix can still receive a hit. |
| Query | [seek_eq and read_answer](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderProbe.lean) | The first live hit gives the exact score and polynomial. Presence is separate from mass. |
| Composition | [machine](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderMachine.lean), [tree_bound and scheduled_bound](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderBound.lean) | The run on banks includes the operand stack, raw slots, output frame, current gate outputs and root probe. |
| Dispatch | [edge_image and weighted](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTemplates.lean), [commands_eq and drive_eq](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderDispatch.lean) | Selecting a unit-weight template and replacing scores on selected branches recovers the bank for the command. |
| Resident input | [layouts](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderLayout.lean), [shared and scheduled_shared](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderSolver.lean) | Fixed layouts and a common library cover all trees of the specified dimensions. Space includes the library, root address, commands and dispatch. |
| Budget | [resources_le](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderEnvelope.lean), [controls_fixed and scheduled_budget](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderAdvice.lean) | Changing either mask or the weights preserves the arities and join order on a given decomposition. The total bound separates the width from the polynomial in $D,u$. |

For a supplied valid nice decomposition, the run on its commands
agrees with `Program.solve`. With $T$ bits per command and $F$ per
frame it charges $2DT+4DF$ transfer units. The sum of annotated
gates, transfers and peak bits is bounded by
$2^{40(2J+H+4)}(D+u+2)^{40}$, where $J$ and $H$ are the state and
branch widths in the [counting report](../../research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md).
Routing is fixed and constants and fanout are free.

## Constructing and running the program from bits

The [entry point](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderCold.lean)
takes a list of bits. The correctness theorem assumes graph records that agree on the
introduced edges, a sufficient signed width and a valid nice
decomposition with fixed-width vertex names. The reader gets the
dimensions from the file. No address book, library or
command sequence is a parameter.

| Step | Lean result | What changes |
|---|---|---|
| Addressing | [read_pack](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderRadix.lean), [passes_iff and resolve_locate](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderBook.lean) | Mixed-radix fields invert on all bounded candidates. Cut tests and unused-slot checks precede canonicalization. Holes and rejected rows decode to the initial key. |
| Template generation | [seedBank_eq](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderSeeds.lean), [factory_out](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderFactory.lean) | Integer coefficients at one and the local unit score recover each polynomial branch. A cached vector of decoded addresses supplies all banks in computable kind order. |
| Search domains | [resolution_le and seedTrials_le](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrials.lean), [factoryLimit_power](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderFactoryBound.lean) | The [cut and permutation bounds](../../research/reports/2026-11-29-general-urm-treewidth/URMSearchCost.lean) cover rejected orders and all emitted keys. The trial bound depends on width alone. |
| Plan | [plan_emit and references_exact](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderPlan.lean), [patchStream_eq](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderPatch.lean) | Each subtree computes its rank and prepends its instructions to any tail. The references contain every introduced edge once. Sequential payloads can follow that order. |
| Graph input | [route_spec](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderRoute.lean) | Test both endpoint orders against every record. A hit chooses two mask bits and a signed weight. All records for a referenced edge must agree. |
| Bit formats | [Codec.roundtrip](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderCodec.lean), [boot_write](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderFormat.lean), [readTree_bits](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTreeBits.lean), [readSource_bits](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderSource.lean) | Source, program and reply readers preserve an arbitrary suffix. The program uses exactly the previous resident bit allowance. |
| Driver | [assemble_boot](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderAssemble.lean), [cold_eq and ideal_spec](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderCold.lean), [receipt_total](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderCharges.lean) | The entry point parses, constructs and reads back the program. Transport failure is distinct from a successfully decoded absent answer. |
| Readout | [solve_all](../../research/reports/2026-11-29-general-urm-treewidth/URMActivity.lean), [uniform_solver](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderUniform.lean) | [Empty compression](../../research/reports/2026-11-29-general-urm-treewidth/URMEmptyScan.lean) and the slot invariant remove the root filter. The score is maximal over all surviving numbered histories and the coefficients sum their contributions at that score. A present score has a matching witness if requirements are graph edges. |
| Canonical source | [generate_spec and generated_solver](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGenerate.lean) | With a valid decomposition and the edge weight bound above, output one record per reference, smaller endpoint first. The generated file meets all the input promises with $m$ records and the scheduled width $u$. |

For an input of $I$ bits the sum of predicate trials, plan visits,
annotated gates, transfer units and the measured peak is at most
$167 \cdot 2^{40(2J+H+4)} I^{40}$. The bound includes the source,
three representations of the program, routing gate outputs, reply
and the evaluator workspace. The fully padded construction grows
quickly. Even one slot gives a 68-bit address and thus $2^{136}$
address pairs per bank.

## The graph interpretation

[Histogram](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderOptimum.lean)
specifies the result directly on edge sets. Assume a valid nice
decomposition and that every requirement is a graph edge. The
allowed mask may include nonedges. The answer is absent exactly for
infeasible masks. Otherwise a uniquely restricted matching attains
the greatest signed weight, and coefficient $i$ counts all distinct
such maximizers of size $i$. At least one coefficient is positive.
With zero weights this gives the whole size distribution.

1. [Forced selection](../../research/reports/2026-11-29-general-urm-treewidth/URMForcedSelection.lean)
   and [splitting the masks](../../research/reports/2026-11-29-general-urm-treewidth/URMMaskSplit.lean)
   isolate a matching. The [terminal proof](../../research/reports/2026-11-29-general-urm-treewidth/URMCutWitness.lean)
   recovers agreeing ranks and a full safe run. The
   [converse](../../research/reports/2026-11-29-general-urm-treewidth/URMCutComplete.lean)
   follows the ranks through the actual branch lists.
   [solve_optimal](../../research/reports/2026-11-29-general-urm-treewidth/URMCutOptimum.lean)
   gives the optimum independently of the signed sum.
2. [guided_book](../../research/reports/2026-11-29-general-urm-treewidth/URMLevelProgram.lean)
   distinguishes positions even when their profiles agree.
   [labelled_root](../../research/reports/2026-11-29-general-urm-treewidth/URMLevelSolver.lean)
   gives two permutations of one list, onto forced positions and
   onto dense endpoint orders, matching each length to the number of
   levels. Consequently `numbered_balance` holds at every score.
   The endpoint [reference polynomial](../../research/reports/2026-11-29-general-urm-treewidth/URMScoreCells.lean)
   counts each successful matching once.
3. [histogram_of_valid](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderHistogram.lean)
   specializes to integer polynomials. The size of any attaining
   matching gives a positive bin. The same module proves
   `cold_histogram` for the source above and `graph_histogram` for
   the graph file below, including suffix preservation.

## Starting from an edge file

| Step | Checked result |
|---|---|
| File | [Packet.encode_exact](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderPacket.lean) writes unary vertex width, score width and edge count, then one correctly labelled record per edge in any order and orientation. No tree or width parameter is supplied. |
| Decomposition | [path_valid](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderFrontier.lean) retains a vertex from first to last use. [path_nodes_exact and path_iff](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderPath.lean) give $1+m+2v$ nodes for $m$ edges and $v$ incident vertices, and characterize the minimum width over join-free decompositions by edge orders. |
| Scan | [prepare_eq](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderScan.lean) constructs the path and recovers its width by a running maximum. The endpoint tests use $2m(m-1)(32p+4)$ gates for $p$-bit vertices. |
| Templates | [cached_eq](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderCache.lean) stores decoded keys using $2^J J$ bits. [widen_factory](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderCompact.lean) recovers every header from one file per slot count using a selection bit and sign bit per entry. |
| Expansion | [expansion_budget](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderWiden.lean) bounds execution by $2Y$ instructions and $16Y+3$ bits at every prefix for program length $Y$. [graph_eq](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraph.lean) connects this to the original driver. |
| Slots | [Pins](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderPins.lean) maintains an inverse slot table. [start](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderRoll.lean) identifies the accumulated sockets with the postorder plan. [driver_histogram](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderCarry.lean) runs this version with the same histogram guarantee. |

For $N$ graph bits, let $t'$ be the width of **this** order. Write
$B_t(I)=167 \cdot 2^{40(2J+H+4)}I^{40}$ at $b=t+1$. The graph driver
charges at most $22B_{t'}(40N^2)+150N^3$. The variant with the
slot table also reserves at most $188N^3$ bits for two tables and
the tape, giving $22B_{t'}(40N^2)+338N^3$ in all.

## Obtaining ordinary treewidth

The final theorem [Shape.Fold.treewidth_histogram](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTreewidth.lean)
takes a promised graph packet with graph-edge requirements. The
driver reads no decomposition and no width. In the following
chain $m$ counts edges, $N$ counts graph bits and $t$ is treewidth.

| Step | Lean result |
|---|---|
| Choosing bags | [Bags.best_width](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderBags.lean) equates the minimum with ordinary treewidth by assigning edges to covering bags and adding isolated vertices in the converse. [Shape.minimal](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderShape.lean) erases any nice witness without increasing width. |
| Normalization | [Bridge](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderBridge.lean) and [Shape.valid](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderBranch.lean) construct equal bags at joins. [Shape.normalize](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderShapeSize.lean) gives at most $1+5m+\max(m-1,0)(t+3)$ nodes. |
| Search | [candidates_iff](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderShapes.lean) and [candidates_length](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderShapeCount.lean) characterize the exhaustive list. [scan_eq](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderFold.lean) visits it in order without materializing it. [select_eq](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderFoldFile.lean) preserves the first minimum. |
| Search space and traffic | [files_bound and traffic_bound](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderFoldBudget.lean) charge at most $3N$ bits per comparison for the three files. [Packet.Exact.linear_size](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderBest.lean) bounds the selected source by $I=(t+13)N$. |
| Pending subtrees | [walk_start](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderWalk.lean) handles arbitrary joins. [prefix_space](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderStack.lean) covers every serialized boundary, including the socket tape. [stack_peak and rereads_le](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderStackPeak.lean) give exactly one plus the root rank in jobs and at most $D(D+1)/2$ node visits for rereading. |
| Bit operations | [clocks](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderShuttle.lean), [row_run](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderShuttleRow.lean) and [sweep](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderShuttleFile.lean) implement a sweep in $b(4p+6)$ instructions. [lookup, delete and insert_key](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderShuttlePins.lean) give the required updates. |
| Composition | [visit_eq](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderShuttleTree.lean) counts sweeps. [meter_prefix and meter_total](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderShuttleTrace.lean) recover the count from the serialized jobs at every prefix and at termination. [tick_file and combined_space](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderShuttleJobs.lean) connect them to the stack. [The slot driver](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderShuttleDriver.lean) agrees with the [typed version](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderStackBest.lean). The [folded search](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderFoldDriver.lean) supplies the same tree and histogram. |

Write $Q=m!2^m\operatorname{Cat}_{\max(m-1,0)}$ for the number
of candidates, including one at $m=0$. The combined charge is
$22B_t(I)+50I^4+3I^2+3+3NQ+6N$. The [counting report](../../research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
breaks it down by operation.

For the same run, [treewidth_peak](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTreewidth.lean)
reserves $2B_t(I)+9I^3+15I^2+4N+3$ bits for the graph, any one
comparison, the [two bit machines and their saved data](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderRetained.lean)
and the peak field in the solver output. This bound is independent
of the trial count $Q$.

## Direct bit algorithm from graph input

Pages 38–56 of the [paper](../../preprints/general-urm-treewidth/paper.pdf#page=38)
give a written bit algorithm for the signed optimum and size histogram.
It uses the numbered recurrence and avoids materializing the branch
library. The [separator construction](../../research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md)
gives an edge shape of width $w\le 4(t+1)$ without a supplied width.
It can stop below the last guess. It need not find an optimal shape.

The [218-module check](../../research/reports/2026-11-29-general-urm-treewidth/urm-bit-pass-check.sh)
runs on Lean 4.35.0 over `Init`. It does not import the Mathlib graph
development. The packet determines the script and operand order.
Given key and proposal widths $J,H$, first-hit insertion bounds every
table by $2^J$ rows. The proposal function and payload competition
remain parameters. The following table covers
the original controller and its abstract job interface.

| Module and result | Scope |
|---|---|
| [Run.split, growth](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderBitRun.lean) | A successful run is a prefix of a halting one from the same input. One-cell growth per step gives a prefix bound. |
| [Packet.step, storage](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderPacketHead.lean) | Nine modes operate on nine stacks. Count all unary clocks, both payload stacks, unread input and four control bits. |
| [Packet.read, budget](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderPacketTime.lean) | The machine extracts the dimensions and raw rows of a correctly framed packet in at most $4N$ steps and $5N+s+7$ bits with a suffix of $s$ bits. The suffix survives unchanged. The row contents are arbitrary. |
| [Trial.schedule, cycle_eq, peak](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialClock.lean) | Borrow and rewind on a single $a$-bit counter with $D$ unary node marks. There are $D(5\cdot2^a-2)$ transitions and at most $D+a+2$ live bits. The trace is a proof object. |
| [indices, visits, pause](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialOrder.lean) | The $D2^a$ offers run in descending unsigned order per node. At each pause the accepted rows form a suffix of the ascending list. |
| [grid_eq, grid_collect, grid_space](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialGrid.lean) | At $a=2J+H$ the high, middle and low fields index left row, right row and proposal. After removing misses the result has the exact nested order, including duplicates. Any invariant for collected suffixes transfers to the event boundaries. |
| [Call.embed, Service.total](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialService.lean) | A client may use and restore the physical word stack during a call. Charge each client step and bound storage inside calls. |
| [Jobs.close, passes](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialPass.lean) | Index zero closes the node even on rejection. The clock implements successive table updates if both operand lengths fit $2^J$. |
| [Process.execute, tables](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderPacketPass.lean) | Compose framing, setup and the client. Decoding needs to commute with scheduled events only. Time and peak bounds require the local contracts below. |
| [Tree.bag_sides, split, Calls.bound](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderSeparator.lean) | Centroid loads, partition of whole components with multiplicity, and a visit bound from decreasing pending interior mass. |

### Physical graph input

The notation below uses $p$ for the name width, $u$ for the number of
weight bits before the sign and $m$ for the record count. The Lean
reader calls $u$ its `w` field. In the paper $w$ is the junction width.

| Module and result | Scope |
|---|---|
| [Graph.recover](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphColumns.lean) | The five stacks recover every ordered record, including both masks and the full signed word. Word fields arrive low bit first. The newest record sits on top, high bit first. |
| [Reader.read, budget](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphReader.lean) | From the framed data, $m(2p+2u+9)+2$ transitions suffice. One unary stack times both names, then the weight. Storage never increases after reserving the sign mark. |
| [Setup.prepare, front](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSetup.lean) | Reuse the actual packet stacks. Through handoff, $7N+3$ steps and $5N+s+10+Z$ bits suffice for an initial client of size $Z$. All parked stacks count. |
| [Graph.parse_packet, specification](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphInput.lean) | The executable observer freezes at handoff and uses the recovered records in the separator search. The result preserves the suffix, dimensions and every occurrence with its original payload. |
| [Probe.probe](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphProbe.lean), [directed, substitute](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAdjacency.lean) | On prepared query words the directed incidence test restores the endpoint stacks, query and row count in $m(3p+4)+3$ steps and $m+2(p+mp)+5$ bits. These local figures exclude parked fields. Replacing the list predicate by the adapter preserves the search output. |
| [Dict.update](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphDictionary.lean), [Labels.one](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphLabels.lean) | Scan two copies of the name dictionary for membership, prepend on a miss and maintain a unary entry count. Consume the newest row first, right name before left. |
| [Labels.eq_labels, build, budget](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSupport.lean) | This order gives exactly the last-occurrence order in `Build.labels`, including the zero-bit case. Restore the endpoint columns and counts in at most $6N^2+N$ steps and $3N+1$ local bits. |
| [Index.read_file, recover, search_eq, front](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphIndex.lean) | From raw input through the dictionary, $6N^2+8N+3$ steps and $6N+s+29+Z$ bits suffice. The dictionary and restored columns give the same search as the original records. |
| [Query.directed, call, adj_eq](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphQuery.lean) | Two names held in dictionary format, every bit doubled with the low bit on top, are popped in lockstep onto the query. The pair of first components puts the high bit of each name on top, which is the column order. The probe then runs inside the pass and the restored query is popped back onto both registers. The call takes exactly $2p+m(3p+4)+6$ steps and at most $m+6p+2mp+7$ bits at every prefix, and answers exactly the adapter of the checked search. Unequal registers stall. |
| [Cursor.run, take, give, stall](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCursor.lean) | A unary clock of $p$ marks delimits one name on a dictionary-format tape that may hold many. The pop phase reverses the doubled name onto a turn stack and the push phase reverses it again onto the target, so the low bit is on top again. One move takes exactly $2p+2$ steps, the start is the peak, and a source shorter than the clock stalls. Loading the top dictionary name into a register and storing it back are the two orientations. Rearming the pass between moves and exchanging the tape roles is left to the controller. |
| [Sweep.sweep, call, table_eq, answer_eq, stall, form_stall](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSweep.lean) | Two dictionary-format tapes are enumerated pair by pair. The left dictionary is consumed once, each name being loaded into the left register and parked; for every left name the right dictionary is consumed onto a parked tape, each name being taken into the right register, asked by the query pass and parked, and the right names are returned before the next row; finally the left dictionary is recalled. The clock of $p$ marks is never consumed: popped symbols park a mark on a spent stack and pushed symbols return it. Name counts are unary marks whose in-flight mark is carried between the source and target counts, so zero-bit names are enumerated by their marks. Every move conserves storage and takes exactly $2p+2$ steps. For $d$ and $d'$ names and $m$ records the sweep takes exactly $d(d'(8p+m(3p+4)+12)+6p+8)+2$ steps and at most $m+2mp+5+p+(d+d')(2p+1)+4+dd'$ bits at every prefix, the halt being the peak. The answer stack is the reversed row-major table of the directed occurrence predicate, and each answer is the adapter of the checked search. A source shorter than its count stalls in the move and unequal registers stall in the formation. |
| [Matrix.pass, sym_eq, sweep_transpose, sym_mem, search_congr](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphMatrix.lean) | `VertexCut.links` keeps an arc from $x$ to $y$ when either orientation is an edge. `Build.search_congr` proves that two oracles with the same symmetric closure give the same trial count, guess and tree, and `Build.search_symmetric` instantiates this for the closure. The aligned transpose of the directed table is the sweep of the packet with the two names of every record exchanged, whose pair probe is the same two endpoint columns paired the other way (`tape_swap`, `sweep_transpose`). The matrix pass pops both answer stacks in lockstep and keeps the disjunction in exactly $dd'+1$ steps with the start as the peak at $2dd'+1$ bits. The output is the symmetrized table in row-major order, the order in which `links` visits the pairs, and `sym_mem` identifies each entry with the membership question that `links` asks. Unequal stacks stall. |
| [Links.packet_pass, links_out, links_unique](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphLinks.lean) | Consume the table, restore both dictionaries and write one tagged arc per hit. For $h$ hits the exact time is $d(d'(6p+7)+6p+8)+2+(4p+8)h$. The start plus $(4p+8)h$ bits covers every prefix. Pairing a dictionary with itself gives precisely the reversed list of links. The tape determines that list among arc lists with names below $2^p$. |
| [Copies.pass, peak, packet_pass, network_pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCopies.lean) | Restore arc order and expand each capacity in place above an output tail of $s$ cells. With supplied unary $b=2(p+2)$ and $r$, copying $a$ arcs takes $a(1+(r+1)(2b+2)+r+1)+1$ steps. The final $b+r+2b(r+1)a+2s+3$ bits are the peak. Use the links output, then the supplied protected terminal arcs at the same multiplicity and the free bridges at unit multiplicity. The encoding agrees with the full split network. |
| [Terminals.enumerate, search, peak](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphTerminals.lean) | For $q$ terminal positions and $c$ trials, take at most $3c+q-2$ control steps and $2q+2$ bits. Given the trial reply at each leaf, the offer count and first success agree with the logical walk. Exhaustion takes exactly $3\cdot 3^q-2$ steps and returns all unary marks. |
| [Limits.reply, advance, search](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphLimits.lean) | With distinct vertices and distinct terminals drawn from them, update six unary stacks alongside enumeration. Size rejection takes no extra transitions. Only a passing leaf needs a cut reply, with the unused deletion marks as budget. Storage including the controller is at most $5k+3q+2$ bits from supplied allowances. |
| [Allowances.pass, launch](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAllowances.lean) | From the unary guess $k$ and current vertex count $d$, test $d\le 3k+1$, restore both counts and load positions and allowances in $3k+2\min(d,3k+1)+4$ steps and $d+9k+4$ bits. |
| [Survivors.prefix_pass, eval_prefix, cut_eq](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSurvivors.lean) | Given a dictionary of distinct names, take its first $q$ entries as terminals. Restore the entire dictionary and the choice stack. Generate the deleted names, both terminal classes, two surviving dictionaries, counts and flags in $d(3p+4)+q+5$ steps and at most $p+6d+2q+8dp+4$ bits. |
| [Bridges.launch_pass, network_pass, Clocks.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphBridges.lean) | For $j$ names across the two terminal and surviving lists, write both protected and free stacks in $j(3p+6)+5$ steps and $p+4j(p+2)+6$ bits. Generate the source, sink and both widths from the name clock in $2p+4$ steps and $8p+17$ bits. |
| [Port.block, whole, test](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPort.lean) | A fixed-width move can erase, transfer or duplicate a node in $2(p+2)+3$ steps. A comparison restores both registers for the same cost. A whole stack of $s$ cells costs $2s+3$ steps. |
| [Residual.dispatch, rewind, lookup](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphResidual.lean) | Restore reached words after membership tests. The control retains a fixed set of return sites. No loop depends on an externally supplied number of arc or node records. |
| [Residual.frontier, exactPair, first](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFrontier.lean) | Find and remove exactly the first crossing or specified arc. The unread suffix and every preceding occurrence keep their order. |
| [Residual.extend, run_eq, run_good](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphHistory.lean) | Trace parents backwards and replay path arcs forwards. The history represents the same functional table as Flow.explore and gives the same reached list or ordered residual. |
| [Residual.discovery, backtrack, pushPath](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAugment.lean) | Charge first-crossing scans, history writes, path reconstruction and a first-occurrence erase for every reversal. |
| [Residual.drain, complete, pass, halt](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCut.lean) | On $M$ unit arcs with fitting names, unary budget $r$ and node-width clock, return the exact Flow.decideCut bit and reached words in $O((r+1)(M+1)^3(p+2))$ transitions. The transition count includes clearing the arc and history tapes and draining unused budget marks. |
| [Residual.advance, growth, peak](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSpace.lean) | Count the active tapes, reserve for returns and unary marks. For transition bound $T$ the allowance for every prefix is $(2M+3)(p+2)+r+2T$ data cells, at most two bits each. The `Stored` model excludes finite control and Lean closure representation. |
| [Recover.pass, search_eq](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRecover.lean) | Given $v$ surviving names and $l$ reached nodes, return deletion and input-side bits in dictionary order. Time is $v(l+1)(3p+6)+3$ and peak storage is $p+2(vp+l(p+2)+v)+8$ bits. The dictionary and reached tape are restored. The free flags are consumed. |
| [Reply.input_eq, cut, recover](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphReply.lean) | For a terminal prefix and a complete choice stack, use the generated arc stacks and copy outputs, identify the halted bit with Limits.cut and read both columns on success. Theorems identify the interfaces between individual traces. |
| [Client.limit, bound, schedule](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphClient.lean) | Pause at admissible assignments, launch with prepared tapes and resume at the residual halt. With $L=d+(k+1)(3d+d^2)$ and $T$ the time bound on $L$ arcs at budget $k$, charge at most $3c+q-2+c(T+1)$ transitions for $c$ trials. |
| [Client.storage, answer, split](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAnswer.lean) | For $3k+1<d$, start the schedule from the initialization output. On success use the reached tape and restored choices to recover the first ordered deletion list in two parts and the side on all survivors. Preparation, setup and recovery have separate charges. |
| [Segment.stage, prefixBound, Exchange.pass, restore](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphExchange.lean) | Compose traces with a charged transition between phases. Exchange the tracks of $mp$ endpoint pairs in $2mp+2$ steps and recover the original columns with a second exchange. |
| [Weave.count, pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphWeave.lean) | Run both directed sweeps, consume their answers in the matrix pass and write links in order. Count the held columns and both dictionaries throughout. |
| [Capacity.call, pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCapacity.lean) | Expand the three arc stacks in one output, charging the extra copies only for links and protected arcs. In $2r+2$ further steps restore the allowance and supply a private unary search budget. |
| [Preparation.pass, halt](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPreparation.lean) | From the graph, dictionary, assignment and unused allowance, reach the exact ordered network and recovery data. The uniform bounds $P,P_*$ use $d$ names and $m$ rows. |
| [Scratch.pass, partition, size](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphScratch.lean) | Separate the returned data from the temporary stacks. On failure discard both name files. On success retain them with both counts, flags and reached words. Pop each discarded symbol. |
| [Attempt.Fits, pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAttempt.lean) | Lend the graph, dictionary, choices and allowance through preparation, the residual search and scratch release. Return them intact in at most $A=P+T+P_*+3$ steps, where $T$ is the residual bound above. |
| [Schedule.restored, pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSchedule.lean) | With $q$ terminal names and $c$ trials, charge at most $3c+q-2+c(A+1)$ steps, including every admissible launch. The space bound is independent of $c$. |
| [Reset.size, pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphReset.lean) | Pop the position marks, six counters, assignment and reached tape on the way out of the call. |
| [Separate.leaf, split, prefixBound](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSeparate.lean) | From unary $k$, the graph and a counted dictionary, initialize and return a leaf, exhaustion or the first successful answer. The time includes recovery and cleanup. The space bound applies to every prefix. |
| [Pairing.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPairing.lean) | Turn the two endpoint columns into aligned pairs in $2mp+2$ steps. |
| [First.pass, children](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFirst.lean) | Read the packet, retain its suffix, form the incident dictionary and run the root call at $k=1$. For a hit the output determines the parent bag and both ordered child problems. This last decoding is a list computation. |
| [Scatter.scan](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphScatter.lean) | Write the enabled names into three counted files, preserving the width clock and order. |
| [Spool.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSpool.lean) | Regenerate the terminal count, debit initial deletions and prepare two reversed copies with separate tags. |
| [Fan.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFan.lean) | Route the side classes, then prepend all deletions. Bound every prefix and give the exact step count. |
| [Children.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphChildren.lean) | Identify the bag and both physical child dictionaries, including total, boundary and interior counts. |
| [Expand.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphExpand.lean) | Compose separation and writing at any guess. Return the graph and dictionary on all exits. |
| [Frame.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFrame.lean) | Push and pop a counted file above an arbitrary stack with a leaf or fork marker. |
| [Agenda.route, resume](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAgenda.lean) | Release obsolete counts, park a right child, emit the bag and reload the waiting dictionary. |
| [Traversal.fork](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphTraversal.lean) | Compose both children, restore the caller’s stack and propagate failures through siblings. |
| [Descent.enter](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphDescent.lean) | Bound each visit uniformly over smaller dictionaries and all terminal assignments. |
| [Descent.grow, pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphGrow.lean) | Execute one whole guess, including failure paths, with at most $2i+1$ visits for $i$ root interior names. |
| [Guess.attempt](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphGuess.lean) | Make a backup by streaming a frame to two destinations. Pop a failed output and increment the unary guess. |
| [Guess.search](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRepeat.lean) | Retry from the saved root until the same guess and bags as the list search. |
| [Planner.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPlanner.lean) | Start on the packet with an arbitrary suffix. Preserve the columns and certify the accepted ordinary bag witness. |
| [Unpack.fromPacket](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphUnpack.lean) | Recover exactly `Graph.plan` from the returned stack and parked data by an executable list interpretation. |
| [Restore.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRestore.lean) | Erase the guess and root backup and unpair the endpoint columns in $j+d+dp+2mp+3$ steps. |
| [Mask.one](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphMask.lean), [Mask.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCensus.lean) | Run both membership probes on each record and restore the dictionary, columns, clock and count, including at zero width. |
| [Coverage.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCoverage.lean), [Claim.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphClaim.lean) | Replace reverse bag frames by forward coverage bits. Spend each live bit at the first hit and push the resulting occurrence masks. |
| [Owners.agree, numbered](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOwners.lean) | Read the masks by position in restored columns. The interpreted shape and plan coincide with the list algorithms. |
| [Groups.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphGroups.lean), [Volume.boundFile](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphVolume.lean) | Charge all post-search transitions. The successful file has at most $(2d+1)(1+(4j+1)(1+p))$ symbols. |
| [Allocate.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAllocate.lean) | Start at the packet and suffix. Halt with the restored reader fields and positional groups. Bound time and every storage prefix. |
| [Trim.step](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphTrim.lean), [Trim.attach](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphChain.lean) | Scan one reversed mask, write a right-associated chain of unary row indices and defer the parent fork until the chain is complete. |
| [Trim.visit](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPrune.lean), [Trim.addresses, exactTree](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAddresses.lean) | Prune empty children with one pending bit per subtree. The leaves permute the original positions. Fetching the rows by position gives the ordered grouping. |
| [Trim.pass, Trimmed.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphTrimmed.lean) | For $k$ bags, $f$ binary headers and $m$ rows, trimming takes $k(3m+4)+f+m(m+1)+1$ steps. The composed run starts on packet bits, restores the reader stacks and keeps only the address file alongside them. |

The observer's fuel bounds evaluation of a trace. The transitions do
not inspect this number. Query words are produced by a charged pass
from names in dictionary format, one name moves between the
dictionary, a register and other name tapes at bit cost, and both
dictionaries are enumerated pair by pair at bit cost, which hands the
search a materialized adjacency table. A second sweep with the two
endpoint columns paired the other way gives the aligned transpose, and
the matrix pass reads both tables in lockstep and keeps the
disjunction, so the search receives its symmetrized table in the order
in which `links` visits the pairs. The search depends on the adjacency
only through that closure (`Build.search_congr`). The link writer consumes that
table. The copy pass supplies the parallel arcs in the order expected
by the flow search. [Pages 45–47](../../preprints/general-urm-treewidth/paper.pdf#page=45)
give the construction. The [independent audit](../../research/reports/2026-11-29-general-urm-treewidth/urm-residual-audit.py)
compares the bit traces with exhaustive cuts, exact step counts and
ordered output words. The first controller isolates the residual
search. The second runs preparation inside each admissible trial and
empties scratch before resuming. The full bounds appear on
[pages 47–49](../../preprints/general-urm-treewidth/paper.pdf#page=47).
The packet alone suffices for all guesses. The returned name files
carry explicit counts even for zero-width names. If the initially
deleted list is $Z$, the second file contains exactly the names outside
$Z$ in dictionary order. The deletion and side bits therefore suffice
to recover the child lists. The writer stores the boundary above the
interior, ready for the next expansion. A fresh frame stores each
waiting right dictionary. On exhaustion the controller completes
the waiting calls before clearing the entire failed output.

The [packet-to-bag bound](../../preprints/general-urm-treewidth/paper.pdf#page=49)
uses the actual accepted guess and counts every failed run. See the
[formulas](../../research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md#from-the-separator-to-the-bag-stack)
for exact writer time and traversal allowances. The reversed preorder
stack carries bag names and arity. Reading it from the top sees the
right child first. The list decoder restores both children in order.
Trial counts can be set to zero because record coverage ignores them.
[Pages 51–52](../../preprints/general-urm-treewidth/paper.pdf#page=51)
charge [grouping by occurrence](../../research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md#from-bags-to-record-positions).
The output tape identifies each row by position even when all its
fields coincide with those of another row. The [trimming pass](../../research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md#from-masks-to-the-trial-desk)
on [pages 52–53](../../preprints/general-urm-treewidth/paper.pdf#page=52)
also produces a physical preorder of the trimmed tree. Its leaves
are row addresses. Converting this file to a numbered tree still
uses a list interpretation.
The [ownership audit](../../research/reports/2026-11-29-general-urm-treewidth/urm-owner-audit.py)
compares every claim against an independent search over the exported
bags, then checks the reconstructed shape by occurrence index.
The [address audit](../../research/reports/2026-11-29-general-urm-treewidth/urm-address-audit.py)
parses the physical output, checks the exact step count and tests
slot assignment and both directions of selector traversal.

### A checked search from records

[Build.grouping](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGrouping.lean)
takes any list of records with an endpoint projection into pairs of
natural names. There is no width, bag tree or cut oracle among the
program arguments. Let $t$ denote the least width of ordinary rooted
bags covering the induced record graph on the incident names.
For $m$ records the result consists of a terminal assignment count,
a guess $k$ and a trimmed binary tree. Its leaves are a permutation
of the records, $1\le k\le t+1$ and its measured junction width
is at most $4(t+1)$. This includes the empty file. The total tested
assignments are at most $(t+1)2m3^{3(t+1)+1}$, including failed guesses.

| Checked step | Result |
|---|---|
| [Flow.augment_spec, minimum, failed](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderFlow.lean) | The outgoing cut identity on every Boolean side survives unit reversals, including cancellation. Failure excludes every cut within budget. |
| [VertexCut.encode_cost, minimum, success_iff](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderVertexCut.lean) | A fixed terminal split gives an exact minimum deletion or a proof that the budget is too small. |
| [VertexCut.links_congr, network_congr, search_congr](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphMatrix.lean), [TerminalSearch.run_congr](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphMatrix.lean), [Build.grow_congr, scan_congr, search_congr, search_symmetric](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphMatrix.lean) | Two adjacency oracles with the same symmetric closure give the same links, network, cut, terminal search, growth, scan and search, including the trial count and the returned tree. The search therefore reads a directed table only through its symmetric closure, which is what the matrix pass materializes. |
| [VertexCut.measured_spec](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderFlowWork.lean) | For $n$ live vertices and budget $r$, at most $r+1$ searches and $(r+1)(n+(r+1)(3n+n^2))^2$ individual frontier tests. A test uses list membership. |
| [walk_bound](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTerminalSplit.lean), [trials, found, failed](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTerminalSearch.lean) | Three marks per terminal. Count all tested assignments and recover a deletion and a Boolean color on survivors. |
| [of_classes](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderColor.lean), [decision](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderComponents.lean) | For a distinct set of $3k+1$ terminals the search succeeds iff some deletion of size at most $k$ leaves at most $2k$ terminals per component. |
| [Tree.witness_iff](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderOrdinary.lean), [heavy, constant_side](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderBagRegion.lean), [Witness.separator](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderBagCut.lean) | Binary and unrestricted branching give the same bag bounds. Descending through heavy subtrees gives success at $k=t+1$ on every induced subproblem. |
| [child, consume, combine](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderBagChildren.lean), [grow_spec](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderBagBuild.lean) | The two children inherit the separator and their respective color classes. Boundaries fit $3k$ and the interiors together shrink. Check connected occurrences and coverage as well as the charge on failure. |
| [Shape.of_witness](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderBagShape.lean), [Build.group_bound](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderBagSearch.lean) | Search by increasing guess, assign whole records in preorder and bound the distinct endpoints at a junction including outside incidences. |

The [separator report](../../research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md)
distinguishes the unit-arc list implementation from the dense matrix
implementation used for the written bit estimate. The Mathlib graph
driver still uses exhaustive search. The new conversion below uses
occurrences, preserving repeated records. Its validity judgment is
separate from `NiceTD.RootValid` for a simple graph.

### From junctions to a numbered script

For exterior names $O$ and child supports $A,B$, let
$Q=((A\cup B)\cap O)\cup(A\cap B)$. The inherited names are exactly
$Q\cap O$. The left child needs $Q\cap A$, the right $Q\cap B$.
Slot numbers stay fixed on these intersections.

| Module and result | Scope |
|---|---|
| [Slots.assign_ok](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSlots.lean) | Extend the inherited injection by choosing the least free index in $b=w+1$ slots. The fallback is unreachable when the junction fits. |
| [Legal.injects, raise_ok, lower_ok](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphNice.lean) | Each addition is fresh in the whole subtree. A drop removes a live name. Map changes off the bag preserve the derivation. |
| [Slots.build_ok, number_ok](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphNumber.lean) | Raise both children to the same junction and join on a common injection. Their supports intersect only there. Drop internal names. Each edge operation carries its record and endpoint slots. |
| [Graph.planned](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPlan.lean) | From bits, a tree with empty root and one edge operation per input occurrence in permutation order. Its width $w$ is at most $4(t+1)$. With $b=w+1$ it has $D\le(2m+1)(3b+2)$ nodes. |
| [Script.execute, scheduled](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphScript.lean) | The postorder script uses the right child on top and preserves an arbitrary saved stack. The scheduled event fold leaves just the recursive root table when operands fit. |
| [Keyed.collect_eq, bound, fits, scheduled](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCollect.lean) | First-hit insertion on packed words agrees with typed insertion. Updating only the payload preserves distinct $J$-bit keys, even after cancellation. The $2^J$ row bound holds for every collected suffix and discharges operand fit. |
| [Graph.plan_eq, resources, machine](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphMachine.lean) | Specialize the conditional packet-to-table theorem to the computed script, typed branch outputs and first-hit collection. No width witness or independent operand-size premise is required. |
| [Simple.root, lookup_both](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSimple.lean) | On loopless records with distinct unordered keys, verify coverage, distinct endpoints, fresh edges, disjoint join keys and payload lookup in either orientation. The predicates are local to this development. |
| [Slots.least, lower_wired](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphVacant.lean), [Graph.schedule_eq](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphReslot.lean) | Traverse from the empty root ignoring the annotated indices. Reinsert a forgotten name into the least vacant slot on descent. The resulting numbered tree is identical. |
| [Occupy.pass, peak](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOccupy.lean), [Allot.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAllot.lean) | Reserve every inherited slot before selecting any vacancy. Given the requests for $q\le b$ distinct junction names, write the reversed slot words of `Slots.assign` in at most $q(6(b-1)+10)+2(b-1)+7$ steps. |
| [Dress.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphDress.lean), [Edits.assignSweep](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphEdits.lean) | Use a reversed selector to prepend adds or drops to a preorder body, or a forward selector to emit their fields and restore the slot words. |
| [Edits.routed, numbered](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphEdits.lean), [Write.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphWrite.lean) | Separate the tag and index stacks from the two mask columns and signed words in leaf order. With these stacks and both widths supplied, write `Serial.preorder` and clear the scratch in at most $D(2u+2(b-1)+11)+b+u+1$ steps for score width $u+1$. |

The [packet audit](../../research/reports/2026-11-29-general-urm-treewidth/urm-column-audit.py)
generates raw wires independently. It replays a script with vertex
names attached to introductions and forgets. Erasing those annotations
must reproduce `Script.emit` command by command. The audit reconstructs
the ordered grouping from the slots and checks all joins and payloads. Its 1,041 fixtures include zero widths, sparse labels,
loops, contradictory masks and duplicate records. These last cases
exercise the packet and occurrence semantics.

The same packets exercise the physical prefix, the [preorder writer](../../preprints/general-urm-treewidth/paper.pdf#page=55),
the final setup passes and a local close at every instruction. The
writer receives the fields of the list plan. The local close starts
from synthetic completed tables.

### Producing the reverse script and both clocks from the planner output

Write $g=\lfloor\log_2(b+1)\rfloor$ and $W=121b+22+g(42b+12)$.
The packet has $N$ bits before the suffix. Let $X$ count the client
data left by the planner in addition to the setup controller.

| Module and result | Scope |
|---|---|
| [Serial.preorder, body_length](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSerial.lean) | The preorder file of a numbered tree has a unary header of $b=w+1$ marks for the measured width $w$, then each node's command word low bit first with a terminator. Its body has exactly $C$ symbols, one frame per command of the postorder script. |
| [Serial.read_tree, produce, span](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSerial.lean) | A park stack turns preorder into reverse postorder. A leaf goes straight to the output, a unary command parks its frame and a join parks a three-symbol mark. When a subtree completes, parked entries move to the output until a join still waiting for its left child is found. The output is the reversed script tape and the header fills the slot count. A leaf costs 4 steps, a unary command $2\lvert c\rvert+4$ and a join 8. In all at most $(b+1)+6((b+1)+D(2b+u+6))$ steps and $2((b+1)+C)+6$ bits at every prefix. |
| [Clocks.produce](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphClocks.lean) | From the planner's preorder file on the script stack, the serial mode of the setup reaches the cleanup handoff in at most `Serial.time` steps. Storage is at most $3N+s+2C+2b+X+30$ bits, including the restored packet stacks, the columns and the client. No planner step is taken. |
| [Tape.recover, bound](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphTape.lean) | A script has $C\le D(2b+u+6)$ two-bit symbols, including one end per command. Reading immediately after serialization gives the emitted command list. |
| [Release.drain, budget](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRelease.lean) | Clear the old reader and columns, retaining the suffix in reverse order, in at most $2N+s$ steps. |
| [Count.script](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCount.lean) | Turn the reversed script in $C$ steps, placing one mark on the node clock for each end. |
| [Width.expand](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphWidth.lean), [Width.generate](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphHalve.lean) | From unary $b$, sweeps and successive halvings write $a=2J+H=118b+17+g(37b+5)$ ones in at most $W$ steps. |
| [Clocks.install](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphClocks.lean) | These passes together use at most $2N+s+C+W+2$ steps and $3N+s+2C+D+b+W+X+22$ bits. |
| [Clocks.launch, polynomial](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphLaunch.lean) | Given the numbered preorder file, the serial pass, cleanup, count and clock passes use at most $2N+s+C+W+\mathrm{Serial.time}+2$ steps and the larger of the two storage bounds. With the generated tree, both are at most $R$ and $R+X$, where $R=\mathrm{envelope}(N)+s$ uses a fixed cubic in $N$. |

### A job with two physical operand tables

With $a=2J+H$, [Gate.issue and peak](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialFields.lean)
deliver three stacks and a close flag, restoring the trial word
and unary widths in $2a+2$ steps with at most $3a+3$ bits.
[Gate.call and tables](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialDispatch.lean)
include the final drain, charging one pop per remaining field bit.
With positive $H$ and six row and mask flags supplied,
[Edge.call](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialEdge.lean)
takes exactly $3a+5$ steps including return, with $3a+13$ bits
including the word. It classifies the action as vacant, pass,
unselected scan or selected scan. The classification is separate
from fetching and decoding the row and running the scan.

[Lookup.fetch, operands and grid_access](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialLookup.lean)
use the left and right fields as decrementing counters. Table $i$
has $n_i$ reversed rows with terminators, $C_i$ two-bit symbols and
$C_i\le n_i(p+1)$ for payloads of at most $p$ bits each. Put
$F_i=(2J+3)n_i+2C_i+2$, $V=C_1+C_2$. A single read and rewind
takes at most $F_i$ steps and $J+3C_i+4$ bits. A zero-length row
is a hit distinct from a miss.

[Reuse.node](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialReuse.lean)
handles one complete job on two prepared operand tapes with
$n_i\le2^J$. The worker sees optional rows, proposal and close bit.
It must implement the decoded event, preserve good states, start and
finish within $P_0$ persistent bits and take at most $T_0$ steps.
Its internal allowance including rows and proposal is $V+H+P_0$.
Cleanup accepts at most $V$ leftover row bits and $H$ proposal bits.
The resulting job bound through close and rearming is

$$
5\cdot 2^a-2+2^a(3a+6+F_1+F_2+T_0+V)
\quad\text{steps},\qquad
3a+16+3V+P_0\quad\text{bits}.
$$

### Classification with physical endpoint reads

[Row.step](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialRow.lean) and [Row.bounded](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialFacts.lean)
read an $n$-bit left row. The layout supplies unary lengths $A$ before
the earlier endpoint and $B$ between endpoints. Each slot holds its
activity, coverage and $R$ rank bits. The reader restores the entire
row and all three lengths in $3A+3B+5R+16$ steps, using
$n+A+B+R+7$ bits. To implement the mathematical comparison, the codes
must agree if and only if the ranks agree.

[Action.contract and service](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialAction.lean) combine
this reader with the address gate and reusable operand tapes. All left
rows must have the specified layout. With the mask bits, $H>0$ and
a right singleton for the unary command, classification uses
$P_0=A+B+R+13$ and $T_0=3A+3B+5R+16+H+1$ in the local worker contract.
Either miss forces vacancy. The action and close bit survive cleanup.
The service reports what to do. An implementation that actually runs
the requested scan, inserts and closes needs a larger worker proof.

[Branches.request, raw_eq, bound, combine_eq](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialBranches.lean)
relate the padded edge proposals to the ordered list of successful
alternatives. For $H>0$ each left row contributes at most two entries,
skip before select. Duplicates survive until collection. The pass
payload and scan results are parameters.

### Closing a node and switching operands

[Cursor.advance](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialCursor.lean) consumes the current command
and restores the next after inspecting its arity. For frame contents
of lengths $q,q'$ excluding the ends, this takes at most
$q+1+2q'+2$ steps, with $q'=0$ at the end.
[Switch.handoff](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialSwitch.lean) clears the two reset operands,
parks the completed accumulator and moves the next right operand
before the left. Missing operands use a singleton empty row, distinct
from an empty table. Write $L_1,L_2,A$ for the old operand and
accumulator lengths in framed symbols, $B$ for the waiting stack
including table ends and $L'_1,L'_2$ for the new operand lengths.
The switch adds at most $L_1+L_2+A+4+L'_1+L'_2+3$ steps. Its peak is
bounded by $12+2(L_1+L_2)+3(A+B)$ bits, in addition to four cursor
bits and two bits per remaining script symbol at entry.

[Close.scheduled, transfer](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialClose.lean) show that the stack
has enough tables along the emitted script and combine both passes
at a live command. This local contract begins after accumulation
and leaves the next operands ready or the root parked.

[Commit.event](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCommit.lean) uses this transfer at index zero, including
on a miss. At a positive index the accumulator stays live and the
script does not advance. The proof requires a safe, live script
with exact decoding. A worker must supply the restored trial word,
its zero test, reset operands and the updated accumulator.

### What the conditional theorem requires

For $N$ packet bits, let setup reach the supplied initial client and
both clocks in $U$ steps and $M$ bits. Allow $T+1$ steps per offer
including its return. Suppose word and client use at most $a+P$
bits even in the middle of a call and the client uses at most $P$
at boundaries. Then the time and peak bounds are

$$
4N+U+2+D(5\cdot2^a-2)+D2^aT,\qquad
2+\max\{5N+s+7,M,D+a+2+P\}.
$$

The service must remain bounded on all words of the prescribed width
from good states. An error state can handle out-of-order requests.
For semantic correctness the initial state must decode to the intended
environment and empty accumulator. Each scheduled step must implement
the abstract update. A step of a user-supplied function need not be
a bit operation. To obtain a formal bit bound the implementations
must use elementary transitions with a faithful size measure.

For [Graph.machine](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphMachine.lean), write $U'$ and
$M'$ for the remaining preparation starting at the populated columns.
It must deliver both clocks and a client decoding to the numbered
command list, empty stack and empty accumulator. The corresponding bounds are

$$
7N+U'+4+D(5\cdot2^a-2)+D2^aT,\qquad
2+\max\{5N+s+8+Z,M',D+a+2+P\}.
$$

The decoded state ends with no commands, one root table and an empty
accumulator. The theorem is parametric in the proposal function and
the operation competing two payloads. It proves no graph histogram
for these arbitrary functions.

[Index.execute](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRun.lean)
charges the dictionary, serial, cleanup, count and clock passes.
Here $U,M$ cover only the planner from the populated dictionary to
the preorder file of the numbered tree on the script stack, with
the dictionary and the planner's own data cleared, the packet stacks
and columns restored, no slot marks and the initial client. Both
trial clocks are still empty at that handoff. This is a hypothesis
of `Index.execute`. [Resume.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphResume.lean) cancels the dictionary prefix
by determinism. [Handoff.planning](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphHandoff.lean) runs grouping from that
state and hands the masks to a writer. [Pipeline.produces](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPipeline.lean)
supplies the writer given a traversal satisfying `Pipeline.Routes`.
Its input consists of the restored packet and the trimmed address
file. Its output consists of that packet, five field stacks and
both unary widths. No traversal scratch may remain. [Page 57](../../preprints/general-urm-treewidth/paper.pdf#page=57)
gives the resulting setup bounds.
With $R,X$ as above, the conditional time and peak bounds become

$$
6N^2+8N+U+R+4+D(5\cdot2^a-2)+D2^aT,\qquad
2+\max\{6N+s+27+Z,M,R+X,D+a+2+P\}.
$$

[Handoff.execute](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphService.lean) specializes this result to a handler
that sees only the script, slot count and optional local storage.
The following passes instantiate the service and the writer. The
original bounds count two list traversals, gate initialization and the final
update of each offer as single transitions each. They count storage
at the boundaries of these calls. The later [controller](#the-controller-and-the-matching-tests)
accounts for gate setup and insertion. The [pending jobs and signed rules](#pending-jobs-and-signed-optimization)
below refine the traversal and supply a separate comparison pass.

### From the packet to a fixed-width answer

[Pages 58–60](../../preprints/general-urm-treewidth/paper.pdf#page=58)
explain why a child can inherit the parent directory even when
some exterior names occur nowhere in the child. Only membership on
its own support matters. Filtering before removing duplicates keeps
the order needed for least-vacant assignment. The positions of the
records determine which payloads to fetch.

| Pass | Result |
|---|---|
| [Slice.pass and leaves](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSlice.lean) | Split a preorder after its first complete child by counting pending roots. Extract addresses with repetitions. |
| [Directory.assigned and selected](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphDirectory.lean) | A list of names and the reversed unary slots suffice for inherited requests, edits and the endpoint fields. |
| [Fringe](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFringe.lean) and [Fringe.correct](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFringeWalk.lean) | Inspect both subfiles. Measure the width and traverse with the parent directory, producing the exact tags and slots with arbitrary earlier fields. |
| [LabelFile.pass and lookup_eq](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphLabelFile.lean) | Fetch endpoint pairs by address, rewinding both columns. An explicit count handles zero-bit names. |
| [Pick.record](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPick.lean) and [Gathered.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphGathered.lean) | Fetch the two masks and signed words by leaf position. Restore the reader and address file and copy the unary score width. |
| [RouteFields.routes](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRouteFields.lean) and [Routed.produces](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRouted.lean) | The two descriptor sweeps, payload pass and address disposal supply all five stacks and both widths to the writer. No traversal input is required. |

For $V$ payload bits the local rules must return $V$ bits on each
successful proposal and preserve that length in competition. Put
$F=2^J(J+V+1)$, including the end of each row. A table delimiter
is an additional symbol. The [remaining time and storage bounds](../../research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md#the-service-and-reply)
use this allowance for each frame independently.

| Pass | Result |
|---|---|
| [Ledger.Valid](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphLedger.lean) and [Teller.deliver](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphTeller.lean) | Each frame and the accumulator have distinct keys internally. The script bounds stack depth. The return preserves the ledger and the exact desk, including after a zero-index miss. |
| [Dispatch.service](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphDispatch.lean) | Mount the dummy operands, then wrap any worker reaching the post-update state. No access to the parked suffix is needed. |
| [Attend.fetch and correct](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAttend.lean) and [Attend.computes](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAttended.lean) | Run both readers on the actual operands, restore the word, and use the optional rows in the keyed update. The gate setup and update are list operations. |
| [Offers.root](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOffers.lean) and [Session.execute](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSession.lean) | The last offer in each block closes exactly once. Recover the complete saved root frame and reversed suffix at halt. |
| [Readout.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphReadout.lean) and [Readout.formatted](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCompetition.lean) | Scan the reversed frame for the first table hit. A present zero payload and absence have different flags. The payload is the right fold over proposals for this key. |
| [Respond.execute](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRespond.lean) and [Integrated.run](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphIntegrated.lean) | The whole program with a supplied key and unary padding length halts with the answer and suffix. |
| [Meters.observe](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphMeters.lean), [Counters.generate](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCounters.lean) and [Ruler.generate](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRuler.lean) | Count score ticks and spent nodes, split the trial width and generate the zero key and the unary payload length. |
| [ZeroProbe.execute](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphZeroProbe.lean) and [PacketReply.run](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPacketReply.lean) | The initial input is just the packet and suffix, for the given score width and slot-dependent local rules. The reply has $V+1$ bits. |

[Pages 61–62](../../preprints/general-urm-treewidth/paper.pdf#page=61)
separate typed equality from the matching interpretation.
[Typed.Laws](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphTyped.lean) requires an injective key encoding, compatible
competition and ordered enumeration for a leaf, one operand and
two operands. [Typed.tables and packet](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRefine.lean) lift the laws to
every ordered table and queried answer. [PacketReply.typed](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPacketReply.lean)
specializes this to the zero encoding of the initial key.
[Ordinal.run](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOrdinal.lean) constructs these rules for fixed-width
formats with left inverses and at most $2^H$ branches per local list.
Padded indices are misses. The [slot script audit](../../research/reports/2026-11-29-general-urm-treewidth/urm-routed-audit.py)
uses the emitted commands without vertex names to evaluate Python
signed tables against enumeration.

### The controller and the matching tests

[Pages 62–64](../../preprints/general-urm-treewidth/paper.pdf#page=62)
give the [new time and space allowances](../../research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md#the-width-independent-controller).
The controller takes a proposal rule and a payload competition.
It has no width argument. Both local calls are still charged as
single transitions and their internal storage is excluded.

| Result | Scope |
|---|---|
| [Selector.pass and selected](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSelector.lean) | Restore two counted name tapes, produce ordered absence flags and use them to drive the edit writer. Zero-bit names work by count. |
| [Junction.junction](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphJunction.lean) | Three directory probes per distinct name, followed by a stable filter. The surviving order agrees with filtering occurrences and keeping the last of each name. This pass takes the four counted files as input. |
| [OfferTicket.call](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphTicket.lean) and [Issue.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphIssue.lean) | Generate the gate clocks from the unary slot count. Keep the proposal and zero bit while the gate discards the addresses. Erase all three temporary clocks. |
| [Opcode.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOpcode.lean) | Restore the first script frame and parse its tags, masks and unary slots. The remaining bits on an edge form its signed word. |
| [Splice.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSplice.lean) | Compare an incoming key against framed rows. Rewind skipped rows and compete once on the first hit, or append on a miss. |
| [Uniform.prepare](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphUniform.lean) and [Uniform.computes](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOperate.lean) | Connect the physical operand, command and insertion passes. The post state retains all the files and the gate's original zero flag. |
| [Response.typed](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphResponse.lean) | Return the zero-key answer with generated padding when the two callbacks implement the ordered typed recurrence at the measured widths. |
| [Degree.root](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphDegree.lean) | On the numbered tree, the mask and degree tests decide whether a supplied record choice is an ordinary matching respecting the masks. The signed sum equals its score. No optimum is asserted. |
| [Feasible.packet](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFeasible.lean) and [Decision.run](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphDecision.lean) | A concrete bounded algebra keeps exactly the required edges. Each table is empty or a singleton. The first theorem gives a padded answer. The second uses a single program on all packets, with empty payloads and a one-symbol observation at halt. |
| [Rival.certificate](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRival.lean) | At each drop compare two choices' slot counts. On a simple graph, unique restriction of a matching means every choice passing these comparisons agrees on every record. The competitor may violate either mask. This characterization still quantifies over all competitors. |
| [Reference.infeasible and optimum](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphReference.lean) | Enumerate both choices by subfiles of the input. The numbered tree yields exactly the feasible signed scores for the record criterion, ignoring multiplicity. Taking their maximum detects infeasibility and preserves negative optima. This reference uses $2^m$ subfiles for $m$ records. |

### Pending jobs and signed optimization

[Pages 64–69](../../preprints/general-urm-treewidth/paper.pdf#page=64)
give the traversal and a signed alternative to the exhaustive
reference. The latter uses $b$ slots and a catalogue of $L=2^{b+1}$
possible pairs of a rival load vector and an agreement bit.
Only $K=2^b$ disagreement bits are needed. The resulting
$2^{b+K}$ bound is still doubly exponential in the slot count.
The traversal also works on repeated records. The signed
interpretation assumes a loopless packet with distinct unordered
edge keys.

| Lean result | Guarantee |
|---|---|
| [Pending.pass and budget](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPending.lean) | Two explicit depth-first scans of the trimmed file take at most $4m+5$ job transitions for $m$ records. The first measures the slot count. The second delays each child's additions until its turn. |
| [Pending.produces](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPendingCost.lean) | The descriptor supplies the same tags, slots and unary count to the writer. The storage measure includes both copies of a fork directory and all waiting child files. |
| [Pending.Fuel.total](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPendingFuel.lean) | Charge the limits supplied to splitting, endpoint reads, slot allocation and edit passes. Credit for both children's edits travels with the waiting jobs. |
| [Growth.book and single](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPendingGrowth.lean) and [Growth.storage](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPendingSpace.lean) | Bound the sizes of the directories and fields retained after each job, then bound the maximum over all job boundaries in packet dimensions. See the [formulas](../../research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md#pending-jobs-and-signed-tables). |
| [Profiles.normal_iff](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphProfiles.lean) | Filtering the catalogue for membership keeps exactly the proposed entries with zero-one loads. Only the slots need subset enumeration to build this catalogue. |
| [Profiles.sound and complete](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphWitnesses.lean) | Each retained entry has an actual rival witness. Each rival passing all earlier comparisons with bounded current loads occurs for a live candidate. Its agreement bit covers every record in the subtree. |
| [Winners.subset and dominates](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphWinners.lean) | The right fold keeps actual proposals with distinct keys. Every input has a survivor at the same key with at least its signed score. |
| [Profiles.realized](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphStrategy.lean) and [Profiles.equivalent](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOptimal.lean) | Every retained score has a candidate. A candidate can be replaced by a better representative without changing later decisions. At the root the initial key excludes exactly those with a different equal-degree rival. The result equals the exhaustive optional maximum. |
| [Tariff.bounds](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphTariff.lean) and [Work.correct](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphWork.lean) | Count first-hit tests and competitions. Erasing the counts from one evaluation per child gives the same ordered tables. |
| [Profiles.costs and localSizes](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphExtent.lean) | Bound requests, offers, score additions and key tests on the computed tree. Bound rival lists before normalization by $L$, $2L$ and $L^2$ at drops, edges and joins. |
| [Bitmap.recover and signed](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphBitmap.lean) | Recover a valid key from its $b+L$ bits. With $u+1$ input bits use $s=\lfloor\log_2 m\rfloor+u+2$ signed score bits, taking the logarithm as zero for the empty file. |
| [Compact.recover](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCompact.lean) and [Compact.costs](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCompactBounds.lean) | Reconstruct the sole agreeing entry, preserving disagreeing rivals with that very load. Use $b+K$ bits throughout the packed solver. Bound directory lengths by $1+K$ and all actual tables by $2^{b+K}$. |
| [Bitmap.collected](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPacked.lean) and [Bitmap.tables](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphExactRows.lean) | All raw proposals fit, including losing scores. The packed algebra preserves the order and contents of every collected table. |
| [Bitmap.laws and answer](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSignedRows.lean) | Translate the accepting key to zero. Use any larger fields and at least one proposal bit. Read the sign from the low $s$ bits, independently of padding. |
| [Bitmap.packet](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSignedPlan.lean) | Recover the suffix and the signed optimum at every width, using either present operand tuples or the complete padded event schedule. The plan supplies the field lengths. |
| [SignedPacket.run](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSignedPacket.lean) | The controller family parameterized by the sign-bearing and padded lengths returns the correct reply when the key fits. This holds for one through nine slots and fails for ten. The cost model charges one transition per local call. |
| [Duel.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphDuel.lean) | With a supplied unary clock, compete on two canonical padded $R$-bit words in $2R+2$ transitions using at most $3+(s-1)+2R$ bits. The measured implementation below generates its own clock. |
| [BatchProbe.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphBatchProbe.lean) and [edits](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphBatchFlags.lean) | Form the edit flags by negative membership, then emit descriptors. Restore the counted dictionary and reversed slot file, including for zero-bit names. |
| [BatchProbe.scheduled](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphBatchCosts.lean) | For each offer before collection, look up the $K$ disagreement entries in a raw rival list. An extra validity bit prevents collisions with overloads. Bound the sum of steps and the space for each batch. |
| [Bitmap.full](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFullScore.lean) and [Measure.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphMeasure.lean) | Any sufficiently large physical payload can use its final bit for the sign. Measure the first input and compare two arbitrary full words in $4R+4$ steps with at most $4+3R$ bits. |
| [Splice.trace](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSplice.lean) and [FineInsert.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFineInsert.lean) | Each competition has two words of exactly the required length. Replace the first hit with the measured pass, adding at most $4R+5$ transitions to the insertion bound. |
| [FineWorker.computes](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFineWorker.lean) and [FinePacket.run](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFinePacket.lean) | When $j\le J$, integrate comparison with dispatch using only $R$ as a parameter. Preserve the answer and suffix, with time and peak bounds up to halt. Proposal generation is still a single transition. |
| [Ripple.signed](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRipple.lean) and [OfferBudget.total](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOfferBudget.lean) | Align one pair of summands with every offer. Bound normalization, addition and comparison on supplied stacks for the present operand tuples. See the [cost formulas](../../research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md#pending-jobs-and-signed-tables). |
| [Operands.candidate](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOperands.lean) and [HalfSum.pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRippleWorker.lean) | Match occupied and vacant positions of the padded grid. Split a concatenated pair without a supplied clock and add in $6R+5$ steps using at most $4+3R$ bits. |
| [RippleWorker.computes](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRippleWorker.lean) and [RipplePacket.run](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRipplePacket.lean) | When $j\le J$, execute the adder before measured insertion on each occupied trial. Carry the cost and peak through dispatch to the signed reply, suffix and halt. |
| [ForestFields.Field.dependent](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphForestFields.lean) and [ForestKey.read](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphForestKey.lean) | Read the dimensions first. Recover the full numbered row in $J$ bits, including ordered endpoints and inactive ranks. The empty row encodes as zero. |
| [ForestPins.exhaustive and accepts](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphForestPins.lean) | Visit every rank assignment exactly once. Include an optional inactive choice and retain the successful proposals in order. |
| [ForestTrial.capacity and run](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphForestTrial.lean) | At every slot count the forest limit $1+(7b+2)^{7b+1}$ fits the proposal field. Execute supplied bounded rules on numbered rows with the measured controller. Products add modulo $2^R$. |

The separate [Mathlib connection](../../research/reports/2026-11-29-general-urm-treewidth/URMForestPacket.lean)
identifies these row fields with [the finite table](../../research/reports/2026-11-29-general-urm-treewidth/URMRows.lean)
after evaluating the token cardinality. `Packet.selected` filters the
radix list without repetition to exactly the [simultaneous refinements](../../research/reports/2026-11-29-general-urm-treewidth/URMCells.lean).
`Packet.ordered` preserves their enumeration order. `Packet.emitted`
characterizes each output by rational ranks satisfying both sets of
visible comparisons and a supplied partial output function.

The concrete forest solver uses the comparison order from
[Program.compile](../../research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean) for its lists.

| Lean result | Guarantee |
|---|---|
| [PacketGraph.root and fields](../../research/reports/2026-11-29-general-urm-treewidth/URMForestGraph.lean) and [numbered](../../research/reports/2026-11-29-general-urm-treewidth/URMForestSchedule.lean) | From a simple file recover a valid nice decomposition, both masks and the signed weights. The separator script gives the exact numbered program, including the least vacant slot. |
| [Scores.Safe.fold](../../research/reports/2026-11-29-general-urm-treewidth/URMForestScores.lean) and [Ordered.rules](../../research/reports/2026-11-29-general-urm-treewidth/URMForestOrdered.lean) | Exchange the canonical root label with the empty key. Preserve the ordered keys and scores across coefficient rings on every reachable branch. No reachable list is truncated. |
| [Ordered.tables](../../research/reports/2026-11-29-general-urm-treewidth/URMForestTables.lean) and [execute](../../research/reports/2026-11-29-general-urm-treewidth/URMForestReadout.lean) | Bound every raw score and reproduce each collected table in order. At all slot counts the measured controller returns the numbered program's optional score. Its proposal remains a single call. |
| [Mass.model and fits](../../research/reports/2026-11-29-general-urm-treewidth/URMForestMass.lean) and [PacketGraph.capacity](../../research/reports/2026-11-29-general-urm-treewidth/URMForestRoom.lean) | Retain a ring coordinate through tied collection even when it vanishes. For $m$ records the packet field has room for the signed score and $(m+1)^2$ further bits. |
| [Ordered.Ripple.run](../../research/reports/2026-11-29-general-urm-treewidth/URMForestRipple.lean) and [allowance](../../research/reports/2026-11-29-general-urm-treewidth/URMForestBudget.lean) | Run the split and addition on the forest operands. Bound the increase by $D2^{2J+H}(10R+11)$ steps and $6R+11$ bits of peak space. |
| [Residue.format](../../research/reports/2026-11-29-general-urm-treewidth/URMForestResidue.lean) and [run](../../research/reports/2026-11-29-general-urm-treewidth/URMForestExecute.lean) | Place a signed score and a residue modulo $2^{(m+1)^2}$ in the packet field. The controller indexed by $m,u,R$ preserves the suffix through halt. |
| [Residue.packet_eq](../../research/reports/2026-11-29-general-urm-treewidth/URMForestDirect.lean) and [recover](../../research/reports/2026-11-29-general-urm-treewidth/URMForestDigits.lean) | Read all dimensions from packet bits. The list result has the same padded reply. Every digit recovers the corresponding polynomial coefficient. |
| [Residue.end_to_end and score](../../research/reports/2026-11-29-general-urm-treewidth/URMForestHistogram.lean) | For simple records, absence is infeasibility. A present score is attained and maximal. The packed reply counts the optimal uniquely restricted matchings by size under both masks. |
| [Radix.indices](../../research/reports/2026-11-29-general-urm-treewidth/URMRadixIndex.lean), [batch](../../research/reports/2026-11-29-general-urm-treewidth/URMRadixWork.lean) and [Residue.gates](../../research/reports/2026-11-29-general-urm-treewidth/URMForestWires.lean) | The numbered solver supports exclusion-first indices. Bound the local operations of adaptive calls and the value gates of the separator program. The gates omit key generation and routing. |

**Remaining formal work.** Route the pending files and counted name
tapes, form inherited requests and count temporary space within jobs.
Construct the framed queries and raw directories and route rival
normalization through dispatch. For the forest controller, charge
classification, canonicalization and packed arithmetic within the
controller. Complete the overall time and
[simultaneous storage bound](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderPeak.lean).
The earlier exact-width driver retains its factorial search cost.
The later fixed-program and serialization drafts are outside this check.
