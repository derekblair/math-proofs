# Numbered URM solver and postorder resource bounds

[Paper](../../preprints/general-urm-treewidth/paper.pdf) · [Forest construction](../../research/reports/2026-11-29-general-urm-treewidth/README.md) · [Signed counting](../../research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md) · [Evidence by revision](../../VERIFY-197.md)

**PARTIAL.** This map concerns the numbered solver in draft PR #197.
The [canonical Kotzig development](urm-treewidth-kotzig.md) has
a separate proof map. The numbered modules are in the research
dossier outside the default Lake targets. The 30 December build
through `URMPostorderAdvice` covered 92 local modules, including
81 from the dossier and 11 from the canonical development.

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

The address book uses finite choice. Uniform construction of the
library, decomposition and command tape, and implementation of
the wiring on a bit machine are outside this bound. Full solver
bit-time and global peak storage starting at the graph remain
open, as does the comparison with graph counts in this build.
