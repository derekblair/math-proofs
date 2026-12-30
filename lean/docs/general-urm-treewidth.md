# Numbered URM solver and completed-table stack

[Paper](../../preprints/general-urm-treewidth/paper.pdf) · [Forest construction](../../research/reports/2026-11-29-general-urm-treewidth/README.md) · [Signed counting](../../research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md) · [Evidence by revision](../../VERIFY-197.md)

**PARTIAL.** This map concerns the numbered solver in draft PR #197.
The [canonical Kotzig development](urm-treewidth-kotzig.md) has
a separate proof map. The numbered modules are in the research
dossier outside the default Lake targets.

## What the program computes

| Step | Lean result | Scope |
|---|---|---|
| Enumeration | [Program.enumeration and enumerate_strict](../../research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean) | An injective padded list key orders the attached finite set. Even a surjective layout with repeated occurrences works. |
| Collection | [URMChoice.table_exact](../../research/reports/2026-11-29-general-urm-treewidth/URMRecurrence.lean) | Each continuation has the same evaluation on collected rows and on all histories. |
| Readout | [history_readout](../../research/reports/2026-11-29-general-urm-treewidth/URMReadout.lean) and [Program.solve_spec](../../research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean) | An accepting history attains the reported maximum. Its coefficient sums all accepting contributions at that weight, including cancellation to zero. Absence means no accepting history. |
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

The rank comparison applies to equal-sized frames even for empty
tables. Building the encoding, generating the script, local arithmetic,
expansion and collection workspaces are separate. The other producer
uses a fixed order. No global peak or full solver bit-time bound follows.
