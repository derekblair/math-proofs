# A checked size-nine DAG-to-integer-witness adapter

This is the integration of same-site collision keys, exact raw child slots,
integer witness soundness, and finite bad-chart induction for the **actual
C3sq-0-10 chart** of repaired PR #155. It is not wall-to-wall Lean for all
150 semantic charts or for unrestricted Erdos–Gyárfás. The included companion signed
trace construction supplies and checks the actual realizations.

## Exact representative

The raw graph is the published Chart002, all 19 raw nodes: fork 0 is a
length-16 tape, fork 15 is a length-8 tape, with 18 raw slots total.
There are 2 checked return witnesses, 57 parent-extended child-basis
identities, and 17 literal nonzero displacement leaf witnesses. The
arithmetic input is the exact selected record stream from the published
replay, not generated synthetic tests. Data includes the byte-pinned
charts.json (Git blob 32e6c3f6e8f172e1c552c43e513b0cf857685b47). The compact
sample renderer regenerates the selected arithmetic arrays from these
inputs. Chart002 is independently reproduced from the raw shape data.

## What the kernel checks

* AlgebraAdapter.useSound checks each witness arithmetic, exact declared
  output dimension, and provenance of **every** input row in a given
  premise list. Odd torsion cancellation is imported from the pinned
  existing Mathlib soundness proof.
* Payload.checkPayload binds each chart raw index to its arithmetical data.
  For each slot, all premise rows come from the actual parent basis
  plus that exact canonical key. The validated target list must equal
  the existing child basis at the actual raw target node. Distinct slots
  are never identified merely because they share a target. Terminal
  witnesses are checked for numeric nonzero image, nonzero pure carry,
  or properness depending on the typed leaf.
* Compose.childOfCollision takes an ordered equal-site pair, its true
  canonical row, and current true basis. It follows the checked raw
  slot, and proves that the actual child's whole basis is annihilated.
  Compose.chartSound uses checked bottom-up rank induction with the
  common TapeBranching.Profile.simple endpoint. An actual repeated
  vertex uses that exact child, and a leaf contradicts its checked
  witness. No rank bound, child choice, or arithmetic equation is an axiom.
* SampleImage instantiates specific displacement arithmetic for the
  chart's swap restriction on ZMod 3 × ZMod 3, with N(a)=(0,1)
  and N(b)=(2,2) in the image coordinates. It proves all three abstract
  leaf soundness clauses and the two exact initial basis rows. Including
  properness assumptions here is harmless even though the selected
  literal chart uses the nonzero displacement obstruction alone.
  SampleTwoForks exposes the remaining interface as just two exact
  actual signed tape realizations, not a universal user-supplied chart.

Controls swap two child-slot payloads and insert an unknown input row
with coefficient zero to ensure numerical truth alone cannot bypass
the exact parent/branch premise checks. The two tampered packets reject.

## Fully composed representative

The companion signed trace construction is included as SlitChart002Trace:
it computes and verifies both original tapes, ties exact signed rows and
return targets to actual graph steps, and feeds SampleTwoForks. The endpoint
NineAdapter.chart002_actual_cycle in SampleAssembled needs an odd ambient
group and the actual normalized model (swap restriction, prescribed a/b
displacements, and proper local matchings); no tape, branch, leaf, or
integer witness assumptions remain. The graph is the actual two-row slit
with its retained bridge, not a synthetic adjacency supplied as an axiom.
SampleConcrete discharges the normalized model as well for one explicit
ambient ZMod 3 cubed. The generic payload checker supports all three terminal
kinds; this specific capsule checks one literal chart, not all semantic
profiles or the full Erdős–Gyárfás theorem.

## Replay

Use Lean 4.27.0 and Mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900,
then run ./replay.sh /path/to/prepared/mathlib4. Archive dependencies
are copied sources only and no repository access is needed. Python 3
standard library is sufficient for regeneration (the historical full
verifier is data provenance only). See REPLAY.log for exact footprints;
no native decision axiom or external solver is used by Lean.
