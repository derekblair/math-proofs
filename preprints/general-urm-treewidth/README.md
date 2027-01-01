# Uniquely restricted matching in single-log-exponential treewidth time

[Paper](paper.pdf) · [TeX source](paper.tex) · [Proof map](../../lean/docs/general-urm-treewidth.md) · [Verification record](../../VERIFY-197.md)

**PARTIAL.** The paper gives a written algorithm for general graphs,
including signed binary objectives. The [forest report](../../research/reports/2026-11-29-general-urm-treewidth/README.md)
explains the certificate and state reductions. The [counting companion](../../research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
explains cancellation, histograms and indexing.

The 151-page PDF gives the terminal comparison on pages 14–17,
the optimum and labelled histogram proof on pages 26–28, and
the postorder resource estimates on pages 29–33. Pages 33–35
give the graph input format, path construction and additional costs.
Pages 35–37 give the treewidth proof, exhaustive search bound and
slot operations for trees with joins. [Pages 38–41](paper.pdf#page=38)
give a direct bit algorithm from graph records through the reply.

The [checked drivers](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderHistogram.lean)
accept either a source with a valid nice decomposition or a graph
file with one record per edge. Both require correct mask and signed
weight fields, sufficient score width and graph edges for all
requirements. An absent answer means infeasibility. Otherwise the
score is attained and maximal over uniquely restricted matchings
obeying both masks. Each integer coefficient counts those optima
of a given size. At least one is positive.

Two drivers start from graph records alone. The [path version](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderCarry.lean)
uses the file order. The [treewidth version](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTreewidth.lean)
finds a minimum-width tree by exhaustive search. The proof relates
the result to [ordinary bag decompositions](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderBags.lean)
including isolated vertices. The search visits factorially many
candidates in the edge count. Slot sweeps have instruction and
storage bounds through joins. The [simultaneous storage bound](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderRetained.lean)
for selected data is independent of the number of candidates.
Fully padded libraries are impractical to materialize even at one slot.

The direct algorithm uses [separators](../../research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md)
to obtain width at most $4(t+1)$ and inserts rows in reverse trial
order. The paper bounds both bit-time and total peak storage by
$2^{O((t+1)\log(t+2))}N^{O(1)}$ for $N$ graph bits. The full bit bound
remains a **written proof**.

[Pages 41–69](paper.pdf#page=41) separate the proved bit passes
from the remaining work. The [incident dictionary](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphIndex.lean)
is built in at most $6N^2+8N+3$ steps from the raw packet. The
[query pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphQuery.lean)
forms the directed query word from two names in dictionary format,
answers it on the endpoint columns and restores both registers in
exactly $2p+m(3p+4)+6$ steps, so the production of query words is
now charged. The [cursor](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCursor.lean)
moves the top name of a dictionary-format tape onto another in
$2p+2$ steps, which loads a register from the dictionary and stores
it back. The [sweep](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSweep.lean)
enumerates two dictionary-format tapes pair by pair with a clock that
is never consumed and name counts carried by the name in flight: for
$d$ and $d'$ names and $m$ records it asks every ordered pair in
exactly $d(d'(8p+m(3p+4)+12)+6p+8)+2$ steps, keeps the start plus one
bit per pair as the peak, and restores both dictionaries, so the
enumeration of the dictionaries is now charged. The [matrix
pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphMatrix.lean)
reads the enumerated pairs in the order the separator search reads
them: the search depends on the adjacency only through its symmetric
closure (`Build.search_congr`), the aligned transpose of the directed
table is a second sweep on the same dictionaries with the two endpoint
columns paired the other way, and the pass keeps the disjunction of
the two answer stacks in exactly $dd'+1$ steps with the start as the
peak at $2dd'+1$ bits, the output being the symmetrized table in
row-major order.

On [pages 44–45](paper.pdf#page=44) the [link writer](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphLinks.lean)
turns the set entries into the ordered arcs of the split network,
last arc on top. The [copy pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCopies.lean)
restores arc order and implements capacities by parallel copies.
It takes the two remaining arc stacks and the unary clocks as inputs.
The [terminal controller](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphTerminals.lean)
uses at most $3c+q-2$ transitions and $2q+2$ bits for $c$ trials
on $q$ terminal positions. The [size tests](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphLimits.lean)
run alongside it in a combined $5k+3q+2$ bits with supplied unary
allowances. Only assignments within the three limits require a cut
reply. For a terminal prefix, [pages 45–47](paper.pdf#page=45)
describe the [survivor pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSurvivors.lean),
the [terminal and free arcs](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphBridges.lean)
and the [residual search](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCut.lean).
First-occurrence deletion and forward replay of the discovery path
preserve the exact order of the list solver. The [reply theorem](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphReply.lean)
identifies the halted success bit. [Recovery](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRecover.lean)
returns both deletion and side bits in survivor order. The [storage bound](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSpace.lean)
accounts for saved tapes through a reserve at each return site. It excludes Lean closure representation. The [nonleaf call](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAnswer.lean)
uses the unary guess and vertex count to start enumeration and resumes
at the end of each residual trace. Its first success gives the ordered
deletion list and side.

On [pages 47–49](paper.pdf#page=47) the
[integrated schedule](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSchedule.lean)
charges the preparation, search and scratch release of every admissible
trial. The [complete separator call](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSeparate.lean)
also charges setup, recovery and final cleanup. From packet bits the
[first call](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFirst.lean)
builds the dictionary and starts with guess one. It preserves the suffix,
masks and scores.

[Pages 49–51](paper.pdf#page=49) give the full bag construction.
The [child writer](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphChildren.lean)
places each boundary above its interior and writes the counts used by
the next call. The [depth-first traversal](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphGrow.lean)
resumes waiting siblings even on failure. The [packet machine](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPlanner.lean)
discards failed outputs and returns an ordered bag tree at the first
successful guess $j\le t+1$. [Reading those frames](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphUnpack.lean)
and applying the list grouping and slot algorithms recovers exactly
the numbered plan. The bag frames omit per-node trial counts.

[Pages 51–52](paper.pdf#page=51) give the [grouping pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAllocate.lean).
It erases the saved dictionary and guess, restores the columns and
replaces the bags by masks in which each occurrence is claimed once.
The [interpretation](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOwners.lean)
recovers the trimmed tree and the same numbered plan without further
endpoint tests for grouping.

[Pages 52–53](paper.pdf#page=52) describe the [trimmer](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphTrimmed.lean)
that consumes the masks and writes a preorder of forks and unary row
addresses. The leaves permute the original file positions. On
[page 55](paper.pdf#page=55) the [slot pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOccupy.lean)
reserves all inherited slots before taking any vacancy. The
[writer](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphWrite.lean)
frames each numbered command from separate tag, slot, mask and
score stacks. The [serial pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSerial.lean)
then builds the reverse script and unary slot count for
[cleanup and both clocks](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphClocks.lean).

[Pages 57–60](paper.pdf#page=57) connect the [writer](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRouted.lean) to
the address file. One list pass measures the required width and a
second pass generates the tag and index stacks from the junctions.
[Three payload columns](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphGathered.lean) are fetched by position, preserving
the packet. [The worker](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAttend.lean) runs both operand readers, applies
the local rule and reaches the [return handler](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphTeller.lean). The command
advances exactly at zero, even on a miss.

[Pages 60–62](paper.pdf#page=60) give the [packet reply](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPacketReply.lean)
for fixed-width rules. The initial query and the unary padding clock
come from the machine. Absence differs from a present zero payload.
[The typed construction](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOrdinal.lean) generates the local rules by indexing
bounded lists.

[Pages 62–64](paper.pdf#page=62) give local [junction costs](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphJunction.lean)
and a [controller](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphResponse.lean) with no score or slot
width parameter. It generates the clocks, decodes the current command
and [inserts a proposal](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSplice.lean) directly into the
framed accumulator. The controller counts one transition per call
to the proposal and competition rules.

[Ordinary feasibility](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphDecision.lean) has a concrete
program on every packet. [The rival test](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRival.lean)
checks two supplied choices for equal degrees at every vertex.
For a matching on a simple graph this detects competitors on its
induced endpoints. A [reference solver](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphReference.lean)
enumerates all subfiles for each role and returns the exact signed
maximum under this record criterion, or absence. Its exponential
dependence on the number of records makes it useful for specification.

[Pages 64–69](paper.pdf#page=64) give a [pending stack](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPending.lean)
for each descriptor walk. The proofs bound accumulated [subroutine allowances](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPendingFuel.lean)
and [storage at job boundaries](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPendingSpace.lean).
For simple packets the [signed recurrence](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOptimal.lean)
keeps a set of rival load vectors and agreement bits for each
candidate. It agrees with the reference at every slot count.
The [compact key](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCompact.lean) uses $j=b+2^b$
bits for $b$ slots. Only disagreeing rivals need a bitmap. An
agreeing rival always has the candidate's load. The [packet theorem](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSignedPlan.lean)
covers present operands and a fully padded schedule. In the physical
controller the key fits through nine slots and fails at ten.

The [signed controller](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFinePacket.lean)
uses the whole $R$-bit payload as a signed word. On a hit it
[measures the word and compares](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphMeasure.lean)
in $4R+4$ steps. The [batch pass](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphBatchFlags.lean)
can feed the edit scanner directly. Given prepared tapes, a separate
[list bound](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOfferBudget.lean)
sums normalization, addition and comparison over actual offers.
The [ripple controller](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRipplePacket.lean)
splits and adds the actual summands in $6R+5$ steps on a successful
trial. A vacant trial skips the adder. Preparing the tapes and
routing the rival normalization still need bit bounds.

At every slot count the [numbered forest row](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphForestKey.lean)
and [rank proposals](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphForestPins.lean)
fit the physical fields. The [simulation](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphForestTrial.lean)
uses supplied lists and modular addition. [Filtering the rank codes](../../research/reports/2026-11-29-general-urm-treewidth/URMForestPacket.lean)
gives exactly the finite table's simultaneous refinements and preserves
radix order. The [concrete forest rules](../../research/reports/2026-11-29-general-urm-treewidth/URMForestOrdered.lean)
use the numbered solver's comparison order.
[Table equality](../../research/reports/2026-11-29-general-urm-treewidth/URMForestTables.lean)
bounds even losing scores before competition. The [signed version](../../research/reports/2026-11-29-general-urm-treewidth/URMForestRipple.lean)
runs both arithmetic passes. Its [extra allowance](../../research/reports/2026-11-29-general-urm-treewidth/URMForestBudget.lean)
over the controller with unit calls is $D2^{2J+H}(10R+11)$ steps
and at most $6R+11$ bits for $D$ nodes.

At the list level the computed tree has width $w\le4(t+1)$.
For loopless inputs with distinct unordered edge keys, Lean verifies
[edge coverage, fresh keys and separated joins](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSimple.lean).
[Recomputing the slot numbers](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphReslot.lean)
from the empty root restores the same tree. The
[edge alternatives](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialBranches.lean)
preserve skip and select order for supplied scan results. A separate
[physical close](../../research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialClose.lean)
switches tables given a completed accumulator. The
[finite graph](../../research/reports/2026-11-29-general-urm-treewidth/URMForestGraph.lean)
and [numbered program](../../research/reports/2026-11-29-general-urm-treewidth/URMForestSchedule.lean)
agree with the actual masks, weights, least vacant slots and joins.

[Pages 68–69](paper.pdf#page=68) give the packed forest solver.
For $m$ input records the [reply](../../research/reports/2026-11-29-general-urm-treewidth/URMForestResidue.lean)
uses one signed word and $(m+1)^2$ residue bits, padded to $R$
with a separate presence bit. The [list evaluator](../../research/reports/2026-11-29-general-urm-treewidth/URMForestDirect.lean)
reads the packet alone. The [controller](../../research/reports/2026-11-29-general-urm-treewidth/URMForestExecute.lean)
takes the edge count, input weight parameter and payload width as
parameters. On simple inputs they give the [same reply](../../research/reports/2026-11-29-general-urm-treewidth/URMForestHistogram.lean)
and preserve the suffix. Absence means infeasibility. Otherwise
digit $i$ in base $2^{m+1}$ counts the optimal uniquely restricted
matchings of size $i$ under both masks. The [value circuits](../../research/reports/2026-11-29-general-urm-treewidth/URMForestWires.lean)
read these counts on fixed output wires. Elementary job routing,
forest proposal generation, key processing and temporary storage
inside calls remain outside the checked bit bound.

An [independent audit](../../research/reports/2026-11-29-general-urm-treewidth/urm-column-audit.py)
replays the scripts with name annotations and checks their erasure
against the emitted commands. It also checks the incident list,
clock lengths and transition counts for the separate physical passes,
and derives the reverse script tape and the serial transition count
from the replayed instructions. For the first three incident names
it checks every bit of the tagged link stack and the exact step count.
The switch tests use synthetic tables. A [second audit](../../research/reports/2026-11-29-general-urm-treewidth/urm-group-audit.py)
runs Python signed tables on the Lean list shapes or on decoded
physical address files and compares the resulting histograms with
direct enumeration. An [ownership audit](../../research/reports/2026-11-29-general-urm-treewidth/urm-owner-audit.py)
checks the post-search traces against every first covering bag and
the trimmed shapes on the same 1,029 inputs. The
[address audit](../../research/reports/2026-11-29-general-urm-treewidth/urm-address-audit.py)
checks the raw trimmed files, step counts and local slot assignments.
A [slot audit](../../research/reports/2026-11-29-general-urm-treewidth/urm-routed-audit.py)
runs signed tables on the emitted slot scripts without vertex names
and checks their replies by direct enumeration.
A [cut audit](../../research/reports/2026-11-29-general-urm-treewidth/urm-residual-audit.py)
enumerates every source side on small directed multigraphs and checks
the step count and returned words against a separate execution model.

## Rebuild

With Tectonic and a populated cache, run the following from the
repository root. Use a private output directory for the log and PDF.

```sh
paper=preprints/general-urm-treewidth
out=$(mktemp -d)
cp "$paper/paper.tex" "$out/"
printf '<fontconfig/>\n' > "$out/fonts.conf"
(cd "$out" && SOURCE_DATE_EPOCH=1798632000 FONTCONFIG_FILE="$out/fonts.conf" \
  tectonic --only-cached --untrusted --keep-logs paper.tex)
pdfinfo "$out/paper.pdf"
pdftotext -layout "$out/paper.pdf" "$out/paper.txt"
```

The [verification record](../../VERIFY-197.md) distinguishes the
checked declarations from the remaining drafts. The long historical
receipts describe older revisions, including superseded failures.
