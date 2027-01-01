# Constructing an edge shape by small separators

[Reference implementation and audit](urm-separator-audit.py) · [Shape width](URMPostorderShape.lean) · [Nice tree](URMPostorderBranch.lean) · [Node count](URMPostorderShapeSize.lean)

**Checked search and grouping, written bit bound.**
[Build.grouping](URMPostorderGrouping.lean) proves the record-to-shape
theorem for an executable list algorithm. It computes the grouping
from the records and an endpoint projection alone. Its shape type
retains the complete records. The proof counts terminal assignments
and separately bounds frontier work for a fixed split. The Python
reference and the written sequential bound below use a dense matrix
and recurse separately on connected components. The checked version
uses unit arc lists and recurses on two classes of components.
No claim about identical trees or a common running time is required.

## Checked construction

The [ordinary tree](URMPostorderOrdinary.lean) is a singleton bag
or the attachment of a child to an existing root. Membership across
an attachment implies membership in both root bags. These witnesses
and [binary bag trees](URMPostorderBagRegion.lean) have the same bag
bounds in both directions. The minimum in `Build.treewidth` uses
only incident names and measures width with natural subtraction.
It exists even on an empty file. The program never evaluates it.

1. [Flow.minimum and failed](URMPostorderFlow.lean) decide a directed
   cut with budget $r$. Store each capacity unit as a separate arc.
   For each reached vertex $x$ the path from the source $s$ gives
   a residual list $E_x$ of unchanged length. For every side $P$,
   $c(E,P)+[x\in P]=c(E_x,P)+[s\in P]$, with $c$ counting outgoing
   occurrences. The path to a predecessor cannot have consumed an
   arc to a fresh vertex. Reverse one copy to extend the identity.
   On reaching the sink, every separating cut loses exactly one unit.
   An exhausted frontier gives a cut of residual capacity zero.
   This proves optimality on success and excludes feasible cuts on
   failure, including when $r=0$.
2. [VertexCut.success_iff and minimum](URMPostorderVertexCut.lean)
   split the induced graph and use $r+1$ copies per protected arc.
   The cut gives both the deletion and a color constant across surviving
   edges. A competing deletion with a coloring lifts to a cut of the
   same size. For $n$ vertices and sides no longer than $n$, put
   $M=n+(r+1)(3n+n^2)$. [VertexCut.measured_spec](URMPostorderFlowWork.lean)
   agrees with the ordinary decision and charges at most $r+1$
   searches and $(r+1)M^2$ frontier tests. One test examines one arc
   and can involve list membership. These are operation counts.
3. [TerminalSearch.run](URMPostorderTerminalSearch.lean) visits at most
   $3^{|W|}$ marks by a [depth-first walk](URMPostorderTerminalSplit.lean).
   It counts rejected size tests too. [TerminalSearch.decision](URMPostorderComponents.lean)
   proves success iff a deletion of size at most $k$ leaves at most
   $2k$ distinct terminals in any component, for $|W|=3k+1$.
   [Grouping the classes](URMPostorderColor.lean) uses the earlier
   [whole-list split](URMPostorderSeparator.lean). Connectivity is
   the equivalence closure of surviving edges in either orientation.
4. [Tree.Witness.separator](URMPostorderBagCut.lean) proves success
   when there is a witness with at most $k$ names per bag. Follow any
   child containing more than $2k$ distinct terminals in its subtree.
   At the stopping node at most $k$ are outside. Delete its root bag
   intersected with the current vertices. Child memberships are
   constant across surviving edges. Every class lies in one light
   child or outside the subtree. This proof needs no assignment of
   repeated terminal occurrences.
5. [Build.grow_spec](URMPostorderBagBuild.lean) uses $W$ extending
   the boundary by at least one interior name. Given the deletion $Z$
   and surviving color classes $V_i$, use top bag $W\cup Z$ and
   [children](URMPostorderBagChildren.lean) on $Z\cup V_i$ with
   boundaries $Z\cup(W\cap V_i)$. Each boundary has size at most
   $3k$. Every edge belongs to a child. The two child interiors
   together are strictly smaller than the parent interior. Empty
   interiors are allowed and incur zero terminal trials. Failure
   excludes a bag witness of size $k$ for the whole current graph.
6. [Build.search](URMPostorderBagSearch.lean) starts at one. For
   $h$ distinct labels and $m$ records the total number of marks
   tested, including failed guesses, is at most
   $(t+1)h3^{3(t+1)+1}$ with $h\le2m$. [Build.bags](URMPostorderGrouping.lean)
   certifies the returned bags. [Shape.assign](URMPostorderBagShape.lean)
   groups records at the first covering bag in preorder. The width
   argument charges junctions to that bag, including vertices
   incident with the exterior. The resulting tree is trimmed and its
   record list is a permutation of the input, preserving all payloads.

### Using the grouped records

[Graph.specification](URMPostorderGraphInput.lean) reads packet bits
and preserves the suffix, masks, signed words and oriented endpoints.
The [five column stacks](URMPostorderGraphColumns.lean) hold the last
record on top, high bit first. [Probe.directed](URMPostorderGraphAdjacency.lean)
compares the two endpoint columns simultaneously with supplied $p$-bit
words. With $m$ unary count marks it takes $m(3p+4)+3$ steps and
$m+2(p+mp)+5$ bits, including the query and the endpoint columns.
Reversing both columns back restores the file. The adapter handles
out-of-range names. [Probe.substitute](URMPostorderGraphAdjacency.lean)
proves the same search result with this directed query.

[Index.front and search_eq](URMPostorderGraphIndex.lean) start
from raw input and build the actual incident list. The controller visits
records newest first, right endpoint before left, and prepends on a
dictionary miss. This realizes the last-occurrence order in
`Build.labels`. Both columns and the unary counts are restored.
A separate count distinguishes one zero-bit name from no names.
Including framing, the time bound is $6N^2+8N+3$ and the storage
bound is $6N+s+29+Z$ for suffix length $s$ and $Z$ user bits.
The semantic view of these tapes gives the same separator search
with the probe adapter.

[Slots.assign_ok](URMPostorderGraphSlots.lean) preserves assignments
on the exterior part of a junction. [Slots.build_ok](URMPostorderGraphNumber.lean)
uses this same assignment for both children. Each child introduces
only names absent throughout its subtree. They join on identical slots
and the parent forgets the internal names. The [result](URMPostorderGraphPlan.lean)
has empty root bag, one edge operation per record occurrence and at
most $(2m+1)(3(w+1)+2)$ instructions at the measured width $w$.

[Graph.schedule_eq](URMPostorderGraphReslot.lean) recomputes
all slot numbers from the live names on descent. The order of drops
is exactly the order in which the allocator filled the vacant slots.
[Simple.root](URMPostorderGraphSimple.lean) additionally checks the
local simple-graph conditions on loopless packets with distinct
unordered edge keys, including disjoint introduced keys at joins.

The [packet audit](urm-column-audit.py) reconstructs the ordered shape
from slot instructions annotated with names at additions and drops.
The driver checks that erasing the names gives the emitted commands.
The [group audit](urm-group-audit.py)
checks the serialized bag trees and tests signed histograms using
the Python tables. The Mathlib solver still needs a formal translation
of the new occurrence semantics. The [query pass](URMPostorderGraphQuery.lean)
produces a query word from two names in dictionary format, answers it
on the columns and restores both registers at bit cost, and the
[cursor](URMPostorderGraphCursor.lean) moves one name between
dictionary-format tapes in $2p+2$ steps, which loads a register from
the dictionary and stores it back. The [sweep](URMPostorderGraphSweep.lean)
enumerates two dictionary-format tapes pair by pair with a clock of
$p$ marks that is never consumed and name counts carried by the name
in flight: it asks the directed query for every ordered pair of $d$
and $d'$ names in exactly $d(d'(8p+m(3p+4)+12)+6p+8)+2$ steps, keeps
the start plus one bit per pair as the peak, and restores both
dictionaries. The [matrix pass](URMPostorderGraphMatrix.lean) reads
the search's traversal of those pairs. `VertexCut.links` keeps an arc
from $x$ to $y$ when either orientation is an edge, and
`Build.search_congr` proves that two oracles with the same symmetric
closure give the same trial count, guess and tree. The aligned
transpose of the directed table is the sweep of the packet with the
two names of every record exchanged, whose pair probe is the same two
endpoint columns paired the other way, so a second sweep on the
restored dictionaries costs the same. The pass pops both answer stacks
in lockstep and keeps the disjunction in exactly $dd'+1$ steps with the
start as the peak at $2dd'+1$ bits; `decode` of the output is the
symmetrized table in row-major order, the order in which `links`
visits the pairs, and `sym_mem` identifies each entry with the
membership question that `links` asks.

The [link writer](URMPostorderGraphLinks.lean) consumes one such
table for the surviving names. It restores both dictionaries and
pushes each retained arc in $4p+8$ extra steps. The [copy pass](URMPostorderGraphCopies.lean)
reverses arc order while preserving the order of the cells within an
arc. It writes $r+1$ copies of each link, prepends the protected
terminal arcs with the same multiplicity and finally prepends the
free bridges once each. This gives the exact encoding of
`VertexCut.network` given the two further arc stacks and unary clocks.

The [terminal controller](URMPostorderGraphTerminals.lean) uses one
reply bit per trial. For $q$ terminal positions it takes at most
$3c+q-2$ steps and $2q+2$ bits to issue the same number $c$ of trials
and retain the first successful assignment. On failure it uses exactly
$3c-2$ steps for $c=3^q$. When both lists have no repetitions and the vertex list
contains every terminal, [online counters](URMPostorderGraphLimits.lean) check
the three size limits during the same transitions. Given unary
allowances $k,2k,2k$, the combined storage is at most $5k+3q+2$ bits.
A passing assignment leaves the residual budget on the deletion
counter. [Initialization](URMPostorderGraphAllowances.lean) loads the
allowances and $3k+1$ positions, tests whether $d\le 3k+1$ and restores
both the guess and vertex count. It uses $3k+2\min(d,3k+1)+4$ steps
and $d+9k+4$ bits. For the terminal prefix used by the planner,
[Survivors.prefix_pass](URMPostorderGraphSurvivors.lean) aligns the
choices with $d$ names, restores both stacks and supplies the two
surviving dictionaries, deleted names, terminal lists and flags in
$d(3p+4)+q+5$ steps. [Bridges.launch_pass](URMPostorderGraphBridges.lean)
writes the two missing arc stacks in $j(3p+6)+5$ steps for $j$ names
across the three lists. A further $2p+4$ steps build the node and
arc widths and the two distinguished node words from the name width.

[Residual.pass](URMPostorderGraphCut.lean) runs directly on $M$
ordered unit arcs. Scan for the first crossing, parking rejected
words in reverse order. Rewind them above the unread suffix to remove
just the selected occurrence. Record each discovery arc. At the sink,
follow these arcs backwards to select the path. Replay it forwards,
erasing the first occurrence of each arc and prepending its reverse.
[The history invariant](URMPostorderGraphHistory.lean) proves equality
to the functional residual table, including arc order after a reversal.
The bound is $O((r+1)(M+1)^3(p+2))$ transitions. This analysis uses
lists and repeated scans. The dense matrix estimate below describes
a separate algorithm.

The [reply](URMPostorderGraphReply.lean) is the success bit of
the logical cut client. On success [Recover.pass](URMPostorderGraphRecover.lean)
tests input and output membership in one scan of the $l$ reached
nodes for each of $v$ survivors. The deletion and input-side columns
cost $v(l+1)(3p+6)+3$ steps, including restoration of both word tapes.

For $T$ the bound on the residual transitions, [Residual.peak](URMPostorderGraphSpace.lean)
bounds the data by $(2M+3)(p+2)+r+2T$ cells. Each cell holds at most
two bits. The proof charges a reserve at each return site for the saved
tapes. A loop keeps the same site. Finite control and Lean closure representation are separate.

[Client.schedule](URMPostorderGraphClient.lean) runs the residual steps
while enumeration is paused. For $c$ trials put $L=d+(k+1)(3d+d^2)$
and let $T_{L}$ be the residual time bound at $L$ arcs and budget $k$.
Control, launches and residual searches together cost at most
$3c+q-2+c(T_{L}+1)$ steps. [Client.split](URMPostorderGraphAnswer.lean)
starts the nonleaf case from the initialization output and restores
all positions on exhaustion. For the first success the initially
deleted names followed by the extra deletions give exactly the list
returned by the logical search. The side agrees on every survivor.

## From packet bits through one separator

The preceding controller isolates the search on a prepared network.
The [integrated schedule](URMPostorderGraphSchedule.lean)
lends the choice stack and remaining allowance to an [attempt](URMPostorderGraphAttempt.lean).
The [preparation pass](URMPostorderGraphPreparation.lean) aligns the
choices, makes the two survivor dictionaries and
[runs both directed sweeps](URMPostorderGraphWeave.lean).
Two [exchanges](URMPostorderGraphExchange.lean) of the endpoint
columns put the transposed answers in order and restore the graph.
The [capacity pass](URMPostorderGraphCapacity.lean) writes the unit
arcs, restores the borrowed allowance and supplies a private budget.
Success drains the unused private marks. [Scratch cleanup](URMPostorderGraphScratch.lean)
keeps the recovery inputs only on success. Each pop takes one step.

Let $P,P_*$ be the uniform time and space allowances in
`Preparation.time` and `Preparation.space` for $d$ names, $m$ rows,
width $p$ and guess $k$. With $E=(2L+3)(p+2)+k+2T_L$ one attempt takes
at most $A=P+T_L+P_*+3$ steps and $P_*+2E+3$ bits. Thus $c$ trials take
at most $3c+q-2+c(A+1)$ steps. The schedule's space allowance $J_*$
in `Schedule.space` is independent of $c$. Size rejection bypasses the
attempt. On failure the restored assignment, allowance, graph and
dictionary suffice for the next controller transition.

Put $q=3k+1$ and $I=3k+2\min(d,q)+4$. For $q<d$ the [whole call](URMPostorderGraphSeparate.lean)
includes initialization, recovery and [final cleanup](URMPostorderGraphReset.lean).
Its bounds are

$$
\begin{aligned}
F(c)&=I+3c+q+c(A+1)+d(L+2)(3p+6)+3+J_*+4,\\
F_*&=d+10k+J_*+p+2(dp+(L+1)(p+2)+d)+20.
\end{aligned}
$$

For $d\le q$ a leaf needs at most $I+8k+3$ steps with the same space.
The [first call](URMPostorderGraphFirst.lean) reads the packet with an
arbitrary suffix, [pairs the columns](URMPostorderGraphPairing.lean)
and writes the first guess mark. With $k=1$ the total is at most
$6N^2+8N+3+2mp+4+F(c)$ steps and $6N+s+29+2mp+F_*+6$ bits, where
$c=0$ for a leaf. The suffix of $s$ bits, stride, weight width, masks
and scores survive the call.

On success the two files give the initially deleted names and their
ordered complement. Both lengths are explicit even at width zero.
Decoding the additional deletions and the side column recovers exactly
the parent bag and the two ordered boundary and interior pairs of
`Build.grow`.

## From the separator to the bag stack

[Planner.pass](URMPostorderGraphPlanner.lean) starts with the framed
packet and suffix alone. It stops with the paired graph columns, parked
fields, counted incident dictionary, accepted guess and a stack of bags.
Here is how the machine reaches that state.

**Writing the children.** Let $Z$ be the initial deletions, $W$ the
first $q=3k+1$ names, $R$ the rest and $V$ the survivors before the
additional deletions. Off $W$ there is no initial deletion. Thus
$V=B\,R$ where $B$ is the ordered complement of $Z$ within $W$.
[Positioning](URMPostorderGraphSeparate.lean) proves
$|B|+|Z|=q$. The [turn pass](URMPostorderGraphSpool.lean) generates
$q$ from the unary guess and cancels $|Z|$ marks. It can now tag the
survivor prefix without a membership search.

Turn $V$ onto two stacks, one empty and one already holding the turned
$Z$. The [writer](URMPostorderGraphScatter.lean) visits the empty-start
copy first. Undeleted names go to the selected child, and boundary
names also go to the parent. The second copy sends extra deletions and
then $Z$ to all three destinations. Every file has total, boundary and
interior counts. [Children.pass](URMPostorderGraphChildren.lean)
identifies all three dictionaries, including each child boundary above
its interior, with the five lists in the recursive definition.

For $d$ input names and $v=|V|$, [Fan.pass](URMPostorderGraphFan.lean)
takes exactly $C(v)=3k+d+dp+9+(v+d)(2p+3)$ steps. The allowance
$C_*=p+4k+8+12(d+dp)$ bits reserves up to two copies per name, six
count marks per tag and six output bits per pair on each copy.
The [expansion](URMPostorderGraphExpand.lean) has time bound
$E_d(c)=F(c)+C(d)+2$ and space bound $E_{d,*}=F_*+C_*+2$.
At a leaf use $I+8k+3$ in place of $F(c)$. Failure skips the writer.

**One guess.** A [frame](URMPostorderGraphFrame.lean) has a sentinel,
a reversed file and one unary mark per name. It takes $d+dp$ moves
to push or pop the contents. Resuming a waiting child takes $d+dp+2$
moves including entry into restore mode and the sentinel handoff. The
[agenda](URMPostorderGraphAgenda.lean) releases obsolete files and
part counts, saves the right dictionary, emits the bag and starts the
left call. The waiting stack holds no graph copies. The
[composition proof](URMPostorderGraphTraversal.lean) preserves
unrelated frames and earlier output. A failed left call sets a latch.
The machine still processes its right sibling.

Use three-bit units from here on. There are seven frame symbols.
For the root length $d$ and fixed guess $k$, take the
[allowances](URMPostorderGraphDescent.lean)

$$
S=5+\max_{0\le x\le d}E_{x,*}, \qquad
T=2S+\max_{0\le x\le d}E_x(3^{3k+1}).
$$

Each split consumes an interior name, so a call on $i$ interior
names has a budget for $2i+1$ visits. The [traversal](URMPostorderGraphGrow.lean)
takes at most $D_k=(2d+1)T$ steps and
$D_{k,*}=k+p+m+2mp+3+(2d+1)S$ units at every prefix. On success the
bag stack contains the exact preorder, last visit on top. A leaf and
a fork have different sentinels. Per-node trial counts are omitted.

**All guesses.** [One attempt](URMPostorderGraphGuess.lean) copies
the root while unloading a frame. On failure it pops every output
symbol before raising the guess. Put $h=d+dp$,
$G_k=D_k+2h+D_{k,*}+4$ and $G_{k,*}=D_{k,*}+2h+3$.
[The retry loop](URMPostorderGraphRepeat.lean) accepts precisely
the guess $j$ of the list search. From a packet of $N$ bits with $s$
suffix bits the time and storage bounds are

$$
\begin{aligned}
&6N^2+8N+3+2mp+5+j\max_{0\le k\le j}G_k,\\
&6N+s+29+2mp+F_{*,1}+7+\max_{0\le k\le j}G_{k,*}.
\end{aligned}
$$

Here $F_{*,1}$ is the local space bound at guess one. The maxima and
the interior budgets belong to the proof. The same reserve convention
as in the local call applies. The resulting ordinary bag witness has
bag size at most $4j+1$, with $1\le j\le t+1$.

**Returning to the numbered plan.** The [list decoder](URMPostorderGraphUnpack.lean)
visits the right subtree first, combines both subtrees at a fork,
and unpairs the endpoints to recover the original records. Replacing
trial counts by zero leaves every coverage decision unchanged.
Grouping and numbering therefore give exactly the existing plan.

## From bags to record positions

[Allocate.pass](URMPostorderGraphAllocate.lean) continues directly
from the successful bag search. The result has the packet stacks
of `Release.start` and a tape of arities and occurrence masks.
Each mask has one position per original record. No endpoint test
is needed to interpret a position. Equal records remain distinct.

1. [Restore.pass](URMPostorderGraphRestore.lean) erases the accepted
   guess and the backup dictionary. Turn the paired column onto a
   spare stack and split each cell on return. These operations cost
   $R=j+d+dp+2mp+3$ steps. The remaining fields stay parked.
2. Pop one frame with $a$ names. [Mask.one](URMPostorderGraphMask.lean)
   moves the two endpoint words onto return stacks while pushing
   duplicated query bits. Both queries have their low bit on top.
   Each probe restores the bag dictionary. Popping both queries
   restores the clock. If $P(a)=a(3p+4)+3$, the two probes and
   transfers take $2p+2P(a)+5$ steps per row.
3. [Mask.pass](URMPostorderGraphCensus.lean) rewinds the columns and
   restores the count. The exact cost, including the row passes, is
   $C(a)=m(2p+2P(a)+5)+mp+m+3$. Reading the newest occurrence first
   puts the first answer on top. The unary row count still drives
   the tests at $p=0$.
4. [Coverage.pass](URMPostorderGraphCoverage.lean) writes the header
   and clears the dictionary. A frame of $z=1+a(1+p)$ symbols costs
   $2z+1+C(a)$ steps including the scan. The output is in preorder.
5. [Claim.pass](URMPostorderGraphClaim.lean) exchanges the row marks
   for live bits, all initially true. For live bit $x$ and coverage
   bit $y$, write $x\land y$ and rewind $x\land\neg y$ for the next
   bag. Exchange the bits for row marks at the end. This costs
   $(k+1)(2m+3)$ steps for $k$ bags. The final file has $k(m+1)$
   symbols, last bag first.

**Identification.** At entry to a subtree let $A$ be the live
occurrences. That subtree takes exactly the members of $A$ it
covers. Its own hits form a chain in file order. Its left child
sees the remainder, and its right child sees what the left did
not cover. This is the split in `Shape.assign`. The induction in
[Owners.identify](URMPostorderGraphOwners.lean) permits any incoming
live predicate. At the root all occurrences are covered. Thus
reading the output positions recovers the exact trimmed shape,
including orientation, masks and signed payloads. Applying the
list numbering gives `Graph.plan` with the same suffix.

**Bound.** [Volume.boundFile](URMPostorderGraphVolume.lean) uses
at most $2d+1$ bags of at most $4j+1$ names. Put

$$
L=(2d+1)(1+(4j+1)(1+p)),\qquad
A=R+L(C(L)+3)+(L+1)(2m+3)+3.
$$

The successful file has at most $L$ symbols. Each bag uses at
least one, and $C(L)$ bounds a scan. The last three steps in $A$
connect the phases in [Groups.pass](URMPostorderGraphGroups.lean).
If $T,B$ bound the time and space of the bag search, the full run
takes at most $T+A+1$ steps. The extra step enters restoration.
Reserve four query bits per clock tick. The new phase starts with
at most $4B+11$ units and grows by at most one per transition.
Including the outer control gives $4B+A+12$ three-bit units at
every prefix.

## From masks to the trial desk

[Trimmed.pass](URMPostorderGraphTrimmed.lean) starts from the packet
and suffix. It leaves the restored packet stacks and one preorder
file. A fork is a separate symbol. A leaf is $1^i0$ for the zero-based
index $i$ of an original row. Only the empty tree has an empty file.

The [machine](URMPostorderGraphTrim.lean) reads a block backwards,
saving its mask and recording whether it contains any hit. It sees
the right subtree before the left. Each has one bit on the pending
stack. On a binary header, pop these bits separately. A fork is
written only if both children have output. Keep the disjunction as
the flag for this pair. The new pending flag is the disjunction of
the local and paired flags. Their conjunction requests another fork
**after** writing the local chain. The fork then appears above the
whole chain and the children.

The [chain pass](URMPostorderGraphChain.lean) reverses the buffered
mask, counting up in unary. Pop one mark per bit. A hit at $i$
leaves $i$ marks. Write a terminator and spend the marks writing
ones. Restore them, then prepend a fork if the local chain already
had a later hit. [Subtree induction](URMPostorderGraphPrune.lean)
allows arbitrary waiting bits and output suffixes. [Trim.addresses](URMPostorderGraphAddresses.lean)
proves that the trimmed leaves permute the index interval.
Dereferencing them gives exactly the ordered list grouping.
No field equality test is needed to identify an occurrence.

For $k$ bags of which $f$ are binary, the exact step count is

$$
k(3m+4)+f+m(m+1)+1 \le Q=(2d+1)(3m+5)+m(m+1)+1.
$$

Indeed each hit adds $2i+2$ to three scans per bag. The addresses
occur once each. The last step removes the root flag. Reserve
$S=(2d+1)(m+1)+3+Q$ two-bit cells for trimming. With $H$ the size
in bits of the restored packet stacks and $T,B,A$ as above, the
whole run takes at most $T+A+Q+2$ steps. Its peak allowance is
$1+\max(4B+A+12,H+S)$ three-bit units.

The [address audit](urm-address-audit.py) reads physical mask files
from the ownership check and also tests all placements of up to
three rows on ordered full bag trees with at most four leaves.
It parses the emitted preorder and checks every symbol and step
count. Supplying `groups.jsonl` and then `addresses.jsonl` to the
[signed table audit](urm-group-audit.py) feeds the graph cases
through this parser before evaluating the signed tables.

### Local assignment and preorder

For a junction of $q$ distinct names in assignment order and $b$
slots, put $v=b-1$. Each new name requests zero. An inherited name
requests one followed by its terminated unary slot. Reserve all
inherited slots first, including those requested after new names.
The [first pass](URMPostorderGraphOccupy.lean) prepares the vacancy
bitmap and restores the requests. [Allot.pass](URMPostorderGraphAllot.lean)
advances a unary index monotonically through that bitmap. When $q\le b$,
the reversed result is exactly the concatenation of the slot words of
`Slots.assign` read backwards. The combined bound is $J=q(6v+10)+2v+7$
steps and $q(v+2)+v+5+J$ bits.

* [Dress.pass](URMPostorderGraphDress.lean) uses a reversed selector
  to prepend the chosen adds or drops to a preorder body with an
  arbitrary suffix in at most $J+q(v+5)+1$ steps including assignment.
* [Edits.assignSweep](URMPostorderGraphEdits.lean) takes a forward
  selector, emits the selected fields and restores all slot words
  for another sweep in at most $J+q(2v+3)+3$ steps including assignment.
* [Write.pass](URMPostorderGraphWrite.lean) consumes reversed node
  tags, unary indices, two mask columns and signed words. With score
  width $u+1$ and $D$ nodes, allow $Y=D(2u+2v+11)+b+u+1$ steps and
  $2Y+1$ three-bit units. The header consumes $b$ and the writer
  clears the score clock. Only `Serial.preorder` remains.

### Setup and event return

[Resume.pass](URMPostorderGraphResume.lean) cancels the dictionary
prefix by determinism. [Handoff.planning](URMPostorderGraphHandoff.lean)
lends those stacks to grouping and requires the serial input on
return. [Edits.routed](URMPostorderGraphEdits.lean) separates the
tag and slot stacks from the two mask columns and signed words.
[Pipeline.fields](URMPostorderGraphPipeline.lean) identifies this
list specification on the fetched rows with the input of the
writer for the exact numbered tree. [Pipeline.produces](URMPostorderGraphPipeline.lean)
reduces the remaining work to traversing the address file to generate
junctions, requests, selectors, widths and the writer fields, with
the packet restored. Given $U$ steps and $L'$ bits for that routing,
the mask-to-preorder bound is $Q+U+Y+4$ steps and
$H+2S+L'+3(2Y+1)+4$ bits.
The [serial pass](URMPostorderGraphSerial.lean) takes this preorder
to the reverse script and unary slot count. The
[clock passes](URMPostorderGraphClocks.lean) start there.

[Handoff.execute](URMPostorderGraphService.lean) specializes the
execution theorem to a handler with a script, unary slot count and
optional table storage. The parked suffix is inaccessible to the
worker. [Commit.event](URMPostorderGraphCommit.lean) takes the
restored word, zero flag and updated accumulator. The cursor and
switch advance only at zero, including on misses. The next passes supply
this service for fixed-width local rules.

### From addresses to all five fields

At a fork with exterior $O$ and child supports $A,B$, form
$J_*=(A\cap B)\cup((A\cup B)\cap O)$. On $A$, membership in $J_*$
is membership in $O\cup B$. The symmetric statement holds on $B$.
A child therefore needs only the parent directory. The root starts
with an empty directory. Keep the last occurrence after filtering
the ordered endpoint lists. This gives the same order for assigning
vacancies. [Fringe.correct](URMPostorderGraphFringeWalk.lean) first measures the width,
then carries this directory and its reverse slot words through both
subtrees. The two sweeps use list operations.

For a left file of length $l$, [Slice.pass](URMPostorderGraphSlice.lean) reaches its boundary
and restores it in $2l+2$ steps. Forks increase the pending count,
address terminators decrease it. For a file of $l$ symbols with $z$
addresses, write $A_0=\sum(i+1)$ over the addresses. [LabelFile.pass](URMPostorderGraphLabelFile.lean)
reads paired $p$-bit names from $m$ rows, even on repeated indices.
It takes $2mp+2l+A_0(3p+2)+z+4$ steps and
$p+z+4+2(l+mp+zp)$ active bits.

For the whole file let $\tau=m(m+1)/2$ and
$\ell=\max(0,m-1)+\tau$. The permutation of positions fixes both
the length $\ell$ and the sum $\tau$. For scores of $u+1$ bits,
[Gathered.pass](URMPostorderGraphGathered.lean) copies the other three columns in leaf order
and restores the packet, address file and width. Its exact time
and space allowance, with $H$ the restored packet size, are

$$
G=2m(u+3)+2\ell+\tau(3u+6)+m+2u+6,\qquad
L_g=H+2\ell+m(u+3)+u+4.
$$

If descriptors cost $U_d,L_d$, [RouteFields.routes](URMPostorderGraphRouteFields.lean)
supplies $U=U_d+G+\ell+4$ and $L'=L_d+3L_g+4$ above.
[Routed.produces](URMPostorderGraphRouted.lean) takes $U_d=2$ and counts the boundary
states for $L_d$. Charging the internal work of the sweeps, including
the recursion stack, directory tests, requests and selectors, remains open.

### The service and reply

Use $J,H$ now for key and proposal widths, $a=2J+H$ and $C$ for the
initial script size. Require successful offers and competition of
two $V$-bit values to produce $V$ bits. Each operand, saved table and
accumulator occupies at most $F=2^J(J+V+1)$ symbols before the table
delimiter. The remaining command count plus waiting depth is at most
$D$, the original node count. [Attend.worker](URMPostorderGraphAttend.lean) runs the two
readers on the operand tapes. Gate initialization and the computation
after they return are each one macro transition. The latter decodes
the command, selects the proposal, calls the rule on two hits and
updates the accumulator. [Dispatch.service](URMPostorderGraphDispatch.lean) handles the first
mount and every close. Set $B=(2J+3)F+2F+2$. An allowance per offer,
excluding the return already in the clock, and a desk allowance
excluding the shared word, are

$$
T=3a+5+2B+3C+5F+12,\qquad
P=b-1+20+2C+7F+3D(F+1)+2a+3+6F+8.
$$

[Session.execute](URMPostorderGraphSession.lean) identifies the saved root and suffix.
[Readout.pass](URMPostorderGraphReadout.lean) traverses the reversed frame, keeping the
last hit seen. Each provisional bit pays for its later replacement
or delivery. On the root allow $2V+J+2F+2\cdot2^J+3$ steps.
[Ruler.generate](URMPostorderGraphRuler.lean) writes the zero key and
$V=u+1+(D+1)(a+2+DH)$ unary marks. [PacketReply.run](URMPostorderGraphPacketReply.lean)
returns a presence bit and $V$ bits of payload or zero padding.
[Pages 60–62](../../../preprints/general-urm-treewidth/paper.pdf#page=60)
give the full allowances. [Ordinal.run](URMPostorderGraphOrdinal.lean) realizes the typed
recurrence by indexing bounded branch lists with decodable fixed-width
rows. The next refinement reduces the work still charged as calls.

### The width-independent controller

[Selector.pass](URMPostorderGraphSelector.lean) makes ordered absence flags for
$n$ candidates against $d$ names of $p$ bits each. It restores the
input files. Its exact time and a space bound are

$$
S(d)=n(3p+d(3p+4)+8)+3,\qquad L(d)=2n+3p+2np+d+2dp+8.
$$

[Selector.selected](URMPostorderGraphSelector.lean) includes the handoff and edit
pass on a supplied reversed slot file. [Junction.junction](URMPostorderGraphJunction.lean)
tests the distinct endpoint names against the parent and both child
files, of lengths $d,l,r$. A final filter keeps $k$ names in assignment
order. The time and space allowances are

$$
S(d)+S(l)+S(r)+n(2p+3)+kp+5,\qquad
L(d)+L(l)+L(r)+4n+p+2np+5.
$$

These local costs assume counted files. The [pending jobs](#pending-jobs-and-signed-tables)
implement both [list sweeps](URMPostorderGraphFringeWalk.lean) and leave
the internal tape routing open.

For the trial service let $Q'=76b+16+\lfloor\log_2(b+1)\rfloor(27b+10)$.
The new charges use $J,H,a,B,C,F,V$ from the preceding section.
The [physical gate](URMPostorderGraphIssue.lean) generates its clocks from $b$
slots, returns the operand files and [retains the low field and close flag](URMPostorderGraphTicket.lean).
The [command pass](URMPostorderGraphOpcode.lean) restores the script, reads unary
slots and masks and isolates the signed word. The [splice](URMPostorderGraphSplice.lean)
keeps only the skipped prefix on its backup after replacing a hit.
Use the following time and space allowances.

| Pass | Time | Bits |
|---|---|---|
| Gate and both readers | $T_i=Q'+2a+3J+H+6+2B$ | $P_i=13+b+2Q'+3a+6F+15$ |
| First command | $T_c=3C+2$ | $P_c=6+2C+T_c$ |
| Insertion | $T_s=6F+J+V+4$ | $P_s=2F+J+V+4+2T_s$ |

[Uniform.computes](URMPostorderGraphOperate.lean) gives the exact return desk.
Including the mount and close, replace the service allowances by

$$
T_* = T_i+T_c+T_s+4+3C+5F+12,\qquad
P_* = b-1+20+2C+7F+3D(F+1)+P_i+P_c+P_s+3.
$$

[Response.typed](URMPostorderGraphResponse.lean) uses these bounds through
the reply. The callbacks consume the proposal inputs and compete on
payloads. Their internal costs are excluded. [Decision.run](URMPostorderGraphDecision.lean)
uses $V=0$ and the root delimiter for ordinary feasibility. Its cost
stops at the saved root. The [proof map](../../../lean/docs/general-urm-treewidth.md#the-controller-and-the-matching-tests)
separates this result from unique restriction and optimization.

## Pending jobs and signed tables

### Two traversals with deferred edits

[Pending.pass](URMPostorderGraphPending.lean) takes the trimmed
preorder file and the release state. The first stack stores the
parent names and file. Over all leaves and junctions it measures
the maximum number of distinct names needed, with at least one
slot provided even for an empty file. On the second stack store
the directory of names and reversed unary slots with each file.
At a fork allocate once. Write the drops and pair marker and push
both jobs with the new directory and their own endpoint lists.
Each job writes its additions when popped. In particular the right
child's additions follow all of the left subtree's fields.

In this section put $B=1+\max(0,m-1)+m(m+1)/2$ for $m$ records.
Summing file lengths plus one per pending job costs at most $B$.
Splitting spends the fork symbol on the extra job. There are
$2\,\mathrm{pieces}(q)+3\le4m+5$ transitions, each a whole job
or phase change. This replaces the two unit calls in the earlier
writer through [Pending.produces](URMPostorderGraphPendingCost.lean).

For $p$-bit names let

$$
\begin{aligned}
 A &= 2mp+B(3p+5)+4, & U &= 4A+2,\\
 E(q,t)&=q(2t+3)+2, & O(q,t)&=q(6t+10)+2t+7,\\
 P &= 2B+2+2A+O(U,U)+3E(U,U).
\end{aligned}
$$

[Pending.Fuel.total](URMPostorderGraphPendingFuel.lean) bounds the sum
of the supplied limits for splitting, reading endpoints, allocating
slots and editing fields by $(4m+5)P$. The bill plus the increase
in credit for deferred edits is at most $P$ per step. A parent pays
for both children's edits and its own. The credit starts at zero
and never goes negative.

With $C$ the size of the starting release state including the suffix,
the [storage bound](URMPostorderGraphPendingSpace.lean) for the
descriptor at job boundaries is

$$
 C+2B+2+(4m+5)\bigl(2B+U+4U(p+1)+32+6P\bigr).
$$

[Growth bounds](URMPostorderGraphPendingGrowth.lean) account for
both copies of the directory, optional lists, unary words and
the accumulated output. Growth per step is bounded by the fixed
overhead plus six times the bill. Inside a job the cost of copying
files, routing the counted tapes, looking up inherited slots and
forming requests remains open, as does temporary storage.

[BatchProbe.pass](URMPostorderGraphBatchProbe.lean) uses $q$ framed
queries, a counted dictionary of $r$ names and width $p$. For each
query it runs the restoring probe, saves one answer or its complement,
and drains the query. A final reversal puts the bits in query order.
The exact time and a space bound are

$$
 T(q,r,p)=q(r(3p+4)+2p+7)+2,\qquad
 A(q,r,p)=9+2q(p+1)+r+2rp.
$$

[BatchProbe.edits](URMPostorderGraphBatchFlags.lean) complements the
answers for a junction against an outside list. The edit scanner
takes those flags directly. For a reversed slot file of $v$ bits
and $f$ bits of descriptors at entry, this takes $T(q,r,p)+2v+q+3$
steps and at most $2+A(q,r,p)+f+q(3t+5)+4$ bits for slots numbered
from zero through $t$. The file and dictionary are restored.

### A signed score using sets of rivals

For simple files the [signed algebra](URMPostorderGraphStrategy.lean)
tests both masks on the candidate only. For $b$ slots a candidate
has $b$ load bits and a subset of $L=2^{b+1}$ rival entries. Each
entry records $b$ loads and agreement on all records processed.
Comparisons on dropped slots have already succeeded. Each change
filters a fixed catalogue by membership. At the empty root the
absence of a disagreeing rival is exactly the acceptance test.
[Profiles.equivalent](URMPostorderGraphOptimal.lean) identifies
the maximum with the record reference, including absence.

For a candidate with load $x$ the only agreeing entry is $(x,1)$.
The candidate supplies that entry itself. The entry $(x,0)$ can
coexist with it. With $K=2^b$ possible loads, store only the $K$
disagreement bits in addition to $x$. [Compact.recover](URMPostorderGraphCompact.lean)
recovers the exact ordered directory. Put $F=1+K$, $j=b+K$ and
$S=2^j$. The raw lists at a drop, edge and join have lengths at
most $F$, $2F$ and $F^2$ respectively.

For $D\le(2m+1)(3b+2)$ nodes [Compact.costs](URMPostorderGraphCompactBounds.lean)
bounds the [list evaluator](URMPostorderGraphWork.lean) that
visits each child once. It makes $Q\le DS^2$ requests, counting
the empty tuple at a leaf, then $a\le2Q$ offers. There are at most
$2a$ score additions and $aS$ key comparisons. Competitions plus
the sum of the collected lengths equal $a$. At one node with $n$
offers and $k$ final rows, [first-hit insertion](URMPostorderGraphTariff.lean)
uses $k(k-1)/2$ comparisons on misses and between $n-k$ and
$(n-k)k$ on hits.

[Bitmap.packet](URMPostorderGraphSignedPlan.lean) uses $j$ key
bits and one proposal bit. The padded schedule has $D2^{2j+1}$
events. The controller field $J$ fits 521 bits at nine slots
but only allows 912 of 1034 at ten. [Bitmap.full](URMPostorderGraphFullScore.lean)
allows all $R$ bits of a payload to carry the signed score.
[Measure.pass](URMPostorderGraphMeasure.lean) measures the first
word in unary and drops a mark for the sign. Together with
[Duel.pass](URMPostorderGraphDuel.lean) this takes $4R+4$ steps
and at most $4+3R$ bits. [FineInsert.pass](URMPostorderGraphFineInsert.lean)
spends at most $4R+5$ extra steps per insertion, since only the
first collision can lead to a comparison. [FinePacket.run](URMPostorderGraphFinePacket.lean)
propagates the new time and space charges through the service to
the reply. Its proposal remains a single call.

[BatchProbe.scheduled](URMPostorderGraphBatchCosts.lean) aligns
the batches with all offered rows. A validity bit prevents overloaded
rivals from matching any query. Each query uses $b+2$ bits, including
the agreement bit. [Ripple.signed](URMPostorderGraphRipple.lean)
adds two signed words modulo $2^R$ in $2R+2$ steps. Use two zeros
at the leaf and add the child scores directly at a join. For supplied
stacks, [OfferBudget.total](URMPostorderGraphOfferBudget.lean)
bounds normalization, addition and comparison together by

$$
 2DS^2\bigl(T(K,F^2,b+2)+(2R+2)+(4R+4)\bigr).
$$

This accounts for present operands. It excludes building and
routing the raw tapes, vacant grid events and simultaneous storage.

For the padded controller with $j\le J$, [Operands.candidate](URMPostorderGraphOperands.lean)
matches both vacant and occupied positions. An occupied position
delivers the two $R$-bit words back to back. [HalfSum.pass](URMPostorderGraphRippleWorker.lean)
reverses the payload, making one unary mark per pair of bits, then
restores each half separately and adds. This takes $6R+5$ steps and
at most $4+3R$ bits without a supplied clock. Including the transfer
to insertion, [RipplePacket.run](URMPostorderGraphRipplePacket.lean)
increases the worker allowances over the measured version by $6R+6$
steps and $5+3R$ bits. A vacant position skips the adder. The key
and the operand pair, including rival normalization, still come
from one call.

### Ordered forest scores

For the separate [numbered forest code](URMPostorderGraphForestKey.lean),
write $d=\lfloor\log_2(b+1)\rfloor+3$. Two dimension fields of
$d$ bits precede the arrays. With $e\le3b$ edges, the flags,
endpoints and ranks take $2b+e+(b+3e)d\le15bd$ bits. Thus the row
fits $J=d(15b+2)$, even at zero slots. [Rank enumeration](URMPostorderGraphForestPins.lean)
on $a\le7b+1$ pins costs $(a+1)^a$ visits before filtering. Allowing
one inactive choice still gives at most $1+(7b+2)^{7b+1}\le2^H$
offers. [ForestTrial.run](URMPostorderGraphForestTrial.lean) returns
the zero-key result of any such supplied list recurrence with signed
comparison and modular score addition.

[Ordered.rules](URMForestOrdered.lean) exchanges the canonical root
label with the empty key. It uses the numbered program's ordered
lists, so no equality between radix order and comparison order is
needed. On reachable inputs no list is truncated. With $n$ records
of $u+1$ signed bits below a node, [Ordered.tables](URMForestTables.lean)
bounds every proposed score in magnitude by $n2^u$, including scores
lost at a collision. For a simple file of $m$ records, the packet
field has room for $\lfloor\log_2 m\rfloor+u+2$ score bits, taking
the logarithm as zero at $m=0$. [Ordered.execute](URMForestReadout.lean)
therefore returns the exact optional score on the [numbered schedule](URMForestSchedule.lean)
with the measured insertion bounds. Its local call still includes
forest scans, canonicalization and score addition.

[Ordered.Ripple.run](URMForestRipple.lean) moves the addition out
of the proposal. A join uses the child words because every local
join increment is zero. With $D$ nodes, $A=2J+H$ and $R$ payload bits,
the [increase](URMForestBudget.lean) over the unit arithmetic bound
is $D2^A(10R+11)$ steps and at most $6R+11$ extra bits at peak.
This includes all vacant positions. For the time increment one may
replace $b,D,R$ by $4(t+1)+1$, $(2m+1)(3b+2)$ and
$u+1+(D+1)(A+2+DH)$ respectively.

The [packed controller](URMForestExecute.lean) retains the tied
residues, with arithmetic inside calls. For the separator tree the
[graph theorem](URMForestHistogram.lean) gives exactly the optimum
and counts by size, including infeasible masks. The [list implementation](URMForestDirect.lean)
computes its dimensions from the packet. The scheduled theorem
uses a family indexed by $m,u,R$. Neither theorem prices the
generation of an ordered forest list inside the callback.

## Reference implementation and written bound

### Guarantee and interface

For a simple graph of ordinary treewidth $t$, the procedure constructs
a trimmed binary shape $q$ with each edge once and width $w\le 4(t+1)$.
On a graph file of $N$ bits, put $L=N+2$. A sequential implementation of
the construction through measurement of $w$ takes
$O(3^{3(t+1)+1} L^8)$ bit steps and $O(L^3)$ bits of space. The parameter
$t$ is used only in the analysis.

Call `construct(edges)` with the list of endpoint pairs in file order.
Labels can be sparse nonnegative integers. The result's `shape` is
`None` for no edges, a zero-based record index for a leaf, or a pair of
nonempty shapes for a fork. These indices preserve the original endpoint
orientation, masks and weight association. The other fields give the
measured `width`, the successful guess `k`, the sorted distinct `labels`,
and a rooted bag tree `bags, parents` on dense indices into `labels`.
Only the $h\le 2m$ distinct endpoints of the $m$ records enter the tree.
Isolates do not affect the width in the natural-number convention.
Restricting bags removes them and attaching singleton leaves to a
nonempty tree puts them back. No loop over all $2^p$ possible $p$-bit
labels is needed. For $h=0$ return a single empty bag and width zero.

### Search at one guess

Try $k=1,2,\ldots$ until a guess succeeds. A call uses the graph induced
by $U$ with boundary $X\subseteq U$, $|X|\le 3k$, and must put $X$ in
its top bag. Initially $U$ consists of all endpoints and $X$ is empty.
If $|U|\le 3k+1$, take the single bag $U$. Otherwise extend $X$ in label
order to $W$ of size $3k+1$. Find a set $S\subseteq U$ of size at most
$k$ such that every component of $G[U]-S$ contains at most $2k$ members
of $W$. Failure anywhere aborts this guess.

Use $B=W\cup S$ as the top bag. For each component $D$ of $G[U]-B$,
recurse on $D\cup X_D$ with boundary $X_D=B\cap N(D)$. Neighbors in
$W\setminus S$ are in the same component as $D$ in $G[U]-S$. Thus
$|X_D|\le 2k+|S|\le 3k$. Each call consumes at least one previously
interior vertex since $|W|>3k$ in a nonterminal call. Child interiors
are nonempty and disjoint subsets of the unconsumed interior. Hence at
most $h$ calls are made per guess on a nonempty graph, even with early
failure. Child boundaries repeat only vertices of $B$ and are included
in the child top bags. This proves connected occurrences by induction.
Edges within $B$ are covered there and every other edge has both ends
in a child problem. Every bag has at most $4k+1$ vertices.

### Existence and search for the separator

At $k=t+1$ restrict a tree decomposition to $U$. Assign each terminal
in $W$ to a bag containing it. There is a bag whose deletion leaves
each tree component with at most $\lfloor |W|/2\rfloor$ assignments.
Indeed, move toward a component with more than half the assignments
while one exists. The edge just crossed cannot be traversed in reverse,
so this stops on a finite tree. Take that bag for $S$. The connected
bag occurrences of each remaining graph vertex avoid this bag, and
adjacent vertices have intersecting occurrences. Every graph component
after deletion therefore lies within one tree component. Its number of
terminals is at most $\lfloor(3k+1)/2\rfloor\le 2k$.

To find a separator without this decomposition, enumerate partitions
$W=Z\sqcup A\sqcup C$ with $|Z|\le k$ and $|A|,|C|\le 2k$.
Both sides are nonempty, so symmetry permits fixing the first surviving
label on side $A$. To see that such a split suffices, put $Z=W\cap S$
for any feasible separator. The components after deletion have terminal
counts at most $2k$, totaling between $2k+1$ and $3k+1$. If a count
lies in $[k+1,2k]$, take that component as one side. Otherwise all
counts are at most $k$. Accumulate components until the total first
exceeds $k$, obtaining at most $2k$. In either case the remainder is
at most $(3k+1)-(k+1)=2k$.

For a split, remove $Z$ and try to separate $A$ from $C$ by deleting
at most $r=k-|Z|$ nonterminals. An edge directly across rejects this
split. Split each surviving vertex into an input and an output with an
arc of capacity one between them, increased to $r+1$ for terminals.
For each edge connect each endpoint's output to the other's input.
Connect the source to inputs in $A$ and outputs in $C$ to the sink.
All these connecting arcs have capacity $r+1$.

Augment one unit at a time along residual source-to-sink paths, using
reverse arcs to cancel flow. A feasible deletion removes at most $r$
unit arcs and disconnects the sink. The reachable side after deleting
those arcs gives a cut of capacity at most $r$, bounding the flow by
conservation. Thus $r+1$ augmentations rule out this split. If no path
remains after at most $r$ augmentations, the residual reachable set
has all original outgoing arcs saturated and no positive incoming flow.
Its outgoing capacity is the flow value, hence at most $r$. Only unit
nonterminal arcs can cross, and deleting their vertices separates the
sides. Adding these vertices to $Z$ gives a separator since a remaining
component meets only one side. This proves success by $k=t+1$ and
justifies stopping at the first success even if $k<t+1$.

### From bags to a solver input

Assign each edge to the first covering bag. At a bag combine its assigned
edge leaves and its child shapes by binary forks, skipping empty parts.
Each record occurs exactly once. At any fork made there, an endpoint
meeting two of the left, right and outside regions must occur in this
bag. Indeed a local edge already has both endpoints there. Otherwise
the paths between distinct incident subtrees, including the parent
direction, cross this bag. Thus each junction has size at most $4k+1$.
A leaf needs two slots. The measured width can be smaller than $4k$.
The implementation counts incident edges in each subtree. A vertex of
the subtree occurs outside exactly when the subtree count falls short
of its degree.

The hypotheses of `Shape.valid_at` and `Shape.linear_nodes` hold at
the measured width $w$, giving an empty-root nice tree on at most
$1+5m+\max(m-1,0)(w+3)$ nodes. These results apply to the mathematical
shape. Correspondence to the Python implementation is tested. No
minimality or first-minimum claim about the selected shape is needed.

### Bit accounting

Here is one deliberately loose sequential bound. Use $O(L)$-bit
fields, including enough room for input names and polynomial-sized
indices. Compress labels by comparing against a list, represent sets
on dense labels by bit vectors, and keep a dense residual matrix. The
bags, queued subproblems, adjacency and residual matrices, BFS queue and
parents, a tree of edge indices and pending subtree degree arrays fit
$O(L^2)$ fields altogether. There is one working matrix. Reuse it
between splits and discard the data of a failed guess. Enumerate the
three-way choices with a digit per terminal. No table of choices or
exponential loop count is stored.

In one call there are at most $3^{3k+1}$ choices. For each, at most
$k+1$ searches examine $O(L^2)$ matrix entries apiece. Preparing a split,
updating paths, finding components, and forming all child boundaries fit
$O(L^3)$ field accesses and elementary field operations per choice.
Dense label comparisons, group construction and measurement also fit
$O(L^3)$ such operations outside the search. There are $O(L)$ guesses
and $O(L)$ calls per guess. On a fixed number of tapes even an indexed
access by a full scan of the $O(L^2)$ fields with an $O(L)$-bit counter,
including rewind, costs $O(L^3)$ bit steps. Copying, addition,
comparison and index arithmetic fit the same allowance. This proves
the stated bound for constructing the shape. The estimate describes
this tape implementation and excludes the subsequent solver and the
independent test oracles.

### Audit

Run `python3 -B urm-separator-audit.py` from this directory. On all
32,768 labelled six-vertex graphs it checks ordinary bags with the
[independent normalizer](urm_nice.py), measures shape widths again with
outside sets, and compares against exact vertex elimination with clique
fill. It also compares the $k=1$ separator decision for four fixed
terminals against all deletions, including isolated terminals.
The $k=2$ test uses 512 seeded nine-vertex graphs with seven terminals.
Further tests use 32 graphs with 20 widely spaced labels and known bag
bounds, and three malformed inputs.
