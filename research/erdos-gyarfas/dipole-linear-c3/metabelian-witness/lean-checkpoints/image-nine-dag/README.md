# All size-nine atlas DAGs: exact branch coverage and terminating traversal

This packet checks the literal certificate **combinatorics** of the 150
size-nine profiles in PR #155, independently of integer/HNF identities
and of the interpretation of a signed affine prefix as a graph vertex.
It does not prove the final graph theorem.

## Data and trust boundary

charts.json is byte-for-byte the repaired #155 file at
research/erdos-gyarfas/dipole-linear-c3/metabelian-witness/long-marked-reduction/order-two-partial/image-nine/charts.json
(Git blob 32e6c3f6e8f172e1c552c43e513b0cf857685b47,
SHA256 1579caa0951b9c9138907d49e68795410d931c09e07b5d7eab1d01bb96eff590).
published-verify.py is the corresponding pinned verifier (Git blob
658824e6ba23710188566b16aaf0955705051747). Its small parameter table
generator supplies matrix and ordered-pair readouts. The remaining
Python renderer implements the same suffix convention to propose
literal taped prefix rows, deduplicated canonical keys in the published
order, integer ranks, and an incoming edge witness per nonroot node.
Every chart stores the original node order and each fork's original
origin, start, tape and ordered child indices. A duplicated child ID in
different slots is not collapsed. The checks do not trust Python as a
proof oracle; Lean rechecks the literal finite data. The JSON-to-Lean
rendering itself is external, deterministically repeated and compared
byte-for-byte; in particular this is not a formal Lean JSON parser.

Core.lean recomputes site prefixes from tape labels, forms each ordered
pair of distinct prefix positions on the same site, differences their
literal integer rows, chooses the lexicographically larger sign,
and recomputes the canonical key sequence by ordered insertion. A
fork passes only if this whole sequence is its original key sequence,
both key and child lists have equal length, and every key is nonzero.
Tape and prefix-row counts agree. This is verification of the exact
computed branch keyset for these prefix rows. The separate proposition
that those rows are the actual signed affine trace is **not** proved
here, nor are graph simplicity, return arithmetic, terminal obstruction,
or membership of the child basis in the parent-extended odd saturation.

Every edge is validated against a present index of strictly larger
rank, and every nonroot node supplies a genuine incoming raw edge
with strictly smaller rank. Root has no nominated parent. A terminal
has no outgoing slot. Hence certifiable path coverage in both directions
does not rely on traversal order or on a duplicate-seen shortcut.

## Kernel endpoints

Sound.lean proves:

* reach_iff: starting from raw root 0, exactly the declared indices
  are reachable; every raw outgoing reference is to an actual node.
* every_collision_key: any two in-bounds increasing prefix indices
  with matching sites give a checked canonical same-site key.
* branchSound and every_raw_slot: each local clash key has a raw slot
  with an in-bounds strictly later-ranked child, and every raw slot has
  a key in the recomputed same-site set. A slot is position-sensitive.
* computed_key_nonzero and canon_sign provide row facts for branch
  interpretation; bottomUp gives actual terminating bottom-up induction
  for any client local rule using all the raw children.

Each ChartNNN.lean checks the exact immutable array for one chart by
ordinary Lean decision reduction. Atlas.lean packages all 150 array/proof
pairs, along with numeric atlas counts. No native oracle or external
Its separate numeric IDs (0 for C3sq and 1 for C9) match the complete
expected class/orbit index sets without duplicates.
solver is used. Nothing here treats input data or a certificate as an
axiom, and no graph-theorem completion is claimed. See the replay log
for axiom footprints.

Controls.lean also checks that an omitted raw slot, altered nonzero
key at the same length, tied child rank, and orphan node are all rejected.

## Replay

LEAN_BIN=/path/to/lean JOBS=4 ./replay.sh
uses Lean 4.27.0 and Python 3 (standard library only). It first
regenerates the Lean files and compares them to the packaged sources,
then checks every chart as well as the generic and aggregate endpoints.
There are 150 charts, 11,579 raw nodes, 647 forks, and 15,106 raw
branch slots. The full clean replay takes several minutes.
