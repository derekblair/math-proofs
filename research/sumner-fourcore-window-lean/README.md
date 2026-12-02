# Four internal vertices: unbounded symbolic-window allocation bridge

Standalone Lean source draft importing only Mathlib. It derives actual,
pairwise-disjoint finite seat assignments for every unbounded vector of
bundle sizes, starting from each fixed certified capped-size row and the
host's exterior compatible-pool bounds. It does not restrict host order
or bundle counts to the finite symbolic window or to a bounded test range.

Mathematical interface to the audited four-core packet:

1. Use a fixed window width and split supplied by the certified capped
   row. For the host's median word, carry over its core injection,
   in-window placements, and the order of jobs by their credits.
2. Model each signed bundle by its actual leaf count, number of already
   seated in-window leaves, median credit, and genuine exterior
   compatible neighbor set. The fixed placement plan gives at most
   two in-window leaves per job and never overspends a bundle.
3. For exterior width W the precise premise of the Lean allocation
   theorem is W - credit ≤ 2 * |pool|. This is equivalent to the
   packet's floor((W+1-credit)/2) pool bound over integer widths,
   including the cases where the bound is nonpositive. The intermediate
   interval arithmetic is supplied separately as exterior_feedback_of_interval.
4. The stand-alone normalized inequalities are exactly those from the
   packet. Capping at three preserves positive jobs in the needed
   direction, retains all in-window multiplicities and credits, and
   can only decrease suffix demands and total size. Thus the certified
   inequalities remain sufficient after restoring arbitrary counts.
5. The inductive Allocation relation gives actual disjoint seat
   selections of the exact exterior demand from every requested pool.
   The final bridge applies it on both sides and proves disjointness
   using confinement to the separate exterior regions.

Not formalized in this file: median-order existence and endpoint feedback,
construction of the window model from a host, verification of the finite
symbolic table (or a Lean decoder producing Fits certificates), the
window-core / inside-seat injection, the Reid–Wormald caterpillar
statement, and the analytic mixed-star residual. These are not treated
as discharged assumptions. This is a real allocation lemma under
stated geometric premises, not a formal proof of the entire theorem.

## Exact verification

Run in an installed math-proofs Lake checkout with its pinned Mathlib:

    set -o pipefail
    sha256sum -c SHA256SUMS
    lake env lean /absolute/path/TournamentFourCoreWindow.lean | tee /tmp/fourcore-lean.log

Require exit 0 and five clean #print axioms results, with no sorryAx.
No Lean toolchain was available in the cloud executor; this is a
replay-ready draft, not a kernel pass. There were no remote writes or
toolchain installations.
