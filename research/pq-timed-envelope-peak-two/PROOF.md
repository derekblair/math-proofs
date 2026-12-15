# Exact peak-live-two optimum for timed envelope grids

## Statement and scope

Fix n≥1 and integer endpoints L_1<…<L_n<R_1<…<R_n. Job (i,j)
requires recovery at every tick of [L_i,R_j] and secrecy against pooled
full credential snapshots strictly outside that interval. The receiver
has independently installed credential secret keys, each resident on
one contiguous interval, with no plaintext cache, hidden key derivation,
or rollback. A trusted publisher emits one immutable authenticated
envelope per job. The selected wrapped credential can change over time.
This note counts independent wrappers in this model; it does not assert
a deployed cryptographic guarantee or account for failures to erase.

Use the minimum possible enrollment count m=2n−1, and cap live
credentials at two. Let

    D(N) = Σ_{h≥0} max(0, N − binom(h+2,2)),
    E(N) = Σ_{h≥0} max(0, N − binom(h+2,2) − h).

Then the exact minimum total wrap count is

    W_2(n) = n² + n(D(n) + E(n−1)).

All sums terminate at the first nonpositive summand. This applies to
arbitrary strict integer spacings, not just adjacent grid ticks. By
comparison, the exact peak-one count is n³, and the same-enrollment
unrestricted-peak optimum is 2n²−(2n−1). At n=32 these are 32,768,
9,184 and 1,985 wraps respectively. In particular
W_2(n) = (4√2/3)n^(5/2) + O(n²).

## 1. Reduction to safe interval covers

An interval credential is safe for a job when its entire lifetime
lies within that job's promised interval. Any unsafe credential
live at a requested time inside the job window appears in one of the
two snapshots at L_i−1 and R_j+1. If at a given tick the selected
wraps do not include a live safe credential, the pooled snapshots
contain every used live key, and can emulate legitimate recovery.
Conversely, wrapping the same ephemeral key independently for each
safe interval chosen in a time cover realizes pointwise availability
and excludes all selected keys from every out-of-window snapshot.
The prior signed-envelope reduction requires an honest designated
publisher, strong signatures, ordinary KEM security, the stated
credential/snapshot isolation, and classical I/O. No new primitive or
stronger assumption is used here. Hence we optimize safe interval
covers exactly.

At tick L_i, job (i,1) forces a key with start L_i and
end ≤R_1. At tick R_j, job (n,j) forces a key with end R_j and
start ≥L_n. The only possible coincidence is the central interval
C=[L_n,R_1]; minimal enrollment forces this coincidence and leaves
no other keys. There are n−1 left keys, one at each start L_i for
i<n and ending at most R_1, and n−1 right keys, one at each end
R_j for j>1 and starting at least L_n. Thus all the time before C
can only be covered by left keys, and after C only by right keys.
Call these the two sides. Clip each side at its boundary of C.
For left start i<n let d_i be the cheapest left cover from L_i
through L_n−1, and set d_n=0. Use symmetrical depths on the right,
reversing time and using r_1=0. As C plus independent side covers is
always feasible, the best ordinary cost for job (i,j) using C is
d_i+r_j+1. Any C-bypassing cover can save at most one wrap, and to
actually save one it must use minimum side costs on both sides.

## 2. Normalization: optimal side paths become a cutwidth tree

Consider the left side. Vertices 1,…,n−1 denote unique anchored
starts and n denotes the first core tick. Each clipped left key i
starts at L_i. A suffix-safe cover for i starts with key i and then
uses a sequence of keys with increasing starts and strictly increasing
ends, with successor start ≤ one tick after predecessor end. Indeed
sort any cover by start and remove intervals whose ending point
does not improve the already covered right endpoint. Minimality
removes all such intervals; the condition that coverage has no gap
imposes the stated successor inequality. Any increasing sequence
satisfying it and ending at least at the side boundary is a cover.
Add root n as the next vertex after any key reaching L_n−1.

For each i choose one successor attaining an optimal suffix path.
Optimality from successive keys is against the same side boundary:
a successor's own optimal continuation is always available to its
predecessor because it starts no earlier than that successor,
has greater end if nonterminal, and satisfies the same local
adjacency relation. If a distinguished terminal key x (ending
at L_n−1) is specified, among shortest alternatives prefer a
path whose last real key is x whenever one exists. Such preferences
can be realized simultaneously by backwards dynamic programming
on the increasing successor graph. If key i itself reaches the
boundary its path has one key, so it points to n; in particular
all possible terminal keys remain root children.

Replace each credential i by the interval [L_i,L_j−1] where j is
its chosen successor. This only shortens clipped intervals and
therefore cannot increase peak. Each old optimal path becomes an
adjacent tiling path of the same length. Shrinking cannot create a
shorter cover. Thus d_i is exactly its depth to root and the
number of starts with minimum paths to x is preserved as the
size of x's root subtree. In the reversed right side the same
argument uses cuts at the analogous tick spacings.

In this normalized rooted tree, sweep vertices from root to lower
starts (parents always before children); the number of live
intervals on the slice from vertex k's tick up to vertex k+1's
tick is precisely frontier size, the number of unprocessed vertices
whose parents have been processed. An interval child connects its
own tick to the tick immediately before its parent. Conversely any
such rooted tree with an order respecting parents and frontier
≤p is realized by assigning ordered vertices to the n anchor
ticks in reverse and using these interval lifetimes. This realization
uses only anchor cuts and works no matter their gaps.

## 3. Side optimum and one-free-root-edge optimum

For reference, a frontier cap p allows at most B_p(h)=binom(p+h,p)
vertices at depth ≤h (including root). Proof: truncate beyond h,
which cannot increase a frontier. If root has q children, order
child subtrees by completion time in the given traversal. At any
time before the kth completion, every later-completing subtree
ties up at least one frontier slot: its root is already exposed
by processing the common root, and a nonempty remaining rooted
frontier persists until completion. Thus the kth subtree's own
traversal has cap at most p−q+k even if the actual order interleaves
branches. Induct on h:
1+Σ_{k=1}^q B_{p−q+k}(h−1) ≤ 1+Σ_{r=1}^p B_r(h−1)=B_p(h).
The base h=0 is one vertex. Equality simultaneously at shallow
levels is attained by the tree whose p children are the analogous
trees of caps 1,…,p and depth ceiling h−1, scheduled in that order.
For any N, grow to the first level with capacity ≥N and delete
any excess vertices at that last level. Retain all shallower
levels. Summing the number of vertices above each depth threshold
shows this construction minimizes total depth exactly. For p=2
this optimum is D(N).

Now distinguish one root child x and treat its root edge as free,
so depths in its subtree drop by one. Use relative depths only of
N nonroot vertices. At p=2 there are at most two subtrees. If
there is only one, the number of adjusted depths ≤h is at most
B_2(h). If there are two, their caps in completion order are
at most 1 and 2. If the first is free the count is at most
B_1(h)+B_2(h−1)=B_2(h), with B_2(−1)=0; if the second is free
it is at most B_1(h−1)+B_2(h)=h+B_2(h). This last profile is
simultaneously achievable: visit the ordinary cap-one chain first,
and the free canonical cap-two tree second. Truncate in their
adjusted-depth metric, deleting only leaves at the last retained
level. At N=0 no child is selected; at N=1 the ordinary chain
may be empty. The optimum adjusted total is exactly E(N).
Equivalently, it minimizes Σ_i d_i−s over allowed side trees,
where s is the distinguished root subtree's size.

## 4. Core-bypass accounting and attainment

At peak two, C is resident at every core tick. At most one left
key enters the core because any entering left key is live at
L_n. At most one right key enters, because each is live at
R_1. If one entering key covers the entire core, no opposite
extension can enter without exceeding peak two. If no single
key spans the core, a bypass necessarily uses both entering
keys and their intervals must together cover the core. Multiple
keys from either side cannot contribute any additional core
coverage. If neither configuration covers the core, there are no
bypasses. A job with empty left side cannot use a left key,
since every left key starts earlier than that job. The mirror
applies on the right.

Consequently, whenever there is any actual one-wrap saving,
there is one particular side and one distinguished entering key
x on that side which every saving job uses. For a partial
two-sided bridge either side may be distinguished. The entering
key is necessarily last on its side's cover towards C: no
other key on that side beats its reach and it must be present at
the corresponding core boundary. A saving job indexed by a start
on the chosen side must therefore have a minimum side cover
ending in x. A starting tick with such a cover accounts for at
most n jobs, so the number of savings is at most n s. Normalize
that side preferring x and the other arbitrarily by Section 2.
Then for every registry,

    total wraps ≥ n² + n[(Σ selected-side d_i − s)
                                  + Σ other-side r_j]
                ≥ n² + n[E(n−1)+D(n)].

Without any saving, the same bound follows from two unadjusted
side optima since E(n−1)≤D(n); n=1 is immediate separately.
To attain it, take the optimal adjusted-depth tree on one side
and the optimal ordinary tree on the other. Extend only the
chosen terminal child x all the way across C, leaving every
opposite-side key outside the core. This adds only one live key
at each core tick (peak two), and changes no clipped side
interval. Its lifetime remains safe for every job whose side
cover uses it: its new end is R_1, which is no later than any
job's right endpoint. For every start in x's subtree, use the
optimal left path ending in x and any optimal opposite path (or
the empty path if j=1). These covers are adjacent across the
core and save exactly one for all n columns. Other starts may
always use C. This attains the lower bound for all tick spacings
with L_n<R_1.

For context, W_1=n³ follows from mandatory atomic cuts when only
one key can be live. The unrestricted wrap optimum follows from
at most 2n−1 singleton jobs, using precisely the 2n−1 exact
boundary credentials overlapping throughout the core. The
peak-two asymptotic follows from the triangular-count sum
D(n)=(2√2/3)n^(3/2)+O(n) and E(n−1) differing from D(n)
by O(n): each term changes by at most h+1 and h stops by O(√n).
No general exact two-sided formula for p>2 is claimed.

## 5. Byte comparison and prior

For one fixed 32-byte CEK, the prior illustrative signed ML-KEM-768
anchor-and-mask envelope used 1,088 bytes per component, plus
32 bytes per nonanchor component. At n=32 and 1,024 job envelopes,
peak two takes 10,253,312 raw wrapper bytes, still using just
4,800 bytes of simultaneously live encoded ML-KEM secret keys
under ideal residency. With peak one these figures are
36,667,392 wrapper bytes and 2,400 live bytes, whereas unrestricted
wrap optimum gives 2,190,432 wrapper bytes and 151,200 live bytes.
All comparisons have the same 63 enrolled keys. Omits signature
and IDs, which are held fixed, all payload, transport, and
installation overhead. Real cryptographic or hardware performance
is not inferred from this count.

[FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) provides
component sizes. [RFC 9629](https://www.rfc-editor.org/rfc/rfc9629.html)
and [RFC 9936](https://www.rfc-editor.org/rfc/rfc9936.html) already
specify multiple recipient wrappers for a single CEK. [Green–Miers
puncturing](https://isi.jhu.edu/~mgreen/forward_sec.pdf) has a
different state/arrival model. Ordered-tree shortcuts are a
related combinatorial tool, e.g. [Transitive-Closure Spanners](https://cs.uwaterloo.ca/~elena-g/papers/tcspanners-sicomp.pdf)
changes the allowed shortcut set instead of charging the live
frontier and weighted depth here. Exact publication priority is
unverified. The general proofs are written, not Lean-formalized;
the replay includes elementary Lean checks and exhaustive/constructive
Python validations.
