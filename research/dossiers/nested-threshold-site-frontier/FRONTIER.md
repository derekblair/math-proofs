# Exact capsule/site frontier for four nested threshold domains

Keep the passive independent nested-threshold model: four local
threshold sharings, an outer threshold of three, independent local
sharing randomness, one full domain disclosure plus up to 63 physical
site disclosures, and recovery after one domain outage plus any six
site outages. A full domain operation affects only that domain,
not colocated credentials of other domains; a physical operation
affects the entire site. There is at most one local share position
per site per domain. The four local reconstruction thresholds k_i
are positive.

For a physical site cap U, the exact minimum capsule-position count is:

| U | Minimum M |
|---:|---:|
| 0–69 | Infeasible |
| 70–75 | 217 |
| 76–80 | 216 |
| 81–91 | 456 − 3U |
| 92–151 | ceil((456 − U)/2) |
| 152 and up | 152 |

This is a combinatorial result about this nested sharing design.
It does not prove a lower bound for joint encodings, cryptographic
security in a deployed system, a new encryption primitive, or an
advantage over a standardized KEM.

## Counting lower bounds

Let n_i count the sites storing a position of domain i. For each
i, take another domain out of service and tolerate six further
arbitrary site outages; recovery from the exactly three remaining
outer domains requires n_i≥k_i+6. If s_ij is the overlap of i and j,
the smallest number of physical site disclosures reconstructing both
is k_i+k_j−min(s_ij,k_i,k_j). It must be at least 64: otherwise
that pair and a separately disclosed domain give three outer
values. Conversely if no such pair fits, any permitted view reveals
at most two outer values. Adaptive queries preserve passive
information-theoretic privacy by conditioning on fixed transcripts,
using independent local threshold sharings. A domain with k_i≥64
is called high. For pairs of non-high domains the exact constraint
is s_ij≤k_i+k_j−64, including the nonnegative right side.

Let h be the number of high domains and M the total positions.
For h=0, write K=Σk_i. Summing the six pair caps gives total
pair overlap O≤3K−384≤3M−456, with K≥128 and M≥152.
At a site of multiplicity a, its pair contribution is a(a−1)/2.
For 1≤a≤4 this is at least a−1, 2a−3, and 3a−6.
Sum over the used sites to get O≥M−U, O≥2M−3U,
and O≥3M−6U. Therefore
2M+U≥456, M+3U≥456, and U≥76.

For h=1, use only the three low domains. Their thresholds sum K_L
and positions M_L≥K_L+18. Their total pair overlap is at most
2K_L−192. From the first two site inequalities above,
M_L−U≤2K_L−192 and 2M_L−3U≤2K_L−192. Thus M+U≥298
and U≥76; also K_L≥96, so M≥184. For h=2 the remaining low
pair union is at least 76 sites (availability and the pair cap), and
M≥2·64+64+24=216. For h=3, U≥70 and M≥217, and for
h=4, U≥70 and M≥280. These five bounds imply the table.
The integer occupancy and envelope arithmetic are kernel-checked
in Frontier.lean (not the whole graph-theoretic argument).

## Matching constructions

At U=70, put three high domains of threshold 64 on each of the 70
sites and the fourth of threshold 1 on seven of them. At U=76, put
two disjoint low domains of threshold 32 on 38 sites each and both
high domains of threshold 64 on any fixed 70 of the 76 sites. The
designs also fit all larger budgets in their respective ranges.

For 81≤U≤91 use exactly x=456−5U sites storing three positions and
six batches of U−76 pair-only sites, one batch per domain pair.
Split the x sites into four counts a_i as evenly as possible, with
a_i sites missing precisely domain i. Set k_i=222−2U−a_i.
The occupancy count gives n_i=k_i+6 and
s_ij=k_i+k_j−64 for all pairs; every threshold is positive and
below 64. Total sites are x+6(U−76)=U and total positions
3x+12(U−76)=456−3U.

For 92≤U≤151 put M=ceil((456−U)/2), K=M−24. Split K into
four thresholds k_i differing by at most one. Make k_i+k_j−64
pair-only sites for each pair and fill each domain to k_i+6 with
private singleton sites. All counts are nonnegative:
K≥128 makes pair counts nonnegative; K≤158 and k_i≤40 give
singleton count 198−K−k_i≥0. The occupied site count is
456−2M≤U. At U≥152 put the four domains on disjoint groups
of 38 sites with threshold 32 each.

Run python -B check_frontier.py to verify the exact counts,
availability and pair privacy inequality for every cap through 200.
The proof handles all caps and does not depend on an optimizer,
simulation of a cryptosystem, or implementation.
