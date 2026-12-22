# Input-linear exact four-cycle counting for two-parameter Hamming covers

For a bipartite graph given by ordinary adjacency lists, n vertices and m edges, suppose one shore's neighborhoods have a cover by k Hamming balls of radius r. Unknown centers, unknown memberships, unknown radius, and unknown which of the two given shores has the promise are all allowed. There is a deterministic algorithm to count C4 exactly and return an actual witness if nonempty, in

    Õ(m+n + n k (r+1) + n k² + n r²)

bit time, including discovery. In particular k,r≤n^(1/4), m=Θ(n^(3/2)) gives time soft-O(m+n), as opposed to the previous adjacency-only m k test. No assume-easy compressed input and no FMM. The separation is for the promised class, not unrestricted 4-cycle detection. The detailed older scalar Gram and witness derivations appear in GRAM-AND-WITNESS.md.

## Exact interned row data

Pad the column universe to a power of two N'≤2 max(1,n), and give a leaf the canonical ID 0 or 1 for absence/presence. An internal node's key is (height,left-child-ID,right-child-ID), stored in a single global deterministic dictionary, e.g. a comparison-based balanced search tree. Each key has just one assigned new integer ID. The all-zero tree of each height is built once, and inserting any occupied leaf in a row makes a fresh persistent path from that row's current root, sharing off-path children. Build all rows independently from the zero tree. There are O((m+n) log(n+2)) dictionary work items, each with O(log(n+2))-bit components. By induction on height, equal IDs represent precisely identical bitstrings over their intervals, with no probabilistic hashing or collision caveat.

For Hamming distance cutoff 2r, traverse the pair of roots together, storing but not modifying either tree. Skip any equal-ID pair. Each visited unequal leaf reports its column and signed difference, and traversal stops upon reporting 2r+1 leaves. Any expanded unequal internal pair is an ancestor of a reported unequal leaf: before reaching the cutoff its unequal subtree is investigated until a mismatch, and any partial subtree at cutoff contains the last emitted leaf. Thus visiting O((r+1) log(n+2)) paired nodes suffices, including a completed exact sparse difference if distance≤2r. In fact with H levels and a reported mismatch count d, the finite control checks visits≤1+2Hd; every expanded node issues at most two child visits.

## Recover references and count

Process rows by increasing degree. Test their exact root against all currently selected references until finding one within 2r, otherwise make the row a reference. Distinct selected references have pairwise distance >2r, and therefore cannot share any original ball by the triangle inequality. At most t≤k are selected. Each row gets a signed residual exactly recovered by its first successful query, so e_i≤2r and e=Σ_i e_i≤2m (reference degree no greater than row degree). Recovery work is Õ(m+n+nt(r+1)). Relative to a straight scan per tested reference, the bulk of m now pays only once.

Use A=UV+E and the seven scalar terms in GRAM-AND-WITNESS.md. The prototype inner-product matrix K=VVᵀ requires Õ(t M_V + t²), where M_V is the sum of prototype degrees, by set intersections on smaller rows. In particular M_V≤tn. The residual products F=UᵀE, R=EVᵀ, J=UᵀR, FFᵀ and EFᵀ take Õ(te+nt+t²) as before, and ||EᵀE||² uses Õ(Σ_i e_i²) signed within-row pairs. Thus a tighter accounting is Õ(m+n+nt(r+1)+t M_V+Σ_i e_i²), absorbing te and t² using e_i≤2r and t≤n. Subtract the exact binary-degree terms and divide by four. No actual dense Gram or output matrix is constructed.

Whether r is supplied or not, the counter is correct for all r≥0. The promise only controls the running time. For unknown radius run the independent algorithms at r=0 and powers of two up to a value ≥n, on both specified shores; time-slice one deterministic RAM step from each unfinished algorithm until any complete exact count-and-witness job returns. The number of concurrent jobs is only O(log(n+2)); a guessed radius between r and 2r (or exactly zero) gives at most k recovered prototypes and inherits the bound. Witness extraction uses the usual constant-sized vertex inclusion–exclusion along binary search, and induced subgraphs preserve the same k and r upper bounds, so completing the witness costs only polylogarithmic overhead. Dovetail is an offline deterministic implementation detail, not choosing one correct guess by a probabilistic check.

On the original explicit no-twin family with q⁴ vertices on each shore, q disjoint neighborhood prototypes of size q² and a unique bit flip on each row, m=Θ(n^(3/2)); k≤n^(1/4), r=1. The bound already reaches the input scale. Burkhardt–Harris degree-oriented exact counting actually takes Θ(n²) work on that family because Θ(m) edges have minimum endpoint degree Θ(sqrt n). This is a concrete same-input separation from that general exact algorithm, not a general lower bound or novelty claim. The closest known compression formulas and general scalar count sources are discussed in the companion. Dynamic sharing by hash-consing is standard; the point here is its exact use in the greedy Hamming search with a deterministic promised graph bound.

## Replay

Run python3 -B replay.py (stdlib) and diff against VERIFY.log. It replays the original exact count and witness controls using the new interned discovery, verifies signed residuals against actual set differences, and separately checks every emitted mismatch/cutoff and finite paired-node bound at 1,440 additional threshold cases. The prototype exact scalar sections use Python hash tables for convenience; the theorem can use deterministic balanced trees and sorting. No practical throughput benchmark or Lean formalization claimed.

Independent replay: `python3 -I prefix_tree_exact.py` reconstructs a
separate persistent-tree implementation, checks canonical IDs under
reverse insertion order, and compares 53,040 capped signed differences
and the visit bound with literal set operations.
