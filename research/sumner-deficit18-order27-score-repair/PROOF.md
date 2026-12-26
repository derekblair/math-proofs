# Two score-based repairs for pure-outward deficit 18, order 27

Let T be an oriented tree of order 27 whose marked p has nine inward singleton attachments and a reserved outward singleton. The remaining sixteen vertices on the outward side are unrestricted unless a later statement imposes additional structure. The task is embedding in a tournament H of **51** vertices. Write m for H's maximum indegree. This note repairs specified host/shape subgroups and does not identify or certify every actual low-order residue.

## All pure-outward words when maximum indegree is at most 26

Discard the ten reserved leaves (nine into p, one out); the remaining connected tree has 17 vertices and contains p. A 51-vertex tournament has average indegree 25, so m≥25. For m=25 the host is regular. Root that connected tree at any image p and greedily extend from already embedded vertices; minimum in/outdegree 25 exceeds the number of previously used vertices at every directional neighbor choice. After the core is embedded, p has at least 25−16=9 unused neighbors of each sign, so the reserved leaves fit.

For m=26, strip vertices of induced indegree ≤15 until none remain. If seven successive vertices could be removed, their original indegrees at removal steps j=0,…,6 would be at most 15+j, since only j vertices were deleted. Their total **original** deficit from maximum 26 would be at least Σ(11−j)=56. However the entire original tournament has total deficit 51(26−25)=51. Thus at most six are removed. The remaining host has minimum indegree at least 16, and minimum outdegree at least 24−6=18. There is an available p of **original** indegree at least 25: at least 26 original vertices have that property, since 26 vertices of indegree ≤24 would already use deficit 52. Greedily embed the connected 17-vertex remainder rooted at such a p inside the stripped graph. At a directional extension the already occupied vertices other than the parent are at most 15. After completing the core, at least nine original p-predecessors and at least eight original p-successors remain. Insert the reserved leaves in these disjoint sign classes. Restoring leaves may use stripped vertices; no other restriction applied to them.

## Selected remote branches, in every host

Suppose T consists of the nine p-inleaves, a directed path p→v1→…→vi, a remote branch B of order b attached by its root pointing into vi, and precisely z+1 p-outleaves (including the reserve). Assume b≥7, i≥1 and b+i+z=16. In particular i+z≤9. Let U be a verified universal **unrooted** tournament seat cap for the actual B, and require

    c = U+i+z = U+16−b ≤ 26.

No specific root-position theorem in the smaller branch is used, since every allotted branch seat points into vi. In particular this applies to all such shapes with b≤12 via the applicable certified cap list (use 21, not 20, for order eleven). For b=13,14,15 it applies only if the actual B admits ≤b+10 seats from independent results. For z=0 the shape is every maximal remote pair with that cap. For z>0 it is an explicit restriction: no leftover branch or leaf may attach to a different path vertex. The rest of the proof deals with m≥27, since the preceding theorem handles m≤26 without any cap.

### A cross-score certificate

Choose v of maximum indegree m and put S=N⁻(v), X=N⁺(v), x=50−m. For p∈S let q(p) count its predecessors from X. Because vertices in X each have one incoming arc from v and at most m incoming arcs in total, their signed cut implies Σ_{p∈S} q(p)≥binom(x+1,2). Also q(p)≤1+d⁺_S(p) by the maximum-degree assumption.

For an integer r from 1 to 9, seek p∈S with total indegree at least 9, d⁺_S(p)≥i−1, and q(p)≥r. If none exists, every p meeting the successor criterion satisfies

    q(p) ≤ r−1 + max(0, 9−r−d⁻_S(p)).

The sum of positive deficits below a threshold u=9−r in a tournament is at most u(u+1)/2: for k contributing vertices their internal indegree sum is at least binom(k,2), so the deficit sum is at most ku−binom(k,2). There are at most max(0,2i−3) vertices violating d⁺_S≥i−1 by internal degree averaging, and at each q≤i−1. Thus the bound on Σq under failure is

    m(r−1) + (9−r)(10−r)/2 + max(0,2i−3) max(0,i−r).

If this falls below binom(x+1,2), the chosen p exists. A second simple sufficient criterion without q-threshold is m>17+max(0,2i−3): there are at most 17 vertices with total indegree ≤8, because that already bounds their induced indegrees, and at most max(0,2i−3) failing the internal successor criterion.

For m=27,…,35, the accompanying finite check verifies either a positive cross gap for some r≥max(1,c+9−m), or c+10≤m and the second criterion. The scan uses U=2b−2 for b=7,…,10 and b=12, U=21 at b=11, and uses c≤26 as the worst permitted cap for b≥13. A stronger cap can only relax the required threshold. The only simple-degree fallback rows are (b,i,m)=(7,8,35),(7,9,33),(7,9,34),(7,9,35),(8,8,35). See the inherited branch-seat proofs at [#219](https://github.com/derekblair/math-proofs/pull/219) and [#234](https://github.com/derekblair/math-proofs/pull/234); the low-order outer arm claim under repair is **not** used.

### Allocating the vertices

For m=27,…,35, choose the p just proved. Allocate up to nine p-inleaves in X at their correct predecessor sign and up to z+1 p-outleaves in X at their successor sign. If the latter supply falls short there are x−q such outside successors, so the required internal successor count is i−1+(z+1−(x−q))=i+z−x+q. This is at most q−1≤d⁺_S(p) since x≥15>i+z. If outleaves fit in X, the internal path uses just i−1 successors, supplied by the p selection. Thus in all cases there are enough internal successors for the missing p-outleaves and the i−1 internal path vertices, separately. Order the latter as a tournament directed Hamiltonian path, which exists by the usual induction inserting each new vertex at its first appropriate neighbor. Their final arc to v is automatic. There are enough internal predecessors of p to cover any missing p-inleaves, since its global indegree is at least nine. These sign classes do not conflict.

The total space required in S before choosing branch seats is at most U+i+9+(z+1)−min(9,q)=c+10−min(9,q), and may be smaller if an outleaf was placed in X. With r≥max(1,c+9−m) the displayed bound can be one above m if r=c+9−m. If an outside successor exists, use it for the reserve, saving that one as required. Otherwise q=x≥15 and all nine inward leaves are outside; then S use is c+1≤27≤m. Under the pure degree fallback c+10≤m anyway. Allocate the U remaining positions in S to the branch, ensuring its root automatically points to v.

Finally, if m≥36, find a p in S with internal indegree ≥9 and internal outdegree ≥i+z. The union of excluded rows has size at most 17+(2(i+z)−1)≤34. All jobs fit inside S by c+10≤36, with disjoint p-inleaves and successors; order the selected internal path vertices as above and place B on the remaining reserved positions.

This is an analytic written repair aided by a small exhaustive integer table, not a literal classification of all previous direct words, a new certified count, full host-51 closure, or Lean verification. In particular nonmaximal leftovers off p and large branches lacking the stated certified cap are outside the theorem unless the host has m≤26.
