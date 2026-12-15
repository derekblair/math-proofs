# Erdős #151 at H = 13

## A conditional reduction for K₄-free graphs

For a finite simple graph G, a clique transversal meets every inclusion-maximal clique with at least two vertices. Write τ(G) for its minimum size. Let H(n) be the minimum independence number among triangle-free graphs on n vertices.

> Target    If G is K₄-free, n ≥ 63 and H(n) = 13, then τ(G) ≤ n − 13.

The result proved here is conditional. We reduce the target to the anchor constructions and residual bounds on page 4. The high-degree and good-coloring cases are complete. For the remaining cores, we prove two residual transfers and the final charge argument under explicit hypotheses. We make no assertion that H(63) or H(64) equals 13.

### 1   From a free set to a transversal

Call an edge lone if it lies in no triangle of G. A free set contains neither a triangle nor a lone edge. Its complement meets every nonsingleton maximal clique. Indeed, if such a clique lay inside the set, it would have exactly two vertices. Their edge is not lone, so a common neighbor extends the clique, a contradiction. In a K₄-free graph the converse holds too, since every triangle and every lone edge is maximal.

An open neighborhood in G is free. A triangle there would give a K₄ with the center, and every edge there belongs to a triangle with the center. A vertex of degree at least 13 therefore proves the desired bound.

### 2   The coloring case

A good coloring partitions the edges into red and blue with no triangle of either color. Add every lone edge to the red graph. A new triangle would contain an edge that was lone in G, which is impossible. Since H(n) ≥ 13, the augmented red graph admits an independent set of at least 13 vertices. It contains no lone edge, and any triangle inside it would be entirely blue. This gives a free set.

It remains to treat maximum degree at most 12 and no good coloring. By finiteness, select a subgraph F minimal under edge deletion among those with no good coloring. Keep the same vertex set. A vertex incident to an edge of F is called active.

---
# Anchors and residual colors

## Keeping the original notion of a lone edge

### 3   The gluing rule

Let A be a set of anchors and R a disjoint residual set. Require that no lone edge joins an anchor to any vertex of A ∪ R. Also require that the neighbors of each anchor in A ∪ R are independent in G. Call this pair legal.

If S ⊆ R is free, then A ∪ S is free and has size |A| + |S|. A forbidden edge or triangle cannot lie entirely inside S. A lone edge touching an anchor violates the first rule. A triangle touching one joins two of its retained neighbors, violating the second.

### 4   A protected vertex

Suppose G on R has a good coloring. Add the edges in R that are lone in the original G to both colors. The same triangle argument as on page 1 applies to each color. An independent set of either augmented color is free in G. For a vertex v in R, write q for its degree in G on R and l for its number of incident original lone edges in R. The sum of its two augmented degrees is q + l, since precisely the lone edges are counted twice.

Assume |R| = m + d and every m vertices in each augmented color contain an independent k-set. If there is no free set of size k + 1, each color must have minimum degree at least d. Otherwise a vertex of degree at most d − 1 has at least m other nonneighbors. An independent k-set among them extends by that vertex.

> Protected-vertex test    If q + l < 2d at any vertex, a free (k + 1)-set exists.

| Residual | m | k | d | Sufficient cap | Free size |
| 48 | 41 | 10 | 7 | q ≤ 9 and l ≤ 4 | 11 |
| 34 | 28 | 8 | 6 | q + l ≤ 11 | 9 |

The two Ramsey inputs are R(3,10) ≤ 41 and R(3,8) ≤ 28 [1, 2]. They are parameters of the Lean theorems. In the 48-vertex case, the intended witness starts with degree at most 12, loses three neighbors and has at least eight incident nonlone core edges in G. Constructing the witness and treating residuals without good colorings are separate obligations.

---
# The mixed case at order 63

## What the local link calculation must supply

At b, the link is F induced on its neighbors. A mark v has link degree equal to the number of common F-neighbors of b and v. Assume all marks have degree 2, 3 or 4, called low, middle and high. Set D(b) equal to the low count minus the high count. An assumed mean codegree of at least three gives ∑ D(b) ≤ 0, since each incident degree k contributes 3 − k.

### 5   Charge conservation and balance

Suppose each b with D(b) < 0 has exactly one high mark. It then has D(b) = −1. Send one unit from b to this mark. Write c(v) for the incoming total. Summing the incidence matrix by rows and by columns proves that total inflow equals the number of sources. Assume each receiver has D(v) > c(v). The adjusted quantity

> D(v) + indicator(v is a source) − c(v)

is nonnegative everywhere and strictly positive at each receiver. Its sum is at most zero. Hence there are no receivers, no sources and every link is balanced.

### 6   Coupling across a high edge

For a high edge bv, the two links identify the same four common neighbors. The pairing rule requires a common vertex x low in both links, and forbids adjacent lows in any link containing a high mark. Then b and v are adjacent lows at x. Balance forces a high mark there too, contradicting the rule.

<!-- paired-link -->

An independent generation by vertex addition gave 71, 305 and 1,853 triangle-free links of orders 8, 9 and 10 with degrees 2–4. The safe deletion tests left 44, 122 and 392. Ten balanced high-marked objects gave 2,400 ordered matchings. Exactly 64 survived the middle-mark overlap test. This computation checks the finite rules outside Lean. Applying the tests to every possible core still needs the graph reductions.

---
# The remaining proof obligations

## Reading the conditional theorem

The Lean theorem Erdos151.conditional_bound requires one extra premise. For each minimal core F in a host of maximum degree at most 12, supply the transfers below and the construction appropriate to n. Each plan must give a legal pair (A, R). The final column plus the number of anchors must equal 13.

| Anchors | Size of R | Required information | Free size |
| 1 | 57 | R contains an active vertex | 12 |
| 1 | 56 | n ≤ 64, deleted set has a universal vertex | 12 |
| 2 | 49 | R contains an active vertex | 11 |
| 2 | 48 | Retained vertex with q ≤ 9 and l ≤ 4 | 11 |
| 3 | 41 | General free-set bound on R | 10 |
| 4 | 35 | R contains an active vertex | 9 |
| 4 | 34 | Retained vertex with q + l ≤ 11 | 9 |

At 48 and 34 the good-coloring transfers follow from page 2 with their Ramsey inputs. The other five transfers and the two uncolorable residual cases need proofs. These include the cut count at 56 and the active-vertex density arguments using Ramsey edge minima [3]. The support bound of 21 [4] is one input to locating active vertices.

### 7   Constructing a plan

At 63, we still need to reduce any core admitting no plan to the mixed case. This requires the large-codegree exclusions, the cubic-link argument, a high edge, the codegree range and mean, and the source, capacity and pairing properties on page 3. At 64, construct a plan using the one- and two-anchor reductions or the cubic and locally Wagner cases. At 65 and above, the written argument uses cheap deletions or four anchors on a square, allowing two common cones. These constructions remain outside the formal proof.

A separate computation covers the locally Wagner branch. The checker enumerates 4,510 rooted configurations. Three yield complete neighborhoods throughout their components, each with a checked good edge coloring. The others violate necessary conditions. This finite check and its coverage argument are documented in the companion to this paper.

### Sources

[1] V. Angeltveit, R(3,10) ≤ 41, arXiv 2401.00392.
[2] B. McKay and K. M. Zhang, The value of the Ramsey number r(3,8), 1992.
[3] J. Goedgebeur and S. Radziszowski, New computational upper bounds for Ramsey numbers R(3,k), arXiv 1210.5826, Tables 7, 8 and 14.
[4] A. Bikov and N. Nenov, Australasian Journal of Combinatorics 77 (2020), 35–50, Theorem 1.2.
