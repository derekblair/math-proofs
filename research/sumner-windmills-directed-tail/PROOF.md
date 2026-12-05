# Oriented windmills with directed tails: an infinite low-degree family

Fix r≥3 and positive integers s₁,…,s_r, with S=Σs_i. Take centers c_i all pointing to p, with s_i distinct private leaves pointing outward from each center. After p put a directed path p→x₁→⋯→x_t with 1≤t≤S/4. All displayed vertices are distinct and these are all tree edges. This oriented tree has n=S+r+t+1 vertices.

**Theorem.** Every tournament on N=2n−4 vertices if r is even, or N=2n−3 if r is odd, contains it. This is a written upper bound, not a priority, optimality, or Lean claim. Its dual follows by reversing arcs.

## Find an eligible target and distinct tail

Set q=floor((r+1)/2), D=S+q+t and N=2D+r−2. The parity formulas follow immediately. Let H consist of vertices with outdegree ≥D, and let X be the complement. Write h=|H|, m=|X|. Since every vertex in X has outdegree at most D−1, averaging on X gives m≤2D−1 and h≥r−1. We need p with at least r predecessors usable as centers, all but at most one in H, and at least t successors.

If h=r−1, X is a regular tournament of order 2D−1 with all its vertices of total degree D−1. Thus H→X. Pick any p in X, all r−1 high vertices, and an additional X predecessor of p for the centers; p has D−1≥t successors in X. The one low center has degree exactly D−1.

Now suppose h≥r. At most a=2t−1 vertices of the whole host can have outdegree <t: the induced tournament on such a subset has average outdegree at most t−1. If m≥4t−1, the number of arcs H→X is at least m(h+r−1)/2, by subtracting the at most m(D−1)−m(m−1)/2 arcs from X to H. If at most a vertices of X had ≥r predecessors in H, the upper bound on H→X would be (r−1)m+a(h−r+1). The lower bound exceeds it by (h−r+1)(m/2−a)>0. Therefore some p with ≥r high predecessors has outdegree ≥t.

If m≤4t−2, failure to find a p meeting both conditions bounds the total arcs whose tail lies in H by (r−1)N+a(h−r+1), covering at most a exceptional vertices of outdegree <t. But at least Dh arcs have tails in H. Put u=S+q−t, so h≥N−4t+2=2u+r, D−a=u+1, and N−a≤2S+2r. Since t≤S/4 and q≥r/2, u≥3S/4+r/2. The required strict difference follows from

```
(D−a)h ≥ (u+1)(2u+r)
       > (3S/4+r/2)(3S/2+2r)
       ≥ 2rS+2r²+3r²/8
       > (r−1)(N−a).
```

For the middle inequality expand the product: subtracting 2rS+2r² leaves 9S²/8+Sr/4−r²≥3r²/8 because S≥r. This establishes the desired p in every case, with h≥r selecting all r centers in H.

Choose any t successors of p. They are separate from its chosen predecessor centers. Every tournament on t vertices has a directed Hamilton path (insert a new vertex into a prior path immediately before the first vertex it beats, or at the end if none). Along that path the t successors seat x₁,…,x_t.

## Allocate all private leaves by subset degree sums

For each center form its candidate pool of successors after removing the other centers, p and the t tail vertices. In any k nonempty selected centers, let b be their total number of requested leaves. If the union of candidate pools has at most b−1 vertices, then their sum of outdegrees is bounded above by

```
k(b−1)+binom(k,2)+k(r−k)+k(t+1)
= k(b+r+t−(k+1)/2).
```

This accounts for ordinary external candidates, arcs inside the selected centers, arcs to the unselected centers, and arcs to p and the tail, respectively. Actual sum is at least kD−1. With ε=q−(r−1)/2∈{1/2,1}, their difference is at least

```
k(ε+(S−b)−(r−k)/2)−1 ≥ k(1+r−k)/2−1 ≥ r/2−1 > 0.
```

Here positive spoke sizes give S−b≥r−k, and k(1+r−k)−r=(k−1)(r−k)≥0, including k=1. This contradiction gives Hall's condition for the bipartite system with s_i copies of each center's candidate pool, and thus all private leaves seat distinctly.

If t≥2, the largest opposite leaf-parent degree of this tree is exactly one: the center c_i is a source for each of its private leaves, and the unique additional leaf x_t is attached to x_{t−1}, which has one inward and one outward incident arc. At r=3,t=2,S=8 this gives five strict degree-one classes of order 14 with host bound 25, corresponding to distinct positive unordered triples summing to eight. This infinite family is separate from leaf-parent degree-two computational certificates.

The source `check.js` checks the stated doubled-integer inequalities over a bounded grid, the exact arithmetic in the case split, and the five literal graph keys. It is not a substitute for the unbounded proof.
