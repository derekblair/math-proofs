# Same-pairing alternate covers for centrosymmetric matched rails

This is a local matched-rail result, not unrestricted Sheehan. In
this supplement the alternate preserves the **pairing** of the outer
terminals, not merely their set.

Let two rails each have m=2k+1 vertices, k≥2, joined by a permutation p
that commutes with reflection ρ(i)=m+1−i. The middle vertex of each rail
is fixed by the permutation. Remove those two middle vertices and
identify reflected pairs separately on each rail. The quotient is a
matched-rail graph of length k with p̄(i)=min(p(i),ρ(p(i))) for i≤k.
Every quotient edge has two disjoint lifts. A rail edge preserves the
reflection sheet, and a rung may preserve or exchange it.

## Exact lifting criterion

Call the index-1 terminal of a folded rail outer and its index-k
terminal inner. Any quotient spanning two-path cover lifts to four
disjoint paths, because each simple path lifts uniquely from each
of its two starting sheets and the two fibers are disjoint. Restore
both middle vertices and both red edges incident to each; do not
select the middle rung.

If both folded paths pair outer to inner, the two lifts of each
path reach the two reflected copies of its inner terminal and are
joined through the restored middle of that rail. Their two other
ends are the two reflected copies of the same outer terminal.
Thus the result is a spanning two-cover with the original pairing
of the full rail terminals, regardless of rung twists. If the folded
cover differs from the reference, it uses a rung, so the lifted
cover differs as well. If the folded terminal pattern is instead
outer–outer and inner–inner, the inner path's two lifts and the two
middle connections create a closed component and it cannot be used
by this construction.

## Unbounded classes

* If m=4l+1 and p reverses index parity off the center, reflection
  preserves parity and p̄ is parity-reversing of even length 2l.
  In the folded bipartite graph color the two rails with the same
  index coloring. The two outer terminals now have the same color,
  and the two inner terminals another color. Join each same-color
  pair by a fresh length-two path. Both new paths are forced in every
  Hamilton cycle, and the reference gives one such cycle. The closed
  graph has just two degree-two vertices, so
  [Bondy–Jackson](https://www.sciencedirect.com/science/article/pii/S0095895698918457)
  forces a second Hamilton cycle. Removing its added path edges
  cannot give the outer–outer/inner–inner pairing (that would close
  into two cycles); thus a usable quotient alternate always exists.
  The original odd graph is nonbipartite, since its matching reverses
  parity away from the middle but preserves it at the middle.
* A decreasing consecutive image pair in p̄ gives a direct two-switch:
  remove the two rail edges at the matched adjacencies and use the
  two rungs in crossing order. Both paths join an outer to an inner.
* If p̄ satisfies either of the
  [folded involution hypotheses](../sheehan-involution-rails/), its
  additional quotient Hamilton path between first and last indices
  lifts within that construction to two paths each from an outer to
  an inner terminal. Reversing its rail, however, changes which is
  outer and which is inner. Thus this statement is for actual folded
  involutions under the natural outer-to-inner indexing, not a
  generic skew-involution guard without rechecking the ends.

The small pairing table is checked in Lean, independently of the
literal small-graph lifts and arbitrary-sheet exact replay. The
general lifting and Bondy–Jackson use are written, not end-to-end
formalized. This supplies unbounded subclasses, not a general cover
theorem or an unrestricted Sheehan proof. Klee's original
cross-pair/path formulation is a different demand, discussed in
the [previous supplement](../sheehan-rails-extended/).
Interactive Gemini 4 Neon xhigh prompted the reflection idea.
