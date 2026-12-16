# Two-edge common core with the same singleton at both (1,5) ends

Let a finite physical trivalent tree with six marks have a common
core of exactly two edges. At both endpoints the two exterior arms
partition the marks into (1,5), and assume the singleton is the
same mark x at both ends. Suppose the middle twig uses at most two
marks. If every nontrivial cut between the six marked groups has
cost at least four, the tree has a nowhere-zero Klein-four flow.
No size bound or profile census is needed beyond the earlier
ordinary robust-five theorem and its exact two-label scalar table.

If the middle lacks x or is monochromatic, put the three path
vertices and all the other marks on one side, isolate x on the
other, and place the two monochromatic x endpoint arms on the
x side. This needs at most the two endpoint x stems and one
middle stem. Thus the middle has exactly the marks x and y for
some y distinct from x. A pure pair period in that literal middle
arm would allow merging x,y in the full marked quotient, using
the ordinary five-mark theorem, then restoring x,y balance using
the pure directions. Exclude this easier case. The normalized
two-mark profiles remaining are precisely the scalar sets
{B,C}, {0,B,C}, and {A,B,C} at x. With outside pin opposite x,
their capped x-only costs are 1, 2, 1 respectively. Isolating x
costs no more than two endpoint stems plus this middle cut
(by placing all path vertices off x). Thus physical robustness
forces {0,B,C}. Its exact paired pinned cut for x-only is (2,1),
so with outside pin on the x side it contributes 1.

Now make a true smaller marked tree: keep the two five-mark
arms as rooted literal subtrees; join their stems to a single
new trivalent vertex, with its third edge going to a new leaf
marked y. The five remaining marks all occur. For any nontrivial
cut of those marks and either pin s of the new vertex, extend
it to the original tree by putting all three path vertices
and x on s. The two mono x arms contribute zero. If y lies on
s, the middle twig contributes zero because both marks agree.
Otherwise the original middle twig contributes exactly one,
since its outside pin is on the x side. These costs agree
exactly with the new y-leaf edge at the chosen pin. The two
literal five-arm contributions are unchanged. Consequently
both pinned costs of every nontrivial cut in the new tree
are at least four, by robustness of the original.

Apply the ordinary robust five-mark theorem to the new tree.
Write a,b for the nonzero colors of its two five-arm stems.
The y-leaf edge is nonzero, so a≠b and its color is r=a+b.
Retain the existing colorings of both raw five-arms. Give
the left and right actual path edges colors b and a
respectively. Color both actual mono x endpoint stems with r,
and the middle stem with r. The three path vertices now have
all three distinct colors. Choose an actual middle coloring
with x-load zero (available by its exact scalar profile)
and hence y-load r. The two mono x stem loads equal r and
cancel. All five visible marker loads are unchanged from
the smaller flow. This proves an actual original flow.

Lean separately verifies the universal packed Klein-four lift
and necessary arithmetic (no tree order enumeration). The graph
construction and robustness extension above are written proof.
Replay: lean SameSingleton.lean with Lean 4.27.0.
