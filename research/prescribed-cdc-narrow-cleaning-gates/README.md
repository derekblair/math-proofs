# Typed size budgets for narrow six-mark basal seeds and last-clade erasures

These reductions concern exact actual normalized profiles, not pure-color relaxations or a noflow claim. A clean marker has a label-closed singleton clade; for full support this means its scalar load projection omits zero. A completely dirty profile has no clean marker. A comb is a full-support rooted branch without a full/full child fork.

## Any narrow basal support-five child has width at most 85 or 128

Let a full-six fork of width≤256 have proper-support children. If one child supports five labels and the other is disjoint, it is the singleton on its remaining mark, and the exact disjoint width is twice the support-five child width. Therefore that width is at most 128.

If supports overlap and one child supports five labels, the other child's support X has exactly one exclusive marker. If dirty, the previous exact fourfold gate gives parent width≥4n for the support-five child width n, hence n≤64. If clean, its scalar set is {B,C} or {A,B,C}. In the first case, the two recoded sets are {A,C} and {A,B}. For every fixed exclusive tuple of the other child, let s,t be its attained shared-fibre sizes under the two orientations, dropping one shared coordinate forced by total load. If both are nonempty, one common scalar value in the first child contributes at least max(s,t) points (fix one compatible point from the first child), and the two exclusive scalar values contribute at least s and t. Thus the parent has at least s+t+max(s,t) ≥ (3/2)(s+t) points over this other-exclusive tuple. With three identical scalar classes in both orientations, it has at least 3 max(s,t), giving the same lower bound. If one orientation fibre is absent, the other still has at least two scalar classes, sufficient. Summing yields parent width≥3n and hence n≤85. The arithmetic is Lean-checked. This narrows the input catalogue needed for general basal narrow-seed enumeration; it does not presently enumerate the width85 or width128 cases.

## Size limits for a unary fork that erases all remaining clean clades

Suppose the carried child F already has full six-label support, the proper off-arm Q has actual support U, and their parent is completely dirty of width≤256. Let E be the complement of U. Every exclusive label in E is already dirty in F, because adding Q does not change whether such a label has a closed singleton subtree. The parent profile includes, in one orientation, all translates L(F)+R(Q). Choose one witness point of L(F) per distinct exclusive projection on E. Since Q has no coordinates on E, the translates of its whole real profile for different chosen exclusive tuples are disjoint. Thus parent width≥|projection_E(F)|·|Q|.

Collapse all U labels into one supermark in the actual carried tree. Its new normalized profile is an exact actual profile on |E|+1 labelled groups. It is bijective to the original exclusive projection, because the omitted supermark load is forced by total A. It still has at least |E| dirty markers (all original exclusive ones). **A merge can introduce a pure pair period**, so it would be unsound to restrict the compressed catalogue to period-free profiles.

* A support-four off-arm leaves two exclusive marks. The exact unrestricted support-three closure has 83 raw profiles, and minimum width among full support with at least two dirty marks is 8. Hence the off-arm width is at most 32.
* A support-three off-arm leaves three exclusive marks. The exact unrestricted support-four closure through width24 has 91 S4 orbits and 58,595 relative transitions. Its minimum width with at least three dirty labels is 24; a minimizing state is periodic. Monotone width truncation retains all states that could be smaller. Hence the off-arm width is at most 10.
* A support-five off-arm leaves one dirty exclusive marker in the carried child. The exact fourfold gate, which applies even if the second child has no exclusive labels, gives off-arm width at most 64.
* Support-one/two off-arms already have at most one/four loads for elementary reasons (a K-free support-two profile has at most three).

These constraints describe the LAST unary step creating a completely dirty narrow comb from a seed with at least one clean singleton. They do not prove no such step exists. They extend the finite verification strategy without silently changing the genuine cut or load semantics. All numerical bounds use actual exact profile sizes.

Run ./replay.sh with Python 3, a C++20 compiler, and Lean 4.27. The small-width exact closure has no pure-period pruning and all quoted lower bounds are derived from it. No general six-mark conclusion is claimed.
