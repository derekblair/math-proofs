# Nonsoluble semiprime cofactors with higher metabelian cyclic-third cores

This extends the [all-class-at-most-three result](../erdos1160-semiprime-through-class3/) at odd cofactors 15 and 21. The **joint** count uses strictly less than one quarter of each exact dyadic target at every exponent, counting both all class-at-most-three normal 2-cores and arbitrary higher class metabelian normal 2-cores with cyclic third lower central subgroup.

For a metabelian kernel its derived subgroup is abelian, so conjugations on it commute. A surjective restricted action and an exact triple-swap identity then constrain the full commutator, not only its image modulo the fourth lower central term. The runnable controls reproduce 152 exact comparison rows and literal signed tests including a class-four group.

The remaining nonsoluble cases have class at least four and are either nonmetabelian or have noncyclic third lower central subgroup. The earlier soluble bound still applies. No full comparison or Lean verification is claimed.

Run `sh replay.sh` with Node.js.
