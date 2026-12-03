# Seven-deletion neighborhoods for the gains-(1,1,5) starter

Fix the 238-vertex cyclic seven-sheet starter with weights
\((1,1,2,2,1,29)\) and normalized gains \((1,1,5)\). Any simple
cubic completion of this starter avoiding all cycles of lengths
4, 8, 16 and 32 would differ from **every** simple deck-invariant
reference completion by at least **eight removed matching edges**
(at least sixteen in their symmetric difference). The gains-\((1,1,3)\)
starter has only the [radius-six conclusion](RADIUS-SIX.md).

## Necessary constraints

A cap-free completion contains no fourteen intact matching orbits by
[the existing orbit-core exclusion](CORE-AND-ROBUST.md). Thus a change
of seven matching edges cannot have all its removals in one orbit.
Every short-cycle witness in an invariant reference supplies all
seven deck translations; the removal set must hit each. Primitive
strict unary witnesses require seven removals from a single orbit,
so 1,139 orbit choices cannot occur in any surviving reference.
Primitive strict binary witnesses require all seven removals in the
pair's orbit support. In particular, 468,360 incompatible phase-pair
certificates strengthen those constraints to outright exclusions, as
shown in the [phase-pair lemma](RADIUS-SEVEN-PHASES.md).

For a selected larger strict witness or witness bundle requiring
at least seven removals, all seven must lie in its union of orbit
supports. Maintain the intersection \(A\) of all activated strict
supports. A branch with \(|A|<2\) fails by the orbit-core exclusion.
Any selected soft witness requiring at least four removals adds a
demand of at least four in its own orbit support. Two disjoint soft
demands are immediately impossible. When \(|A|\le5\), one may also
enumerate hypothetical orbit multiplicities totaling seven, with
at least two nonzero entries and all soft supports receiving at
least four. This relaxation need not model physical edge choices:
failure even in the relaxation excludes the branch.

The additional negative bundles require either disjointness down
to at most one common anchored orbit or an exact contradiction
after enumerating one removal in each translation of a single
literal strict cycle. Each condition is monotone in the selected
reference orbits, so a failing partial matching has no valid
extension. The uncached replay branches on a currently uncovered
quotient position with the fewest available incident orbits, checks
these necessary conditions, and exhausts all complete references.
Since every cap-free matching at distance seven from a reference
would satisfy them, exhaustion yields the stated exclusion. No
Lean or conjecture-wide claim is made.

## Exact replay

Run `bash replay_radius_seven.sh` beside the existing radius-six
and orbit-core helper files. Every positive binary witness is
checked via simple paths in the literal 238-vertex graph. The
Python proof separately reconstructs each higher literal witness
and solves the exact finite reference matching problem. It uses:

* 1,139 strict-unary and 1,812 soft-unary witnesses;
* 828,906 strict-binary, 459,723 soft-binary, and 468,360 phase-pair
  certificates;
* 9,266 strict larger bundles, 718 soft larger witnesses, and
  1,145 negative larger bundles (compressed JSONL).

The independent pure-Python replay exhausts 126,933 nodes.
An uncached native discovery cross-check gives the same count;
its trace was used only to select witness bundles, not as the
standalone proof. Source-only setup may take several minutes.
