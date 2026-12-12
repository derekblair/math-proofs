# Independent audit of a shared-sign affine gate

The fixed chart has eight systems over F3. The 21 star coordinates and
six nonstar b,c coordinates are shared. For each of the three nonstar
types, duplicate its six slope/intercept coordinates into two distinct
blocks, giving width 21+6+3*12=63. Only the entries in the second
singleton color of each nonstar type change sign between its blocks.
For equality and disequality rows, the appropriate singleton color
is recorded by the zero-slot row index; the first 24 unit-form
disequalities are unchanged. The retained zero-origin gauge is shared.
The b_(0,1)=1 row is temporarily removed; b_(0,1) remains required
nonzero and is a common star coordinate.

For sign word s, define E_s on coefficients by selecting one six-column
block for each nonstar type and reordering to original variable order.
Take the duplicate blocks to separate coordinates (they are not two
addends of the same coefficient). Embed a 45-coordinate vector via
its selected block copies and zeros on the other copies. For each wide
row r, its evaluation on this embedding agrees exactly with E_s(r)
evaluated on the original vector. The independent sparse raw selector
audit checked 2,234,880 individual coefficients against fully separate
ordinary signed row generation on 64 ranks and all eight signs. The
selector proof is linear over F3; its elementary additive and
pairing identities are also checked with the ordinary Lean kernel.

Thus the original homogeneous sign system is precisely the restriction
of the expanded constraint system to its sign-coordinate subspace, not
equivalent to unrestricted wide feasibility. In particular genuine wide
infeasibility can eliminate the entire chart. Wide feasibility says
nothing about whether any sign can survive.

Expanding and replacing the equality basis by a row-equivalent basis
does not change the feasible set. Add only forced ternary
sum/difference equalities: these hold for every feasible vector of the
wide system. Reduce all required forms modulo this equation space;
their values on feasible vectors do not change. Deduplicate projective
copies because their zero sets are the same. A common contradiction is
therefore valid for every sign by the restriction identity. Otherwise
select rows and forms for a sign then re-eliminate: a wide pivot can
select to zero or become dependent. The code rebuilds the selected
basis via repeated extension, never treating pre-selection rank as
post-selection rank. This is equivalence for each restricted solution
set, not just one-way pruning. Subsequent per-sign forced closure and
independent components count exactly as in the previous ternary audit.
The negation gauge involution pairs b=1 and b=2, preserving each fixed
sign because signed coefficients are not part of the variable vector.

A separate star-forward variant shares only row operations on common
columns; it keeps separate residual row elimination. Star-free
inequations (free star columns can remain, but their pivot columns
cannot) justify projecting out pivot variables before residual closure.
The intermediate split variant zeroes only those coordinate copies
fixed at its branching level, preserving all descendant restrictions.
These two variants were checked on fixtures, not benchmarked as
production changes.

In our gated end-to-end benchmark, a zero count suppresses only the old
affine emitter for that sign. A positive count invokes the unchanged
emitter in its original order, then must equal the new exact count.
All eight literal counts are still independently checked, including
zero signs. Projection, independent geometry, matching and pair cover
are unchanged. Results are compared as entire status streams and
against original immutable receipt SHA256 values.

## Replay and limits

The default control compares four exact algorithms on 136 charts and
1,088 signs. It reproduces 12 shared contradictions (96 signs),
312 early exclusions in the halfway variant, 183 positive signs, and
four chosen full solution sets. Its printed timing is affine algebra
only, not end-to-end. The selector replay separately checks 64 exact
production chart ranks and all 512 signs. Benchmarks are two fixed
1,024-chart rank intervals, not a random or representative sample.
No broad speedup or production switch is claimed.

Regenerate MASTER.log with node master.js > MASTER.log; its frozen SHA
is 346d583326f04a29eaaf7c4c50aa10cd19689e25180dc1abe149819af230677f.
Run ./benchmark.sh, then rebuild the 4,096 rank-stratified manifest
with TOMAR_FAST_GRIDS=1 node manifest.js 4096 > MANIFEST.log and run
TOMAR_FAST_GRIDS=1 node selector-control.js MANIFEST.log. Validate
Selector.lean using an ordinary Lean 4.27.0 driver, checking the axiom
log and exit status. This covers elementary selector algebra, not
an end-to-end Lean verification of incidence geometry.
