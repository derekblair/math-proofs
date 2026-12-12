# Exact marked quotient census to order 49

This small census tightens the [long quotient theorem](../PROOF.md):
every simple finite metabelian dipole Schreier cover whose marked
abelian quotient has order at least 28 has a simple power-of-two
cycle. It also records the residual list after adding the separate
[order-one theorem](../../base-one-affine/PROOF.md). It does not settle
all quotient orders 2 through 27 or the general conjecture.

With a basis given by the two marked generators, every finite quotient
is ℤ²/L for a rank-two sublattice L. Its unique column Hermite
normal form has basis (a,0),(b,d) with a,d≥1 and 0≤b<a.
Its index is h=ad. Membership of (x,y) is equivalent to y=dm
for some integer m and x−bm divisible by a. Thus the census requires
neither enumerating group multiplications nor assuming cyclicity.
It checks every factor pair and residue for 1≤h≤49, giving 1,987
distinct marked kernels before quotienting by palette relabelings.

For each kernel, test all six palette choices. A marking passes if:
- none of the 35 nonzero same-shore displacements in the existing
  local chart is a relation;
- one mark is a generator of the cyclic quotient and the other is
  the appropriate covered slope at the published period span; or
- the second mark has order two or three and the period of the first
  modulo it exceeds three or four, respectively, as used by the
  two-row and three-row proofs.

The order-one quotient is set aside by its separate complete proof.
For each palette the displayed tests are only sufficient: an
uncovered table entry means the current checks do not decide it,
not that a graph counterexample exists. Every case of index 28–49
passes. The remaining 112 marked kernels (not quotiented by palette)
have maximum index 27. They are listed deterministically in
RESIDUAL.log.

From this directory run `python3 census.py ../../local-schreier-cert.json`
with Python 3 and no dependencies, and compare to RESIDUAL.log.
The census is an exact finite use of the earlier written graph
theorems, not an end-to-end Lean proof.

`MarkedCensus.lean` independently kernel-checks each of the 22
Boolean coverage calculations for indices 28 through 49 on Lean
4.27 (Init only, `lean MarkedCensus.lean`). The Python checker also
compares the literal Lean displacement data to the reconstructed
chart positions. Lean does not verify the written lattice
classification or the graph mathematics end to end.
