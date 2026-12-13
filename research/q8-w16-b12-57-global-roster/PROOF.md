# Exact residual roster: W16/B12, parity 5/7, focal c9

This is an evidence ledger and one target's static sizing, not
a new crossing search. Scope is the mixed (8,16) E41 lane only
after all-axis >=9 and the (3,2,2) exclusion. It does not cover
other B sizes, W sizes, odd-diagonal weights, or Q8 in full.

The 92 marker rows include eight P2 rows (impossible for the W16,
B12 combination) and 84 P4 rows. The previous signed rooted sizing
determines 31 zero-stem P4 markers; the remaining 53 positive
markers carry 566,002 static raw matching permutations. The
first marker ID26 and two prior bounded batches closed 22 positive
markers in scope. This ledger reads literal terminal records from
those two batches; ID82's earlier partial record is overridden
only by its later complete stabilizer/terminal proof. The further
five complete positive markers are 55,59,67,81,82. There are no
other partial marker completions in the residual ledger.

Exact status partition:
- 8 P2 impossible; 31 zero rooted stems.
- 10 literal geometry empty (20,580 expanded raw).
- 12 closed by necessary geometric/coface/axis filters (73,276 raw).
- 4 closed by empty complete affine decode (243,336 raw).
- 1 closed by the exact terminal/cardinality proof plus orbit lifting
  (82; 1,116 raw).
- 26 still unresolved (227,694 raw, all unattempted at marker level).
No equality of unmarked counts is used to claim an alias.

## Exact considered affine-transport class check

Keep the focal direction fixed. A cube isometry on the projected
coordinates is a permutation of the seven axes followed by a
translation; choose whether or not to swap the two ordered facets.
In the whole-cube parity-preserving case, projected translation
parity equals that facet-swap bit. For each ordering of the
distinct marked points within each facet, after the selected swap,
center coordinates on the first listed projected point. Sort the
seven vectors of centered coordinate bits, with each vector tagged
by its prescribed projected direction parity t. Record ordered
facet cardinality and parity of the chosen original first point,
XOR the swap bit. Take the lexicographically minimum descriptor
over all these choices. Equality of keys exactly matches the
corresponding descriptors under such maps: the centered columns
give a matching coordinate permutation; centering determines the
translation, whose parity is the difference of the chosen center
parities and hence the required swap parity. In particular different
keys rule out this form of marked transport. The replay reports
84 different descriptors for all 84 P4 markers. This does not claim
no nonisometric relationship or parity-reversing transport, and
there are no claimed cross-marker aliases in this ledger.

## Next bounded target, not run

The two largest remaining raw markers are 25 and 75 at 16,600
each. The existing quick stabilizer comparison favored ID75
(the ordered, parity-preserving projected stabilizer has size
8, versus 4 for ID25). New exact static sizing for ID75 only
confirms ten marked boundaries split into five orbits of size
two. Its caps by representative (0,2,4,6,8) are
(876,1304,2478,1392,2250), exactly 8,300 total. A fully closed
ID75 would remove 16,600 raw from the 227,694-residual ledger.
No residual permutation, decoder, or terminal model was executed.

Evidence dependencies: ID26
ffb38cd54afa288353f2577313a5b54d9a0880761dda4aad50dc17c141f10868,
tranche 2 10967f1ec1486766a9ec161c1295929887656e234d7a3ec4885b319936bca0e3,
tranche 3 f85e99e0ccac41f87c57edba69549f8e4cc051adf65bbf416ef8069deebe56c6,
ID55 decoder 802c136a16e70c93918f1244ecceb0727bd3e330915204d6ea6bfaa296f3ac5b,
ID59 decoder 0a8fc1ee3be4e8d2ebda99ee70a5b4c108dbda7ebf7c040c46ba9e797ce595fa,
ID67 decoder d8330746bdf83d7e5fc286c681afebc56883c745823d8829c43312e2c3ffc43b,
ID81 complete cd0fbdb76b0ee3d081b8bc230e0c0643715e26efdca5381fbb2d2f336a0ae28c,
ID82 complete 49bd18bd35ea75d3ed44e0fbfa6a89ced7baed14d22c28b2959d1e9491c856cd.
