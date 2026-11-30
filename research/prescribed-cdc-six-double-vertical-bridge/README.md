# Double-vertical contact one-edge lemma

This is a local six-mark result, scoped to the one-edge (2,5) against
(4,5) geometry. It does not assert that an arbitrary six-mark quotient
admits a flow. The two proper five-support branches have old normalized
stem A. A vertical line means all variations in colour A along the even
patterns on that five-set. A horizontal line means all variations in
B. Write A=1,B=2,C=3 in the Klein four-group; use high and low bits for
B and A, respectively.

The end of a trivalent stem has two orientations, the small arm recoded
R and the five-arm L, or their simultaneous B/C swap. Here L=(A B),
R=(A C B) and tau=(B C), with tau L=R and tau R=L. Every nonmonochrome
branch supported at a given mark can take the two nonstem values B,C
at that mark (the existing scalar support lemma). For a horizontal
five-arm, the existing H promotion gives a full six-support vertical
line whenever its nonmono companion contains the missing mark. A
vertical five-arm recoded L varies in B on its old five marks; the
companion R images of B,C are A,B, with different high bits at its
missing mark. Consequently its endpoint's high projection is
then full. The full vertical line at one endpoint and the full high
projection at the other meet. This handles H+V (or H+H by the previously
proved promotion).

## Two vertical lines

Let x be the F-side omission and y the H-side omission. If x=y,
choose raw companion B at x on both sides. Its R image A survives
the global tau swap. Use the old B direction after L at F and the old
C direction after R at H. The two even-direction spaces on the other
five marks sum to every flux with that fixed omitted coordinate and
the fixed stem total; hence the lines meet.

For x different from y, use the same different-direction orientations:
F=(five L, companion R) and H=(five R, companion L). Their stem totals
coincide. Separate the six-coordinate difference in basis B,C: the B
coefficient at x must vanish and the C coefficient at y must vanish.
These are sufficient because both coefficient words already have even
parity from the zero total, and the remaining supports allow precisely
those variations. The B coefficient is high xor low in the native
B,A coordinates, and the C coefficient is low. If the native five-arm
vertical anchors have fixed high words p and q, the precise condition
is the two-bit xor-sum test
```text
(p[y],q[x]) in { (ell(t[y]),high(t[x])) : t in F2 }
             + { (high(u[y]),ell(u[x])) : u in H4 }
ell = high xor low
```
for the two specified opposite line directions. This is an iff for
those chosen lines and available companion points, and only a sufficient
test for a whole flow.

If y is F2's other mark and x appears in H4, the two nonstem choices
for t[x] give (0,1),(1,1): their corresponding t[y] is A xor t[x].
The second projected bit of H4 takes both values from the nonstem
choices for u[x]. Thus the sumset is full, regardless of its first
projected bit. In this geometry both vertical arms always meet, so
every two-rich case follows without enumeration. For other geometry
shapes the sign-pair route need not pass all anchors; retain the exact
residual. In particular the raw support scan is not evidence of any
counterexample to a graph statement.

Ordinary Lean proves the coefficient decomposition with inherited
evenness, the palette table, and the four-sum covering implication.
Independently the Python control constructs actual full six-coordinate
affine lines and tests exact set intersection in 20,832 cases from
the original three two-arm and 9,011 four-arm catalogue records. It
also produces exact 4/3/2/1 projection cardinality counts for each
of the six distinct-omission geometries. These are catalogue-row
counts, not counts of realized robust trees.
