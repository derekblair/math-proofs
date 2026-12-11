# Condition the k=12, q=2 search on a fixed signed zero pair

There are 46 sites where the centered base vanishes. A quota-two local
correction chooses two distinct such sites and an independent sign at
each. There are 4,140 possible signed pairs. The 144 centered-base
linear maps and 128 affine layer shears act on these, preserving
the class-zero conditions. Exact orbit closure and a separate direct
one-step expansion of each representative give the same partition into
58 orbits. The attached atlas lists all representatives and orbit sizes.

Fix one signed pair `Z`. The remaining ten corrections lie on nonzero
base sites, where the base supplies their signs. Apply the usual palette
test to `A' = A − 3 Walsh(Z)` and the ten-site transform. This changes
the packed join from six-plus-six to five-plus-five and removes the
off-base sign branches from that join. The original spectrum is used to
recover the base stabilizers before shifting it. The linear prefix test
uses only maps fixing the fixed signed pair; the affine shear test
initializes its Gaussian basis with the constraints that fix that
same signed pair. This retains a representative in each conditional
orbit. Both signed zero positions are put back before full phase-sign
alignment. The capacity bound still uses total size 12 and quota 2.

For each of atlas cases 1, 11, and 14, an independent direct integer
enumerator checked all 8,008 ways to choose ten movable sites from a
fixed sixteen-site pool. The pools each include a known valid local pin.
The two methods gave exactly one, identical, pin in each comparison.
One tested pair shares a quotient point and has opposite signs.
This validates the implementation on bounded controls only; no
complete atlas exclusion or end-to-end Lean result is claimed here.

Use the count-12 replay setup and the named sources with file prefixes
stripped. Regenerate the 144 maps with `k12-signed-base-linear-group.py`,
then run `k12-q2-zero-pair-atlas.py <base> <linear-group-file>`.
Compile the fixed-pair solver with C++20, as for the existing search.
The bounded controls use `audit-k12-fixed-pair.py <base> <atlas>
<q2-residue-0-pilot> <fixed-pair-executable> <output-directory>`;
obtain that prior pilot with the original executable, size 12,
budget 18, residue 0 of 128, and quota mask 4.
The full single-pattern driver is `bash run-k12-q2-fixed.sh <atlas-id> ...`.
