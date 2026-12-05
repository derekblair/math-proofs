# Exterior locking required by the reciprocal P4 configuration

This is a necessary obstruction in the order-62 support-28
\((9,9,10,10)\) reduction, not a closure of the D=3 case or a
resolution of Erdős #151. It applies when the degree-ten parents
\(a,b\) are nonadjacent and share a reciprocal four-vertex path
whose two outside common receivers coincide at the degree-nine
exception \(x\). Use the preceding P4 atlas and path-extension
lemmas for those premises.

Delete the P4 and \(x\), and fix a monochromatic-triangle-free
two-coloring of the exterior. The link of \(x\) in the remaining
boundary is its protected degree-nine chart with the two
identical low receiver slots removed. The parents \(a,b\) are
still distinct, nonadjacent chart vertices. In any assignment
of colors to the seven \(x\)-spokes, a chart edge \(uv\) of color
\(c\) forbids \(xu\) and \(xv\) both having color \(c\). If the
spokes \(xa,xb\) can be assigned the same color, the same-receiver
P4 extension applies: the endpoints see identical colors on
their two boundary edges to \(x\), so neither is constrained.
Thus a minimal Ramsey obstruction requires the exterior's
chart-edge coloring to be blocked by the local equality test.

A literal atlas replay finds five marked receiver charts, with
blocked coloring counts \(36,10,30,10,6\), respectively
(chart IDs 14, 25, 33, 38, 43). Up to simultaneous complement
and link automorphisms preserving the parent set there are
\(10,4,15,4,2\) respective orbits. Notably **every blocked
coloring is one edge flip away from extension**, and there are
at least \(5,6,5,6,8\) such flips respectively. For each chart,
the script also lists a fixed set of edges any of whose flips
repairs every one of its blocked colorings.

Those repairing flips must all be globally locked in the
exterior of a minimal obstruction. Otherwise do the flip,
extend the spokes at \(x\) with parent agreement, and then
extend over the P4. A locked edge must be the unique
minority-colored edge of a triangle of the exterior: such
a triangle is precisely what a single flip can make
monochromatic. Different repairing flips require distinct
witness triangles, since no valid triangle has two different
minority edges. Each witness uses at least one vertex outside
the receiver's link: the link is triangle-free by K4-freeness.
Consequently this D=3 subcase requires at least five distinct
exterior locking triangles attached to distinct receiver-link
edges, and eight for the sole \((3,4)\) parent-codegree chart.

To replay, point the script to the existing regenerated
protected degree-nine atlas:

    python3 local_extension.py /path/to/ATLAS-9.log

The control tests all edge colors and all admissible spoke labels,
not a selected coloring or search cap. The conclusion does not
assert the listed exterior locks are impossible. No Lean claim.
