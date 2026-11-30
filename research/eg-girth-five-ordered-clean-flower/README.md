# Actual graph incidences around five-sided faces

The dirty-pentagon theorem uses actual graph edge sides: when two proper
pentagons share an edge, their union gives a simple 8-cycle. At girth five
without an 8-cycle, a non-hexagonal neighbor of a pentagon is therefore on
a boundary of length at least seven. The proof eliminates a same-face
mate using the indexed simple-pentagon boundary, not connectivity.

The clean-pentagon theorem starts from an actual ordered pentagon and five
of its touching hexagon rings. Lean derives an injective chart and its
surviving extensions under the stated mixed short-face incidence rules.
Any provided short exterior face at one of ten exact positions produces a
true simple C4, C8, or C16. Ordinary Lean also derives five distinct
incident hex face IDs and connects dirty/clean side charges to the earlier
weighted bound conditional on an explicit local clean-hex surplus.

The raw choices and orientation of the ordered exterior ring, automatic
local surplus from the raw side mates, and end-to-end signed girth-five
bound are not all derived here. New combinatorial transfers use ordinary
Lean; the end results that use the finite flower census inherit compiler
trust. See ASSEMBLY.md for the exact statements and boundary. This is not
the full Erdős–Gyárfás conjecture.

Use `LEAN=lean bash replay.sh` with Lean 4.27 and pinned Mathlib
a3a10db0e9d66acbebf76c5e6a135066525ac900.
