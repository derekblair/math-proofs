# Every partial triangle truncation of a projective fullerene has an 8- or 16-cycle

The [theorem and complete enumeration argument](TEXT/PROOF.md) apply
to every simple connected cubic polyhedral cellular map on the projective
plane with pentagonal and hexagonal faces, with any subset of vertices
replaced by triangles. There is no core-order, marked-count or edge-width
assumption. The [analytic reduction](TEXT/REDUCTION.md) leaves at most
three marks and a core of order at most 66; this is an internal case
bound, not a theorem hypothesis.

The exact enumeration checked 210,116 symmetric spherical maps,
1,048 valid reversing deck/quotient incidences, and 33,972 retained
mark patterns. An independent Python audit checks all local cases and
124 explicit nonlocal cycle certificates. Only lengths 8 and 16
are used in the final result. The complete replay depends on the
copyrighted upstream Buckygen 1.1 generator and its proved generation
scope; its source ZIP is not bundled. No claim is made about the
unrestricted conjecture, historical priority, or end-to-end Lean.
