# Exact local rectangle prototype and compact dispatcher replay

Run `python row.py` with Python and SymPy. The prototype is an exact
single-interval solver for a prescribed signed-gap rectangle. It
forms rational base and normal-direction jet bounds, checks a
unimodular lattice basis change and exact Gram–Schmidt suffix, and
factors the resulting auxiliaries. It recovers points by exact
resultants, or by fixing the small test fixtures' denominators and
intersecting one auxiliary with the original signed gap equation.
That second method is a local adequacy test, not the asymptotic
p-adic curve enumeration stage in the full proof.

The six planted/empty output cases are compared to literal scans of
all four bases. A forced single-auxiliary case uses 64 exact affine
slices, with no denominator-window brute-force fallback. The planted
coefficients are arbitrary fixed positive K,L, not examples of adjacent
cubefull integers. Separate vertical-component checks rule out mistaking
a shared vertical factor for a zero-dimensional intersection.

Run `python compact_certificate.py --read certificate247.bin` for
the same 1,650 exact prunes in a 26,976-byte sparse unsigned-integer
transcript. It needs only the standard library. The compact version is
easier to formalize but has not been checked in Lean. This is not an
end-to-end implementation, performance benchmark, new exponent,
checked larger cap, or solution to the existence question.
