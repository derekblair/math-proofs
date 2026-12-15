# Five bare vertices in the projective plane

Every finite connected simple cubic graph polyhedrally
cellularly embedded in the projective plane has a simple
cycle of length 4, 8, 16 or 32 whenever its second core
has at most five bare vertices. The bare count refers to
unmarked first-core vertices not on any facial triangle
of the first core, as in the [contraction proof](CONTRACTION.md).
There is no bound on the original graph's order.

Suppose the four lengths are absent. The [previous fused-star
theorem](FUSED.md) handles b≤4, so let b=5. Its exact integer
relaxation still applies without change, with the same
face-contact capacities, summed long-port identity, and
bare-star multiplicity equations. The [bare-star density
bound](STARS.md) gives \(33N\le282\cdot5-390=1020\) for
the second-core order N. It is even by cubicity. Its
simple dual has \(F=N/2+1\) vertices and \(3F-3\) edges;
simplicity forces F≥6. Thus N is one of 10,12,…,30.

The arithmetic replay produces those eleven systems in
exactly the form described in FUSED.md, then verifies their
negation by integer Farkas multipliers. Orders 18 and 20
have binary branching trees (27 and 51 nodes, respectively);
every other system is eliminated by one certificate leaf.
All told there are 49 exact leaves. Integer splits exhaust
all variable values, and each leaf is checked to yield a
strictly negative right-hand side and nonnegative
coefficients for nonnegative variables. No numerical
optimization is trusted in the replay, and no map census
is needed.

Replay with python3 verify.py. The topological part of
the argument is written, not Lean-formalized. This is not a
solution of the unrestricted conjecture.
