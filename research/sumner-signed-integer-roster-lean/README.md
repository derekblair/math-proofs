# Signed rooted roster: exact packed-key and embedding transfer
The tree representation is an ordered forest of signed children at one root.
A link emits opening bit 1, sign bit (1 parent-to-child, 0 child-to-parent),
then the complete child contents. The closing bit is 0; an unsigned root key
has a leading 1. Lean proves exact consumption, both directions of
order-indexed natural-key decoding, and a length of 3n−1. Thus for order 14
any such key fits in 41 bits; the Boolean and natural encoders do not depend
on a hash or floating-point representation. The append/shift identity
connects the word definition to chunked binary concatenation.

The semantic vertices and directed arcs are built recursively using disjoint
sums: adding a child yields precisely one edge between the child root and
the shared parent root. A concrete directed relation with an explicit
arc-reflecting presentation inherits any embedding verified for its matching
decoded representative. The reversal transfer uses the opposite host,
with an explicit proof that reversing every edge in the signed term reverses
its arc relation. Five kernel-reduced fixtures check both edge signs, invalid
syntax, overflow, and an actual order-14 key.

This formalizes signed-word parsing, exact natural packing and collision
freedom, and a sound abstract receipt-to-concrete-orientation transfer.
It does **not** prove that the JavaScript census represents every orientation,
formalize sorted children or undirected-center selection, establish
membership of all actual orientations, or supply the per-key tournament
receipts required by the roster-transfer theorem. It does not prove Sumner
at any order by itself.

## Replay
Use Lean 4.27.0 with the project's Mathlib dependencies available in
LEAN_PATH. Run `sh replay.sh` or provide the executable through LEAN.
No server, external verifier, native_decide, or new axioms are used.
