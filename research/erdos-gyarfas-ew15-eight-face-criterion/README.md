# Eight retained face contacts force a dyadic cycle without a gap cap

[The theorem and certificate](PROOF.md) specify eight actual maximal contact runs on a shortest essential cycle of length 15 in a simple cubic 3-connected graph polyhedrally embedded in the projective plane. If the eight contacts represent distinct singly occurring faces of size at most eleven, one of the lengths 4, 8, 16, or 32 occurs. All other faces, including repeated faces among the omitted blocks, have no size or contact-span restriction.

Run `sha256sum -c SOURCE.sha256` and `sh REPLAY.sh`. The replay covers all `2^14` normalized breakpoint choices, checks the eight possible literal schedules and ten mapped representative placements, and transports the exact ordinary table and forbidden tuple certificates. This does not prove the full edge-width-15 result and is not Lean-formalized.
