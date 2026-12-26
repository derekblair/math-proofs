# Completeness of the marked-leaf component cut

For an actual finite acyclic connected Mathlib simple graph with a
specified leaf and its parent, splitting at the parent gives the
following exact typed data.

- Parent neighbors are equivalent to components of the graph with
  the parent deleted. Each component is itself an actual tree and
  has precisely one attachment root.
- The component of the marked leaf has cardinality one. If the
  parent has exactly d opposite-sign neighbors relative to the
  mark, exactly d components have opposite attachment sign; they
  are explicitly indexed by Fin d. Every remaining component is
  either the marked singleton or has matching sign and is distinct
  from the marked component. Both orientations of the marked
  edge are covered.
- The sizes of all components plus one recover the original
  order, and each component has strictly smaller order. These
  are the necessary exact size rules for recursive generation.
- The rejoined directed relation coincides with the original
  relation under a vertex equivalence. There are no extra arcs
  between distinct components and no missing root attachment arc.

This formalizes completeness of the finite rooted-component choices
at the marked parent. It neither encodes all components recursively
in the signed grammar nor proves normalization by child order,
reversal, or choice of center, and it does not certify the numerical
order-14 roster, coverage, or the Sumner statement end to end.

The only vendored project input, TreeAttachment.lean, is the unchanged
previously validated component attachment decomposition.

Replay with Lean 4.27.0 and matching Mathlib on LEAN_PATH:
`sh replay.sh`. Set optional LEAN to the executable path.
