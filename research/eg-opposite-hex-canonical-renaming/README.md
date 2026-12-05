# Ordinary numeric face renaming, Lean 4.27

Run `lean ChartRename.lean` with Lean 4.27.0. No Mathlib or native decision is used. The file includes just the numeric chart generator definitions and its ordinary membership proof from the opposite-hex packet, not the native census.

- `extend_inj` extends an injective labeling on finite old indices to the old indices plus newly assigned slots. A vertex already represented receives its exact old preimage; otherwise it receives the slot-specific fresh label.
- `fourFace_image`, `old_edges_preserved`, `ring_reflect` give actual old-label and cyclic directed edge-map preservation. A face's mapped vertices may have any type; no global Nat injection or finiteness is required of it.
- `normalized_face_in_atlas` produces membership in the actual numeric `appendCases` generator, with exact base exclusion and max+1 slot reserve.
- `canonical_two_extensions` applies that construction twice, using the same chart-dependent max+1 reserve as the real generator, and proves both face images and injectivity on every numeric label in the resulting chart. It explicitly assumes the old labeling is injective, original base labels are in its domain, both actual face lists have no repeated vertex, and neither new interior meets the original forbidden base. It also assumes injection of each four-slot tuple (redundant once actual Nodup is supplied).

These proofs do not show from abstract or topological data that the numeric face charts satisfy the proper pairwise, wedge multiplicity, graph degree and face incidence Boolean gates. Those gate witnesses remain separate premises before invoking the native atlas or Mathlib cycle bridge. Nor is extraction of the initial fixed three-face labeling from a surface embedding formalized.
