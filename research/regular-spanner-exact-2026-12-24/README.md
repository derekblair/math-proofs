# Exact minimum 2-spanner size over regular hosts

**Scope:** For all integers k>=1, n>=k+1 with nk even, the smallest number of edges e for which there exist simple graphs G,Q on n vertices with Q k-regular and G ⊆ Q ⊆ G² is precisely n-floor(n/(k+1))+regularExcess(k,n mod (k+1)). This minimizes over admissible hosts, not over subgraphs of every fixed host. No publication priority claim.

## Proof and paper

- `paper/regular-spanner.pdf` is the manuscript with exact formula, proof map and related literature.
- `original/src/GlobalUnifiedExact.lean` contains the exact upper/lower conjunction `ShapeReduction.regular_spanner_exact`.
- `GlobalSimpleGraphBridge.lean` includes the equivalent Mathlib SimpleGraph formulation.
- `original/` contains the 1127 frozen original sources; `delta/` contains the 135-source low-memory replacement/addition packet for four identical-statement finite certificates.
- The author checked the original complete proof on a larger-memory machine, and a different agent independently replayed it on a different machine using the 942 original modules, 135 delta modules, 184 remaining original modules and exact bridge. Independent replay exit 0, 1632.26 s, peak 7,192,320 KiB, source and statement correspondence PASS. No axioms beyond propext, Classical.choice, Quot.sound; some declarations axiom-free. The independent replay used an equivalent-source delta rather than the monolithic original AnchorNine source.

## Related literature and scope

The degree-three slice follows from the connected cubic maximum-triangle theorem of Liu, Huang and Lai (2013), [Theorem 2.1](https://doi.org/10.1016/j.laa.2012.09.015), and component additivity. The unrestricted optimum is 3q for n=4q and 3q+4 for n=4q+2 (n>=6). The paper gives the derivation and credits the known structure; this slice is not a novelty claim. Cai–Keil (1994), [DOI 10.1002/net.3230240406](https://doi.org/10.1002/net.3230240406), is relevant fixed-host literature; full-text comparison remains pending. General all-degree priority is unresolved.

## Reproduce (existing pinned toolchain/cache)

Lean 4.35.0; Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Set LEAN to the toolchain executable; MATHLIB_LEAN_PATH to the existing pinned package library directories; LEAN_MEMORY_MB to the approved machine-specific limit. No network, installs, or cache downloads are needed by these scripts if the pinned dependencies are available.

Run `bash replay-split-from-zero.sh` from this directory to compile the original prefix, then use the exact frozen delta script for the remaining modules and bridge. This wrapper is newly prepared; it has passed static checks but not a new end-to-end run. The independent replay did the equivalent staged build. The original monolithic replay remains available as `bash original/replay.sh` (higher peak memory; bridge is separate).

Both source manifests and the bridge fingerprint are checked. Generated build directories must not be committed.

## Evidence fingerprints

Original source-only archive: f6d20cebc206089fa4c277940d535394f7f6564a43eceae7841fab9893e06810
Delta source-only archive: b4e955747be83d4d1bcf71dc275e54596f456dda538b117a2ae484a4d059fdc7
Main theorem source: f57a2798e8246e9361fa9ad1c3aeec1c13cc125e506e9ef91ad727da90b7f233
Bridge: c9f0931df9449667ab692278c352f41be97180a062310248db101b3655ae672e
Independent original replay log: c2a387660c7fc0c336df1082a9833165d8c5317f3fcf3a4b1af284db202c36a1
Independent delta replay log: f64e3784451251f011a791aaea3cef5af406530bfb45f83f5f32c133445def5f

This source-and-paper packet makes no priority claim. The open literature comparison is not a statement of novelty. It does not classify all extremizers.
