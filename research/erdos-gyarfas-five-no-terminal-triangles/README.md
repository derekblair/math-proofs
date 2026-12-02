# No terminal triangles in the five-length balanced side

Consider a half-size two-pole with exactly five terminal path lengths
and no power of two after shifting those lengths by two. This includes
the exactly-five balanced cut sides in a least counterexample to
Erdős–Gyárfás. Neither terminal can lie on a triangle.
The companion cubic-neighbor proof handles two cubic neighbors; this
packet rules out the only other case, one cubic and one degree-four
neighbor. The independent replay partitions 2,157 anchored layouts
into 116 analytic exclusions and 2,041 exact cover checks, all ruled out.

[Proof of the one-high triangle exclusion](PROOF_HIGH_FAST.md) ·
[Earlier cubic-terminal exclusion](../erdos-gyarfas-five-terminal-triangle/PROOF.md) ·
[Generic prescribed-arm path lemma](ARM.md).

The separate prescribed-arm lemma does not impose exactly five lengths:
in the nonadjacent-terminal setting with the same half-size and shift
premises, each attachment edge begins an actual dyadic terminal path.
Deleting either terminal leaves a nonbipartite graph.

```sh
sha256sum -c SOURCE.sha256
bash replay_high_fast.sh
python3 arm_controls.py | diff -u ARM_REPLAY.log -
```

[Bipartite-core linkage theorem](BIPARTITE-CORE.md): in the generic
nonadjacent-terminal setting, if deleting both terminals leaves a
bipartite graph, every pairing of the four neighbors has a disjoint
linkage. The original pairing gives two vertex-disjoint odd cycles.
The exact local controls are replayed with
`python3 bipartite_core_control.py | diff -u BIPARTITE_CORE_REPLAY.log -`.

These statements are structural restrictions, not a solution of the
conjecture, a general articulation exclusion, or a Lean verification.
