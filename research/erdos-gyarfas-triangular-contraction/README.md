# Triangle contraction in the exceptional Erdős–Gyárfás exterior

- [Single two-pole theorem](one/PROOF.md): in a minimal counterexample, either disconnected two-pole or a connected exactly-two-low-joint exterior needs at least two residual edges after selecting any disjoint cubic triangles. The full articulation shore with independent residual vertices is also excluded.
- [Coupled theorem](two/PROOF.md): coupling exact lifted lengths between two contracted components gives a second contradiction and a conditional one-sided result.

These are proofs for particular structural families at arbitrary order, not a full solution to the biconnectivity question or the Erdős–Gyárfás conjecture. Exact finite lifting and parity controls are included; neither proof has been formalized in Lean.

```sh
sha256sum -c SOURCE.sha256
python3 one/replay.py
python3 two/replay.py
```
