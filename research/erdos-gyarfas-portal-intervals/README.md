# Intervals of actual two-pole path lengths

- [Bounded-type chains](bounded/PROOF.md): a finite family of nonbipartite tile types admits a quantitative contradiction for sufficiently long chains when portal path extrema satisfy the stated ratio. The proof gets an interval of actual concatenated paths, with gaps at the ends accounted for.
- [Full and upper intervals](interval/PROOF.md): the matched and unmatched disconnected pairings cannot have even one component with a full interval of path lengths. The same-side pairing cannot have two such intervals. Repeated genuine tiles with adjacent end lengths certify the interval condition without any ratio assumption.

Neither theorem applies to unrestricted gapful spectra or arbitrary unbounded tile types; they do not resolve the general articulation question. No Lean proof or bibliographic priority claim.

```sh
sha256sum -c SOURCE.sha256
python3 bounded/replay.py
python3 interval/replay.py
```
